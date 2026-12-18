import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- parse2 characterization when count = 2
  have hparse : ∀ (after1 : Ptr),
      AccountView.nextCursor authority state = .ok after1 state →
      state.readU64 input = 2 →
      Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          ⟨after1 + 8, state.readU64 after1⟩, after1 + 8 + state.readU64 after1) state := by
    intro after1 hafter hcount
    unfold Input.parse2 Input.numAccounts
    simp only [Bind.bind, SolanaM.bind, rawLoadU64, hcount]
    simp [SolanaM.require, second, hafter, Input.skipAccounts, SolanaM.pure, Pure.pure]
  have hsignerEq : ∀ (acc : AccountView) (err : UInt64),
      AccountView.requireSigner acc err state =
        if state.readU8 (acc + ABI.accIsSignerOffset) = 0 then .err err state
        else .ok () state := by
    intro acc err
    by_cases h : state.readU8 (acc + ABI.accIsSignerOffset) = 0 <;>
      simp [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure, h]
  have hwritableEq : ∀ (acc : AccountView) (err : UInt64),
      AccountView.requireWritable acc err state =
        if state.readU8 (acc + ABI.accIsWritableOffset) = 0 then .err err state
        else .ok () state := by
    intro acc err
    by_cases h : state.readU8 (acc + ABI.accIsWritableOffset) = 0 <;>
      simp [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure, h]
  have hnondupEq : ∀ (acc : AccountView) (err : UInt64),
      AccountView.requireNonDup acc err state =
        if state.mem acc = ABI.nonDupMarker then .ok () state else .err err state := by
    intro acc err
    by_cases h : state.mem acc = ABI.nonDupMarker <;>
      simp [AccountView.requireNonDup, rawLoadU8, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure, h,
        SvmState.readU8]
  have hkeyEq : ∀ (p1 p2 : Ptr) (err : UInt64),
      requireKeyEq p1 p2 err state =
        if readPubkey state p1 = readPubkey state p2 then .ok () state else .err err state := by
    intro p1 p2 err
    by_cases h : readPubkey state p1 = readPubkey state p2
    · simp only [h, ↓reduceIte]
      exact (requireKeyEq_ok_iff p1 p2 err state state).mpr ⟨h, rfl⟩
    · simp only [h, ↓reduceIte]
      unfold requireKeyEq
      simp only [Bind.bind, SolanaM.bind]
      have hpe : pubkeyEq p1 p2 state = .ok false state := by
        have := (pubkeyEq_ok_iff p1 p2 false state state).mpr ⟨by simp [h], rfl⟩
        exact this
      rw [hpe]
      simp [SolanaM.require, SolanaM.fail]
  have initialized' : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 :=
    initialized
  obtain ⟨after1, hafter⟩ : ∃ after1, AccountView.nextCursor authority state = .ok after1 state := by
    rw [AccountView.nextCursor_exact]
    exact ⟨_, rfl⟩
  by_cases hcount : state.readU64 input = 2
  · have hp := hparse after1 hafter hcount
    unfold entrypoint SolanaM.runEntry at accepted
    simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hcount, hp,
      SolanaM.require, SolanaM.pure, Pure.pure, beq_self_eq_true, ↓reduceIte] at accepted
    simp only [hnondupEq, hwritableEq, hsignerEq, hkeyEq, AccountView.dataLen,
      loadU64, rawLoadU64] at accepted
    by_cases hix : state.readU64 after1 = 24
    · by_cases hndq : state.mem (Input.firstAccount input) = ABI.nonDupMarker
      · by_cases hnda : state.mem authority = ABI.nonDupMarker
        · by_cases hw : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
          · simp [hix, hndq, hnda, hw, hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require, SolanaM.fail, SolanaM.pure,
              Err.invalidAccountData] at accepted
          · by_cases hs : state.readU8 (authority + ABI.accIsSignerOffset) = 0
            · simp [hix, hndq, hnda, hw, hs, hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require, SolanaM.fail, SolanaM.pure,
                Err.missingRequiredSignature] at accepted
            · by_cases hown : readPubkey state (Input.firstAccount input).ownerPtr =
                  readPubkey state (after1 + 8 + 24)
              · by_cases hsize : state.readU64
                    (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
                · by_cases hop1 : state.readU64 (after1 + 8) = 1
                  · by_cases hqs : state.readU8
                        (Input.firstAccount input + ABI.accIsSignerOffset) = 0
                    · simp [hix, hndq, hnda, hw, hs, hown, hsize, hop1, hqs,
                        hnondupEq, hwritableEq, hsignerEq, hkeyEq, initializeQuota,
                        AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
                        SolanaM.require, SolanaM.fail, SolanaM.pure,
                        Err.missingRequiredSignature] at accepted
                    · simp [hix, hndq, hnda, hw, hs, hown, hsize, hop1, hqs,
                        hnondupEq, hwritableEq, hsignerEq, hkeyEq, initializeQuota,
                        AccountView.readDataU64, AccountView.dataPtr, rawLoadU64, Bind.bind,
                        SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
                        initialized', Err.accountAlreadyInitialized] at accepted
                  · by_cases hop2 : state.readU64 (after1 + 8) = 2
                    · by_cases hkey : readPubkey state
                          (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
                          readPubkey state (AccountView.keyPtr authority)
                      · exact ⟨hs, hkey⟩
                      · simp [hix, hndq, hnda, hw, hs, hown, hsize, hop1, hop2, hkey,
                          hnondupEq, hwritableEq, hsignerEq, hkeyEq, reserveQuota,
                          AccountView.readDataU64, AccountView.dataPtr, rawLoadU64, Bind.bind,
                          SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure,
                          initialized', Err.incorrectProgramId] at accepted
                    · simp [hix, hndq, hnda, hw, hs, hown, hsize, hop1, hop2,
                        hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require,
                        SolanaM.fail, SolanaM.pure, Err.invalidInstructionData] at accepted
                · simp [hix, hndq, hnda, hw, hs, hown, hsize, hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require, SolanaM.fail,
                    SolanaM.pure, Err.invalidAccountData] at accepted
              · simp [hix, hndq, hnda, hw, hs, hown, hnondupEq, hwritableEq, hsignerEq,
                  hkeyEq, SolanaM.require, SolanaM.fail, SolanaM.pure, Err.illegalOwner] at accepted
        · simp [hix, hndq, hnda, hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require, SolanaM.fail, SolanaM.pure,
            Err.invalidAccountData] at accepted
      · simp [hix, hndq, hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require, SolanaM.fail, SolanaM.pure,
          Err.invalidAccountData] at accepted
    · simp [hix, hnondupEq, hwritableEq, hsignerEq, hkeyEq, SolanaM.require, SolanaM.fail, SolanaM.pure,
        Err.invalidInstructionData] at accepted
  · unfold entrypoint SolanaM.runEntry at accepted
    simp [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, SolanaM.require,
      SolanaM.fail, hcount, Err.invalidArgument] at accepted
