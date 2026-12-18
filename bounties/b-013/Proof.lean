import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private theorem writeFrame013 (quota : AccountView) (off v : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    simp [AccountView.dataPtr, UInt64.add_assoc]
  have hto : (AccountView.dataPtr quota + off).toNat
      = (AccountView.dataPtr quota).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.writeDataU64 quota off v (by rw [haddr, hto]; omega))
  rw [haddr] at hx
  unfold inSpan at hx ⊢
  rw [hto] at hx
  simp only [show (72 : UInt64).toNat = 72 from rfl,
    show (8 : UInt64).toNat = 8 from rfl] at hx ⊢
  constructor <;> omega

private theorem copyFrame013 (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have hto : (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset).toNat
      = (AccountView.dataPtr quota).toNat + 8 :=
    u64_add_toNat_noWrap (by
      change _ + Foundra.SpendQuota.authorityOffset.toNat < _
      simp only [Foundra.SpendQuota.authorityOffset,
        show (8 : UInt64).toNat = 8 from rfl]; omega)
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.pubkeyCopy _ _ (by rw [hto]; omega))
  unfold inSpan at hx ⊢
  rw [hto] at hx
  simp only [show (72 : UInt64).toNat = 72 from rfl,
    show (32 : UInt64).toNat = 32 from rfl] at hx ⊢
  constructor <;> omega

private theorem pureFrame013 {α : Type} {m : SolanaM α} (quota : AccountView)
    (hp : PureM m) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72) m :=
  WritesWithin.of_pureM_any _ hp

private theorem initFrame013 (quota authority : AccountView) (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine WritesWithin.bind (pureFrame013 quota (PureM.requireSigner quota)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.readDataU64 quota 0)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.require _ _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.require _ _)) fun _ =>
  WritesWithin.bind (copyFrame013 quota authority fits) fun _ =>
  WritesWithin.bind (writeFrame013 quota _ _ fits (by decide)) fun _ =>
  WritesWithin.bind (writeFrame013 quota _ _ fits (by decide)) fun _ =>
  WritesWithin.bind (writeFrame013 quota _ _ fits (by decide)) fun _ =>
  WritesWithin.bind (writeFrame013 quota _ _ fits (by decide)) fun _ =>
  writeFrame013 quota _ _ fits (by decide)

private theorem reservePure013 (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ =>
    PureM.ite _ (fun _ => PureM.fail _) fun _ => PureM.solanaPure _

private theorem reserveFrame013 (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine WritesWithin.bind (pureFrame013 quota (PureM.readDataU64 quota 0)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.require _ _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.requireKeyEq _ _ _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.readDataU64 quota _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.readDataU64 quota _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.readDataU64 quota _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (PureM.readDataU64 quota _)) fun _ =>
  WritesWithin.bind (pureFrame013 quota (reservePure013 _ _ _ _ _ _)) fun _ =>
  WritesWithin.bind (writeFrame013 quota _ _ fits (by decide)) fun _ =>
  writeFrame013 quota _ _ fits (by decide)

private def errNZ013 {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private theorem errNZ_bind013 {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : errNZ013 m) (hf : ∀ a, errNZ013 (f a)) : errNZ013 (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c' st => rw [hm_eq] at h; have hne := hm s c' st hm_eq; cases h; exact hne
  | ok a s1 => rw [hm_eq] at h; exact hf a s1 c s' h

private theorem errNZ_pure013 {α : Type} (a : α) : errNZ013 (Pure.pure a : SolanaM α) := by
  intro s c s' h; cases h

private theorem errNZ_solanaPure013 {α : Type} (a : α) : errNZ013 (SolanaM.pure a) := by
  intro s c s' h; cases h

private theorem errNZ_fail013 {α : Type} {code : UInt64} (hc : code ≠ 0) :
    errNZ013 (SolanaM.fail code : SolanaM α) := by
  intro s c s' h; cases h; exact hc

private theorem errNZ_require013 {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    errNZ013 (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require SolanaM.fail SolanaM.pure at h
  cases cond <;> cases h
  exact hc

private theorem errNZ_rawLoadU8_013 (p : Ptr) : errNZ013 (rawLoadU8 p) := by
  intro s c s' h; cases h

private theorem errNZ_rawLoadU64_013 (p : Ptr) : errNZ013 (rawLoadU64 p) := by
  intro s c s' h; cases h

private theorem errNZ_rawStoreU64_013 (p v : UInt64) : errNZ013 (rawStoreU64 p v) := by
  intro s c s' h; cases h

private theorem errNZ_ite013 {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : errNZ013 t) (he : errNZ013 e) : errNZ013 (if c then t else e) := by
  intro s code s' h
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact ht s code s' h
  · exact he s code s' h

private theorem errNZ_cond013 {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : errNZ013 t) (he : errNZ013 e) : errNZ013 (if b then t else e) :=
  errNZ_ite013 (b = true) ht he

private theorem errNZ_pubkeyEq013 (p1 p2 : Ptr) : errNZ013 (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_cond013 _ (errNZ_pure013 _) (errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_cond013 _ (errNZ_pure013 _) (errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_cond013 _ (errNZ_pure013 _) (errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ => errNZ_pure013 _)))

private theorem errNZ_requireKeyEq013 (p1 p2 : Ptr) {err : UInt64} (he : err ≠ 0) :
    errNZ013 (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  exact errNZ_bind013 (errNZ_pubkeyEq013 p1 p2) fun _ => errNZ_require013 he

private theorem errNZ_pubkeyCopy013 (dst src : Ptr) : errNZ013 (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawStoreU64_013 _ _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawStoreU64_013 _ _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawStoreU64_013 _ _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_rawStoreU64_013 _ _

private theorem errNZ_nextCursor013 (acc : AccountView) :
    errNZ013 (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine errNZ_bind013 (errNZ_rawLoadU8_013 _) fun _ =>
    errNZ_cond013 _ (errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ => errNZ_pure013 _)
      (errNZ_pure013 _)

private theorem errNZ_skipAccounts013 (cursor : Ptr) (rem : UInt64) :
    errNZ013 (Input.skipAccounts cursor rem) := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      errNZ013 (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr s code s' h
    have hr0 : r = 0 := by
      apply UInt64.toNat_inj.mp; rw [hr]; rfl
    rw [Input.skipAccounts, dite_eq_left hr0] at h
    cases h
  | succ k ih =>
    intro r c hr
    have hr0 : r ≠ 0 := by
      intro hz; rw [hz] at hr; simp at hr
    rw [Input.skipAccounts, dite_eq_right hr0]
    refine errNZ_bind013 (errNZ_nextCursor013 c) fun next => ih (r - 1) next ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < r.toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, h1]; omega), h1, hr]
    omega

private theorem errNZ_parse2_013 (input : Ptr) : errNZ013 (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_nextCursor013 _) fun _ =>
    errNZ_bind013 (errNZ_nextCursor013 _) fun _ =>
    errNZ_bind013 (errNZ_skipAccounts013 _ _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ => errNZ_pure013 _

private theorem errNZ_requireSigner013 (acc : AccountView) {err : UInt64} (he : err ≠ 0) :
    errNZ013 (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  exact errNZ_bind013 (errNZ_bind013 (errNZ_rawLoadU8_013 _) fun _ => errNZ_pure013 _)
    fun _ => errNZ_require013 he

private theorem errNZ_requireWritable013 (acc : AccountView) {err : UInt64} (he : err ≠ 0) :
    errNZ013 (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  exact errNZ_bind013 (errNZ_bind013 (errNZ_rawLoadU8_013 _) fun _ => errNZ_pure013 _)
    fun _ => errNZ_require013 he

private theorem errNZ_requireNonDup013 (acc : AccountView) {err : UInt64} (he : err ≠ 0) :
    errNZ013 (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact errNZ_bind013 (errNZ_rawLoadU8_013 _) fun _ => errNZ_require013 he

private theorem errNZ_writeDataU64_013 (acc : AccountView) (off v : UInt64) :
    errNZ013 (AccountView.writeDataU64 acc off v) :=
  errNZ_rawStoreU64_013 _ _

private theorem errNZ_readDataU64_013 (acc : AccountView) (off : UInt64) :
    errNZ013 (AccountView.readDataU64 acc off) :=
  errNZ_rawLoadU64_013 _

private theorem errNZ_init013 (quota authority : AccountView) (budget perRequest : UInt64) :
    errNZ013 (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine errNZ_bind013 (errNZ_requireSigner013 quota (by decide)) fun _ =>
    errNZ_bind013 (errNZ_readDataU64_013 quota 0) fun _ =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_pubkeyCopy013 _ _) fun _ =>
    errNZ_bind013 (errNZ_writeDataU64_013 quota _ _) fun _ =>
    errNZ_bind013 (errNZ_writeDataU64_013 quota _ _) fun _ =>
    errNZ_bind013 (errNZ_writeDataU64_013 quota _ _) fun _ =>
    errNZ_bind013 (errNZ_writeDataU64_013 quota _ _) fun _ =>
    errNZ_writeDataU64_013 quota _ _

private theorem errNZ_reserve013 (budget perRequest reserved expected sequence amount : UInt64) :
    errNZ013 (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine errNZ_ite013 _ (errNZ_fail013 (by decide)) (errNZ_ite013 _
    (errNZ_fail013 (by decide)) (errNZ_ite013 _ (errNZ_fail013 (by decide))
    (errNZ_ite013 _ (errNZ_fail013 (by decide)) (errNZ_solanaPure013 _))))

private theorem errNZ_reserveQuota013 (quota authority : AccountView)
    (sequence amount : UInt64) :
    errNZ013 (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine errNZ_bind013 (errNZ_readDataU64_013 quota 0) fun _ =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_requireKeyEq013 _ _ (by decide)) fun _ =>
    errNZ_bind013 (errNZ_readDataU64_013 quota _) fun _ =>
    errNZ_bind013 (errNZ_readDataU64_013 quota _) fun _ =>
    errNZ_bind013 (errNZ_readDataU64_013 quota _) fun _ =>
    errNZ_bind013 (errNZ_readDataU64_013 quota _) fun _ =>
    errNZ_bind013 (errNZ_reserve013 _ _ _ _ _ _) fun _ =>
    errNZ_bind013 (errNZ_writeDataU64_013 quota _ _) fun _ =>
    errNZ_writeDataU64_013 quota _ _

private theorem errNZ_entrypoint013 (input : Ptr) :
    errNZ013 (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint Input.numAccounts AccountView.dataLen loadU64
  refine errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_parse2_013 input) fun x =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_requireNonDup013 x.1 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_requireNonDup013 x.2.1 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_requireWritable013 x.1 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_requireSigner013 x.2.1 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_requireKeyEq013 _ _ (by decide)) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_require013 (by decide)) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_bind013 (errNZ_rawLoadU64_013 _) fun _ =>
    errNZ_cond013 _ (errNZ_init013 x.1 x.2.1 _ _)
      (errNZ_cond013 _ (errNZ_reserveQuota013 x.1 x.2.1 _ _)
        (errNZ_fail013 (by decide)))

private theorem parse2_fst013 (input : Ptr) (s s' : SvmState)
    (v : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok v s') :
    v.1 = Input.firstAccount input := by
  unfold Input.parse2 Input.numAccounts at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨n, s1, _, _, s2, _, acc1, s3, _, after1, s4, _, after, s5, _,
    ixLen, s6, _, hfinal⟩
  cases hfinal
  rfl

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      cases u
      rw [h] at accepted
      cases accepted
      rfl
    | err c s' =>
      rw [h] at accepted
      have hne := errNZ_entrypoint013 input state c s' h
      cases accepted
      exact absurd rfl hne
  have hnotspan : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    intro hspan
    unfold inSpan at hspan
    simp only [show (72 : UInt64).toNat = 72 from rfl] at hspan
    rcases outside with hout | hout <;> omega
  unfold Foundra.SpendQuota.entrypoint at hok
  simp only [bind_ok_iff] at hok
  rcases hok with ⟨count, s1, h1, _, s2, h2, x, s3, hparse, _, s4, h4, _, s5, h5,
    _, s6, h6, _, s7, h7, _, s8, h8, _, s9, h9, size, s10, h10, _, s11, h11,
    operation, s12, h12, first, s13, h13, second, s14, h14, hfinal⟩
  have e1 : s1 = state := PureM.eq_state (PureM.numAccounts input) h1
  have e2 : s2 = s1 := PureM.eq_state (PureM.require _ _) h2
  have e3 : s3 = s2 := PureM.eq_state (PureM.parse2 input) hparse
  have e4 : s4 = s3 := PureM.eq_state (PureM.require _ _) h4
  have e5 : s5 = s4 := PureM.eq_state (PureM.requireNonDup x.1) h5
  have e6 : s6 = s5 := PureM.eq_state (PureM.requireNonDup x.2.1) h6
  have e7 : s7 = s6 := PureM.eq_state (PureM.requireWritable x.1) h7
  have e8 : s8 = s7 := PureM.eq_state (PureM.requireSigner x.2.1) h8
  have e9 : s9 = s8 := PureM.eq_state (PureM.requireKeyEq _ _ _) h9
  have e10 : s10 = s9 := PureM.eq_state (PureM.dataLen x.1) h10
  have e11 : s11 = s10 := PureM.eq_state (PureM.require _ _) h11
  have e12 : s12 = s11 := PureM.eq_state (PureM.loadU64 _ _) h12
  have e13 : s13 = s12 := PureM.eq_state (PureM.loadU64 _ _) h13
  have e14 : s14 = s13 := PureM.eq_state (PureM.loadU64 _ _) h14
  have hquota : x.1 = Input.firstAccount input := parse2_fst013 input s2 s3 x hparse
  obtain ⟨quota, authority, ix, programId⟩ := x
  simp only [] at hquota
  have e14' : s14 = state := by rw [e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
  rw [e14'] at hfinal
  simp only [] at hfinal
  have hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 := by
    rw [hquota]; exact fits
  have hnotspanQ : ¬ inSpan (AccountView.dataPtr quota) 72 addr := by
    rw [hquota]; exact hnotspan
  by_cases hop : operation == 1
  · simp only [hop, ↓reduceIte] at hfinal
    have hframe := initFrame013 quota authority first second hfits
    exact WritesWithin.readU8_outside hframe hfinal hnotspanQ
  · by_cases hop2 : operation == 2
    · simp only [hop, hop2, ↓reduceIte] at hfinal
      have hframe := reserveFrame013 quota authority first second hfits
      exact WritesWithin.readU8_outside hframe hfinal hnotspanQ
    · simp only [hop, hop2] at hfinal
      cases hfinal
