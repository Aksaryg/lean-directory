import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
private theorem vote_step_invariant (ms : Multisig) (q q' : Proposal)
    (v : Bool × Pubkey × Int)
    (hndA : q.approved.Nodup) (hndR : q.rejected.Nodup)
    (hdisj : ∀ k, k ∈ q.approved → k ∉ q.rejected)
    (hvote : ∀ k ∈ q.approved, ms.memberHasPermission k .vote = true)
    (h : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) = .ok q') :
    q'.approved.Nodup ∧ q'.rejected.Nodup ∧
      (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
      (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
      (∀ ts, q'.status = .approved ts → ms.threshold ≤ q'.approved.length) := by
  cases hv : v.1 with
  | true =>
    simp only [hv, ↓reduceIte] at h
    obtain ⟨h1, h2, h3⟩ :=
      LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj h
    have hmemvote := (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' v.2.1 v.2.2 h).2
    have happ_eq : q'.approved = insertKeySorted v.2.1 q.approved := by
      unfold proposalApprove at h
      split at h; · cases h
      split at h; · cases h
      cases hst : q.status with
      | active ts =>
          rw [hst] at h
          dsimp only at h
          split at h; · cases h
          split at h; · cases h
          cases h
          rfl
      | _ => rw [hst] at h; cases h
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro k hk
      rw [happ_eq, LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
      cases hk with
      | inl hkm => rw [hkm]; exact hmemvote
      | inr hkq => exact hvote k hkq
    · intro ts hts
      exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 ts
        (by simpa [hv] using h) hts
  | false =>
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h1, h2, h3⟩ :=
      LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj h
    have happ_eq : q'.approved = removeKey v.2.1 q.approved ∧
        ∀ ts, q'.status ≠ .approved ts := by
      unfold proposalReject at h
      split at h; · cases h
      split at h; · cases h
      cases hst : q.status with
      | active ts =>
          rw [hst] at h
          dsimp only at h
          split at h; · cases h
          split at h; · cases h
          cases h
          constructor
          · rfl
          · intro ts' hts
            dsimp only at hts
            split at hts
            · cases hts
            · cases hts
      | _ => rw [hst] at h; cases h
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · intro k hk
      rw [happ_eq.1] at hk
      exact hvote k (LeanMultisig.Model.Proofs.mem_removeKey_imp v.2.1 k q.approved hk)
    · intro ts hts
      exact absurd hts (happ_eq.2 ts)

open LeanMultisig.Model in
private theorem vote_run_invariant (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      q.approved.Nodup → q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length) →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      p.approved.Nodup ∧ p.rejected.Nodup ∧
        (∀ k, k ∈ p.approved → k ∉ p.rejected) ∧
        (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ ts, p.status = .approved ts → ms.threshold ≤ p.approved.length)
  | [], q, p, hndA, hndR, hdisj, hvote, hthr, hrun => by
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact ⟨hndA, hndR, hdisj, hvote, hthr⟩
  | v :: votes, q, p, hndA, hndR, hdisj, hvote, _hthr, hrun => by
      simp only [List.foldlM_cons] at hrun
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                     else proposalReject ms q v.2.1 v.2.2) with
      | error e => rw [hstep] at hrun; cases hrun
      | ok q' =>
          rw [hstep] at hrun
          obtain ⟨h1, h2, h3, h4, h5⟩ :=
            vote_step_invariant ms q q' v hndA hndR hdisj hvote hstep
          exact vote_run_invariant ms votes q' p h1 h2 h3 h4 h5 hrun

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinit : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, _, _, h4, h5⟩ := vote_run_invariant ms votes p0 p
    (by rw [hinit.1]; exact List.nodup_nil)
    (by rw [hinit.2.1]; exact List.nodup_nil)
    (by intro k hk; rw [hinit.1] at hk; cases hk)
    (by intro k hk; rw [hinit.1] at hk; cases hk)
    (by intro ts' hts; rw [hinit.2.2] at hts; cases hts)
    hrun
  exact ⟨h1, h4, h5 ts happ⟩
