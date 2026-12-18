import Poc.Amm

open Poc.Amm in
private theorem payout_le_of_mint_le (m r a shares : Nat)
    (hm : m * r ≤ shares * a) :
    m * (r + a) / (shares + m) ≤ a := by
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add, Nat.add_mul]
  omega

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hsh : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hsh
    have hmin : min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) = Nat.sqrt (a0 * a1) :=
      Nat.min_self _
    unfold addLiq removeLiq
    simp only [hsh, ↓reduceIte]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0) /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [hmin, hr0]
      simp only [Nat.zero_add]
      exact Nat.div_le_of_le_mul (Nat.le_refl _)
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1) /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [hmin, hr1]
      simp only [Nat.zero_add]
      exact Nat.div_le_of_le_mul (Nat.le_refl _)
  · generalize hm_def : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm0 : m ≤ a0 * p.shares / p.r0 := hm_def ▸ Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := hm_def ▸ Nat.min_le_right _ _
    have key0 : m * p.r0 ≤ p.shares * a0 := by
      have h1 : m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
        Nat.mul_le_mul hm0 (Nat.le_refl _)
      have h2 : (a0 * p.shares / p.r0) * p.r0 ≤ a0 * p.shares :=
        Nat.div_mul_le_self _ _
      rw [Nat.mul_comm p.shares a0]
      exact Nat.le_trans h1 h2
    have key1 : m * p.r1 ≤ p.shares * a1 := by
      have h1 : m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
        Nat.mul_le_mul hm1 (Nat.le_refl _)
      have h2 : (a1 * p.shares / p.r1) * p.r1 ≤ a1 * p.shares :=
        Nat.div_mul_le_self _ _
      rw [Nat.mul_comm p.shares a1]
      exact Nat.le_trans h1 h2
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    unfold addLiq removeLiq
    simp only [hsh, ↓reduceIte, hm_def]
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      exact payout_le_of_mint_le m p.r0 a0 p.shares key0
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      exact payout_le_of_mint_le m p.r1 a1 p.shares key1
