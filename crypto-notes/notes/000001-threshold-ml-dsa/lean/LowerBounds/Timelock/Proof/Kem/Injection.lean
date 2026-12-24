import LowerBounds.Timelock.Proof.Kem.Foreign
/-! Few foreign strings, for a random injection. -/

namespace LowerBounds.Timelock.Count
open Finset
open scoped Classical

theorem birthday (N : ℕ) : ∀ n : ℕ, N * N ^ n ≤ N * N.descFactorial n + n ^ 2 * N ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := birthday N n
    have h1 : N * N.descFactorial n ≤ N.descFactorial (n + 1) + n * N.descFactorial n := by
      rw [Nat.descFactorial_succ, ← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : N.descFactorial n ≤ N ^ n := Nat.descFactorial_le_pow _ _
    have h3 : n * N.descFactorial n ≤ n * N ^ n := Nat.mul_le_mul_left _ h2
    calc N * N ^ (n + 1) = N * (N * N ^ n) := by ring
      _ ≤ N * (N * N.descFactorial n + n ^ 2 * N ^ n) := Nat.mul_le_mul_left _ ih
      _ ≤ N * (N.descFactorial (n + 1) + n * N ^ n + n ^ 2 * N ^ n) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N * N.descFactorial (n + 1) + (n + 1) ^ 2 * N ^ (n + 1) := by
          have : N * (n * N ^ n + n ^ 2 * N ^ n) ≤ (n + 1) ^ 2 * N ^ (n + 1) := by
            have e : N * (n * N ^ n + n ^ 2 * N ^ n) = (n + n ^ 2) * N ^ (n + 1) := by ring
            rw [e]; exact Nat.mul_le_mul_right _ (by nlinarith)
          calc _ = N * N.descFactorial (n + 1) + N * (n * N ^ n + n ^ 2 * N ^ n) := by ring
            _ ≤ _ := by omega

theorem half (N n : ℕ) (hN : 0 < N) (h : 2 * n ^ 2 ≤ N) : N ^ n ≤ 2 * N.descFactorial n := by
  have hb := birthday N n
  have h2 : 2 * n ^ 2 * N ^ n ≤ N * N ^ n := Nat.mul_le_mul_right _ h
  have : N * N ^ n ≤ N * (2 * N.descFactorial n) := by nlinarith
  exact Nat.le_of_mul_le_mul_left this hN

variable {K Pb : Type*} [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb] [Nonempty Pb]

noncomputable def Inj (K Pb : Type*) [Fintype K] [DecidableEq K] [Fintype Pb] : Finset (K → Pb) :=
  univ.filter fun Γ => Function.Injective Γ

theorem card_Inj : (Inj K Pb).card = (Fintype.card Pb).descFactorial (Fintype.card K) := by
  rw [← Fintype.card_embedding_eq, ← Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding K Pb),
    Fintype.card_subtype]
  unfold Inj
  congr 1
  ext Γ; simp

theorem sparse_inj {Adv : Type*} [Fintype Adv] (A : Adv → Tree K Pb (List Pb)) (u r : ℕ) (hr : 1 ≤ r)
    (hKN : 2 * Fintype.card K ^ 2 ≤ Fintype.card Pb)
    (hu : ∀ p Γ, (Tree.run Γ (A p)).length ≤ u) (P : (K → Pb) → Adv) :
    ((Inj K Pb).filter fun Γ => r ≤ (foreign (A (P Γ)) Γ).card).card * Fintype.card Pb ^ r ≤
      Fintype.card Adv * u ^ r * (2 * Fintype.card K) ^ r * (Inj K Pb).card := by
  have h0 := sparse A u r hu P
  have h1 : ((Inj K Pb).filter fun Γ => r ≤ (foreign (A (P Γ)) Γ).card).card ≤
      (univ.filter fun Γ : K → Pb => r ≤ (foreign (A (P Γ)) Γ).card).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have h2 := half (Fintype.card Pb) (Fintype.card K) Fintype.card_pos hKN
  rw [← card_Inj] at h2
  have h3 : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := rfl
                               _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  calc _ ≤ _ := Nat.mul_le_mul_right _ h1
    _ ≤ _ := h0
    _ ≤ Fintype.card Adv * u ^ r * Fintype.card K ^ r * (2 * (Inj K Pb).card) := Nat.mul_le_mul_left _ h2
    _ ≤ Fintype.card Adv * u ^ r * Fintype.card K ^ r * (2 ^ r * (Inj K Pb).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = _ := by ring

theorem Inj_pos (hKN : 2 * Fintype.card K ^ 2 ≤ Fintype.card Pb) : 0 < (Inj K Pb).card := by
  have h2 := half (Fintype.card Pb) (Fintype.card K) Fintype.card_pos hKN
  rw [← card_Inj] at h2
  have : 0 < Fintype.card Pb ^ Fintype.card K := pow_pos Fintype.card_pos _
  omega

theorem sparse_bound {Adv : Type*} [Fintype Adv] (A : Adv → Tree K Pb (List Pb)) (b lam u r : ℕ)
    (hAdv : Fintype.card Adv = 2 ^ b) (hK : Fintype.card K = 2 ^ lam) {len : ℕ} (hPb : Fintype.card Pb = 2 ^ len) (hlen : 2 * lam + 1 ≤ len)
    (hu0 : 1 ≤ u) (hu : ∀ p Γ, (Tree.run Γ (A p)).length ≤ u) (P : (K → Pb) → Adv) :
    (((Inj K Pb).filter fun Γ => r ≤ (foreign (A (P Γ)) Γ).card).card : ℝ) / (Inj K Pb).card ≤
      (2 : ℝ) ^ ((b : ℝ) - r * (len - lam - 1 - Real.logb 2 u)) := by
  have hKN : 2 * Fintype.card K ^ 2 ≤ Fintype.card Pb := by
    rw [hK, hPb, ← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hI : (0 : ℝ) < (Inj K Pb).card := by exact_mod_cast Inj_pos hKN
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu0
  have e : (2 : ℝ) ^ ((b : ℝ) - r * (len - lam - 1 - Real.logb 2 u)) =
      2 ^ b * (u : ℝ) ^ r * (2 * 2 ^ lam) ^ r / (2 ^ len) ^ r := by
    have h1 : (b : ℝ) - r * (len - lam - 1 - Real.logb 2 u) =
        (b : ℝ) + Real.logb 2 u * r + ((1 + lam : ℕ) : ℝ) * r - (len : ℝ) * r := by push_cast; ring
    rw [h1, Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_natCast, Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hu', Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_natCast, pow_add, pow_one]
  rw [e, div_le_div_iff₀ hI (by positivity)]
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    have h1 : (((Inj K Pb).filter fun Γ => 0 ≤ (foreign (A (P Γ)) Γ).card).card : ℝ) ≤ (Inj K Pb).card := by
      exact_mod_cast card_filter_le _ _
    have h2 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    simp only [pow_zero, mul_one]
    nlinarith
  · have hs := sparse_inj A u r hr hKN hu P
    rw [hAdv, hK, hPb] at hs
    exact_mod_cast hs

theorem image_count (y : Pb) :
    ((Inj K Pb).filter fun Γ => ∃ x, Γ x = y).card * Fintype.card Pb = Fintype.card K * (Inj K Pb).card := by
  have key : ∀ y' : Pb, ((Inj K Pb).filter fun Γ => ∃ x, Γ x = y').card =
      ((Inj K Pb).filter fun Γ => ∃ x, Γ x = y).card := by
    intro y'
    refine card_bij (fun Γ _ => Equiv.swap y y' ∘ Γ) ?_ ?_ ?_
    · intro Γ hΓ
      simp only [Inj, mem_filter, mem_univ, true_and] at hΓ ⊢
      obtain ⟨hi, x, hx⟩ := hΓ
      exact ⟨(Equiv.swap y y').injective.comp hi, x, by simp [hx]⟩
    · intro Γ _ Γ' _ e
      funext x; exact (Equiv.swap y y').injective (congrFun e x)
    · intro Γ hΓ
      simp only [Inj, mem_filter, mem_univ, true_and] at hΓ
      obtain ⟨hi, x, hx⟩ := hΓ
      refine ⟨Equiv.swap y y' ∘ Γ, ?_, by funext z; simp⟩
      simp only [Inj, mem_filter, mem_univ, true_and]
      exact ⟨(Equiv.swap y y').injective.comp hi, x, by simp [hx]⟩
  have hsum : ∑ y' : Pb, ((Inj K Pb).filter fun Γ => ∃ x, Γ x = y').card = Fintype.card K * (Inj K Pb).card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun Γ hΓ => ?_
    have hi : Function.Injective Γ := by simp only [Inj, mem_filter, mem_univ, true_and] at hΓ; exact hΓ
    rw [← card_filter, ← card_univ, ← card_image_of_injective univ hi]
    congr 1; ext y'; simp
  rw [sum_congr rfl fun y' _ => key y', sum_const, card_univ, smul_eq_mul, mul_comm] at hsum
  exact hsum

end LowerBounds.Timelock.Count
