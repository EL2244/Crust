import LowerBounds.Epochs.Proof.Numbers
import LowerBounds.Epochs.Proof.Product
import LowerBounds.Looks.Proof.Average
/-! # One epoch: the mean over all readers is kept apart from the other eigenspaces -/
noncomputable section
namespace LowerBounds.Epochs
open Finset LowerBounds.Looks LowerBounds.Looks.Witness
open scoped BigOperators InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N T r : ℕ}

theorem expect_sets (U : Sets N r) (f : Sets N r → ℝ) : 𝔼 σ : Equiv.Perm (Fin N), f (σ • U) = 𝔼 U', f U' :=
  expect_orbit univ (mem_univ U) (fun _ _ _ => mem_univ _)
    (fun U' _ => (exists_smul (J := U) (J' := U) (K := U') (K' := U') (by simp)).imp fun _ h => h.1) f

theorem mean_part (x : Sets N T → Fin N → H) (ψ : Sets N r → H) (s : Sets N r → ℝ)
    (h0 : ∀ S U, ∀ i ∈ S.1, i ∈ U.1 → ⟪x S i, ψ U⟫_ℝ = 0) (h1 : ∀ S U, ∑ i ∈ S.1, ⟪x S i, ψ U⟫_ℝ = s U)
    {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) (U : Sets N r) :
    𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), ψ (σ • U)⟫_ℝ = (𝔼 U', s U') * even r (S, i) U := by
  set f : Fin N → ℝ := fun a => 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ a), ψ (σ • U)⟫_ℝ with hf
  have zero : ∀ a ∈ S.1, a ∈ U.1 → f a = 0 := fun a h h' =>
    expect_eq_zero fun σ _ => h0 _ _ _ ((mem_smul ..).2 h) ((mem_smul ..).2 h')
  by_cases hU : i ∈ U.1
  · simpa [even, hU] using zero i hi hU
  have same : ∀ a ∈ S.1 \ U.1, f a = f i := fun a ha =>
    expect_equiv (Equiv.mulRight (Equiv.swap i a)) (by simp) fun σ _ => by
      have h1 : Equiv.swap i a • S = S := swap_smul (by simp [hi, (mem_sdiff.1 ha).1])
      have h2 : Equiv.swap i a • U = U := swap_smul (by simp [hU, (mem_sdiff.1 ha).2])
      simp [mul_smul, h1, h2]
  have total : ∑ a ∈ S.1, f a = 𝔼 U', s U' := by
    rw [← expect_sum_comm, ← expect_sets U]
    exact expect_congr rfl fun σ _ => (sum_smul_val σ S fun a => ⟪x (σ • S) a, ψ (σ • U)⟫_ℝ).symm.trans (h1 _ _)
  have pos : (#(S.1 \ U.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, hU⟩⟩).ne'
  rw [← total, ← sum_subset (sdiff_subset (t := U.1)) fun a h h' => zero a h (by simpa [h] using h'), sum_congr rfl same,
    sum_const, nsmul_eq_mul]
  simp only [even, hU, not_false_eq_true, if_true]
  field_simp
  rfl

theorem inner_proj_self (k : ℕ) (v : Vec N (r + 1)) : ⟪P N r k v, v⟫_ℝ = ‖P N r k v‖ ^ 2 := by
  rw [← inner_proj, real_inner_self_eq_norm_sq]

/-- Weights of sum zero that read `√G` on the even split. -/
theorem exists_weights (hr : r < T) {p : Sets N T × Fin N} (hp : p ∈ pairs N T) :
    ∃ y : Sets N r → ℝ, Short (T := r + 1) y ∧ ∑ U, y U = 0 ∧ ∑ U, y U * even r p U = √(G N T r) := by
  have h : r < N := hr.trans_le (le_parties p.1)
  set u : ℕ → Vec N (r + 1) := fun k => if k = 0 then 0 else ‖P N r k (even r p)‖⁻¹ • P N r k (even r p) with hu
  have cert : Certificate N (r + 1) u := fun k _ => by
    simp only [hu]
    split_ifs
    · simp
    · refine ⟨Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _), ?_⟩
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  refine ⟨dual u, fun M => (form_le (by omega) h M · · cert), ?_, ?_⟩
  · rw [← inner_ones, dual, sum_inner]
    refine sum_eq_zero fun k hk => ?_
    rw [real_inner_smul_left]
    by_cases k0 : k = 0
    · simp [hu, k0]
    · rw [inner_spaces (by omega) h hk zero_mem_orders k0 (cert k hk).1 (ones_mem h), mul_zero]
  · have e : ∑ U : Sets N r, dual u U * even r p U = ⟪dual u, (even r p : Vec N (r + 1))⟫_ℝ := by
      rw [PiLp.inner_apply]; exact sum_congr rfl fun _ _ => by simp [mul_comm]
    rw [e, dual, sum_inner, sqrt_G, orders_eq h, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), sum_insert (by simp)]
    simp only [hu, if_true, smul_zero, inner_zero_left, zero_add]
    refine sum_congr rfl fun k hk => ?_
    rw [if_neg (by simp at hk; omega), real_inner_smul_left, real_inner_smul_left, inner_proj_self, ← oAt_eq_o hp, oAt_eq]
    by_cases z : ‖P N r k (even r p)‖ = 0
    · simp [z]
    · field_simp
      rfl

theorem one_epoch (hr : r < T) (hN : T ≤ N) (x : Sets N T → Fin N → H) (ψ : Sets N r → H) (s : Sets N r → ℝ)
    (h0 : ∀ S U, ∀ i ∈ S.1, i ∈ U.1 → ⟪x S i, ψ U⟫_ℝ = 0) (h1 : ∀ S U, ∑ i ∈ S.1, ⟪x S i, ψ U⟫_ℝ = s U) (α β : ℝ) :
    ((𝔼 U, s U) * (α / T + β * √(G N T r))) ^ 2 ≤
      (𝔼 p ∈ pairs N T, ‖x p.1 p.2‖ ^ 2) * (α ^ 2 * ‖avg ψ‖ ^ 2 + β ^ 2 * 𝔼 U, ‖ψ U - avg ψ‖ ^ 2) := by
  obtain ⟨⟨S, i⟩, hp⟩ := pairs_nonempty hr hN
  have hi : i ∈ S.1 := mem_pairs.1 hp
  obtain ⟨y, y1, y2, y3⟩ := exists_weights hr hp
  have n0 : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  set z : Equiv.Perm (Fin N) → H := fun σ => ∑ U, y U • (ψ (σ • U) - avg ψ) with hz
  have a1 : 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), avg ψ⟫_ℝ = (𝔼 U, s U) / T := by
    have : ∀ σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), avg ψ⟫_ℝ = 𝔼 U, ⟪x (σ • S) (σ i), ψ (σ • U)⟫_ℝ := fun σ =>
      (inner_avg _ _).trans (expect_equiv (MulAction.toPerm σ) (by simp) fun _ _ => rfl).symm
    simp only [this]
    rw [expect_comm]
    simp only [mean_part x ψ s h0 h1 hi]
    rw [← mul_expect, Fintype.expect_eq_sum_div_card (fun U => even r (S, i) U), total_even hr hp, card_sets]
    field_simp
  have a2 : 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), z σ⟫_ℝ = (𝔼 U, s U) * √(G N T r) := by
    simp only [hz, inner_sum, real_inner_smul_right, inner_sub_right, expect_sum_comm, ← mul_expect, expect_sub_distrib,
      mean_part x ψ s h0 h1 hi, mul_sub, sum_sub_distrib, ← sum_mul, y2, ← y3, mul_sum]
    simp [mul_left_comm]
  have a3 : 𝔼 σ : Equiv.Perm (Fin N), ⟪avg ψ, z σ⟫_ℝ = 0 := by
    simp only [hz, inner_sum, real_inner_smul_right, expect_sum_comm, ← mul_expect]
    simp only [expect_sets _ fun U => ⟪avg ψ, ψ U - avg ψ⟫_ℝ, ← sum_mul, y2, zero_mul]
  have a4 : 𝔼 σ : Equiv.Perm (Fin N), ‖z σ‖ ^ 2 ≤ 𝔼 U, ‖ψ U - avg ψ‖ ^ 2 := mean_gram (T := r + 1) (fun U => ψ U - avg ψ) y1
  have e : (𝔼 U, s U) * (α / T + β * √(G N T r)) = 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), α • avg ψ + β • z σ⟫_ℝ := by
    simp only [inner_add_right, real_inner_smul_right, expect_add_distrib, ← mul_expect, a1, a2]
    ring
  have g : 𝔼 σ : Equiv.Perm (Fin N), ‖α • avg ψ + β • z σ‖ ^ 2 ≤ α ^ 2 * ‖avg ψ‖ ^ 2 + β ^ 2 * 𝔼 U, ‖ψ U - avg ψ‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      expect_add_distrib, ← mul_expect, a3, expect_const univ_nonempty]
    nlinarith [mul_le_mul_of_nonneg_left a4 (sq_nonneg β)]
  rw [e, pairs, ← mean_square x hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (expect_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (expect_mul_sq_le_sq_mul_sq _ _ _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_real_inner_le_norm _ _)) 2

end LowerBounds.Epochs
