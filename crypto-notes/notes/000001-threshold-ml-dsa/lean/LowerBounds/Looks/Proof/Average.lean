import LowerBounds.Looks.Proof.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
/-! # The mean over all permutations of the parties -/
noncomputable section
namespace LowerBounds.Looks
open Finset
open scoped BigOperators InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N T k : ℕ}

/-- The form of each invariant positive semidefinite matrix at `y` is at most the mean of its diagonal. -/
def Short (y : Sets N (T - 1) → ℝ) : Prop :=
  ∀ M : Sets N (T - 1) → Sets N (T - 1) → ℝ, (∀ x : Sets N (T - 1) → ℝ, 0 ≤ ∑ U, ∑ U', x U * M U U' * x U') →
    (∀ (σ : Equiv.Perm (Fin N)) U U', M (σ • U) (σ • U') = M U U') →
      ∑ U, ∑ U', y U * M U U' * y U' ≤ (∑ U, M U U) / N.choose (T - 1)

/-- The pairs of level `t`. -/
def pairs (N T t : ℕ) : Finset (Sets N T × Sets N (T - 1)) := {p | #(p.1.1 \ p.2.1) = t}

theorem card_pairs (hT : 1 ≤ T) (hN : T ≤ N) {t : ℕ} (ht : t ∈ levels N T) : #(pairs N T t) = N.choose (T - 1) * sets N T t := by
  rw [pairs, card_filter, Fintype.sum_prod_type_right]
  simp only [← card_filter, card_level hT hN _ ht, sum_const, card_univ, card_sets, smul_eq_mul]

theorem swap_smul {J : Sets N k} {i i' : Fin N} (h : i ∈ J.1 ↔ i' ∈ J.1) : Equiv.swap i i' • J = J := by
  refine Subtype.ext (ext fun a => ?_)
  rw [← Equiv.swap_apply_self i i' a, mem_smul, Equiv.swap_apply_self, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

theorem mean_product (x : Sets N T → Fin N → E) (ψ : Sets N (T - 1) → E) (h0 : ∀ S U, ∀ i ∈ S.1, i ∈ U.1 → ⟪x S i, ψ U⟫_ℝ = 0)
    {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) (U : Sets N (T - 1)) :
    𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), ψ (σ • U)⟫_ℝ =
      if i ∉ U.1 then (𝔼 p ∈ pairs N T #(S.1 \ U.1), ∑ a ∈ p.1.1, ⟪x p.1 a, ψ p.2⟫_ℝ) / #(S.1 \ U.1) else 0 := by
  set F : Fin N → ℝ := fun a => 𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ a), ψ (σ • U)⟫_ℝ with hF
  have zero : ∀ a ∈ S.1, a ∈ U.1 → F a = 0 := fun a h h' =>
    expect_eq_zero fun σ _ => h0 _ _ _ ((mem_smul ..).2 h) ((mem_smul ..).2 h')
  split_ifs with hU
  · exact zero i hi hU
  have same : ∀ a ∈ S.1 \ U.1, F a = F i := fun a ha =>
    expect_equiv (Equiv.mulRight (Equiv.swap i a)) (by simp) fun σ _ => by
      have h1 : Equiv.swap i a • S = S := swap_smul (by simp [hi, (mem_sdiff.1 ha).1])
      have h2 : Equiv.swap i a • U = U := swap_smul (by simp [hU, (mem_sdiff.1 ha).2])
      simp [mul_smul, h1, h2]
  have total : ∑ a ∈ S.1, F a = 𝔼 p ∈ pairs N T #(S.1 \ U.1), ∑ a ∈ p.1.1, ⟪x p.1 a, ψ p.2⟫_ℝ := by
    rw [← expect_sum_comm, ← expect_orbit (G := Equiv.Perm (Fin N)) (x := (S, U)) _ (by simp [pairs])
      (fun σ p hp => by simpa [pairs, card_sdiff_smul] using hp) fun p hp => by
        obtain ⟨σ, h1, h2⟩ := exists_smul (J := S) (J' := U) (K := p.1) (K' := p.2) (by simpa [pairs, eq_comm] using hp)
        exact ⟨σ, Prod.ext h1 h2⟩]
    exact expect_congr rfl fun σ _ => (sum_smul_val σ S fun a => ⟪x (σ • S) a, ψ (σ • U)⟫_ℝ).symm
  have pos : (#(S.1 \ U.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, hU⟩⟩).ne'
  rw [← total, ← sum_subset (sdiff_subset (t := U.1)) fun a h h' => zero a h (by simpa [h] using h'), sum_congr rfl same,
    sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ pos]

omit [InnerProductSpace ℝ E] in
theorem mean_square (x : Sets N T → Fin N → E) {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) :
    𝔼 σ : Equiv.Perm (Fin N), ‖x (σ • S) (σ i)‖ ^ 2 = 𝔼 p ∈ {p : Sets N T × Fin N | p.2 ∈ p.1.1}, ‖x p.1 p.2‖ ^ 2 :=
  expect_orbit (G := Equiv.Perm (Fin N)) (x := (S, i)) _ (by simpa using hi)
    (fun σ p hp => by simpa [mem_smul] using hp) (fun p hp => by
      obtain ⟨σ, h1, h2⟩ := exists_smul_mem (S' := p.1) (i' := p.2) hi (by simpa using hp)
      exact ⟨σ, Prod.ext h1 h2⟩) fun p : Sets N T × Fin N => ‖x p.1 p.2‖ ^ 2

theorem mean_gram (ψ : Sets N (T - 1) → E) {y : Sets N (T - 1) → ℝ} (hy : Short y) :
    𝔼 σ : Equiv.Perm (Fin N), ‖∑ U, y U • ψ (σ • U)‖ ^ 2 ≤ 𝔼 U, ‖ψ U‖ ^ 2 := by
  set M : Sets N (T - 1) → Sets N (T - 1) → ℝ := fun U U' => 𝔼 σ : Equiv.Perm (Fin N), ⟪ψ (σ • U), ψ (σ • U')⟫_ℝ with hM
  have form : ∀ x : Sets N (T - 1) → ℝ,
      𝔼 σ : Equiv.Perm (Fin N), ‖∑ U, x U • ψ (σ • U)‖ ^ 2 = ∑ U, ∑ U', x U * M U U' * x U' := fun x => by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, real_inner_smul_left]
    simp only [inner_sum, real_inner_smul_right, mul_sum, expect_sum_comm, hM, mul_expect, expect_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring
  have diag : ∑ U, M U U = ∑ U, ‖ψ U‖ ^ 2 := by
    simp only [hM, ← expect_sum_comm, real_inner_self_eq_norm_sq]
    exact (expect_congr rfl fun σ _ => Fintype.sum_equiv (MulAction.toPerm σ) _ (fun U => ‖ψ U‖ ^ 2) fun _ => rfl).trans
      (expect_const univ_nonempty _)
  rw [form, Fintype.expect_eq_sum_div_card, card_sets, ← diag]
  exact hy M (fun x => form x ▸ expect_nonneg fun _ _ => sq_nonneg _) fun τ U U' =>
    expect_equiv (Equiv.mulRight τ) (by simp) fun σ _ => by simp [mul_smul]

/-- The products of the values with one vector for each coalition, tested on `y`, are bounded by the two mean squares. -/
theorem core (x : Sets N T → Fin N → E) (ψ : Sets N (T - 1) → E) (h0 : ∀ S U, ∀ i ∈ S.1, i ∈ U.1 → ⟪x S i, ψ U⟫_ℝ = 0)
    {S : Sets N T} {i : Fin N} (hi : i ∈ S.1) {y : Sets N (T - 1) → ℝ} (hy : Short y) :
    (∑ U, y U * if i ∉ U.1 then (𝔼 p ∈ pairs N T #(S.1 \ U.1), ∑ a ∈ p.1.1, ⟪x p.1 a, ψ p.2⟫_ℝ) / #(S.1 \ U.1) else 0) ^ 2 ≤
      (𝔼 p ∈ {p : Sets N T × Fin N | p.2 ∈ p.1.1}, ‖x p.1 p.2‖ ^ 2) * 𝔼 U, ‖ψ U‖ ^ 2 := by
  have e : (∑ U, y U * if i ∉ U.1 then (𝔼 p ∈ pairs N T #(S.1 \ U.1), ∑ a ∈ p.1.1, ⟪x p.1 a, ψ p.2⟫_ℝ) / #(S.1 \ U.1) else 0) =
      𝔼 σ : Equiv.Perm (Fin N), ⟪x (σ • S) (σ i), ∑ U, y U • ψ (σ • U)⟫_ℝ := by
    simp only [← mean_product x ψ h0 hi, inner_sum, inner_smul_right, expect_sum_comm, mul_expect]
  rw [e, ← mean_square x hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mean_gram ψ hy) (expect_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (expect_mul_sq_le_sq_mul_sq _ _ _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_expect_le _ _).trans (expect_le_expect fun _ _ => abs_real_inner_le_norm _ _)) 2

end LowerBounds.Looks
