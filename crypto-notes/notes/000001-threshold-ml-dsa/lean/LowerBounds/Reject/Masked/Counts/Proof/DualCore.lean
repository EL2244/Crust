import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! # Dual families of vectors -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts.Dual
open Finset
open scoped InnerProductSpace

variable {V V' κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [Fintype κ] [DecidableEq κ] {p η : κ → V}

theorem inner_right (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) (c : κ → ℝ) (i : κ) :
    ⟪p i, ∑ j, c j • η j⟫_ℝ = c i := by
  simp [inner_sum, real_inner_smul_right, hd]

theorem inner_left (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) (c : κ → ℝ) (j : κ) :
    ⟪∑ i, c i • p i, η j⟫_ℝ = c j := by
  simp [sum_inner, real_inner_smul_left, hd]

theorem inner_both (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) (c c' : κ → ℝ) :
    ⟪∑ i, c i • p i, ∑ j, c' j • η j⟫_ℝ = ∑ i, c i * c' i := by
  simp only [sum_inner, real_inner_smul_left, inner_right hd]

omit [DecidableEq κ] in
/-- The inequality of Cauchy and Schwarz for families. -/
theorem sq_sum_le (x y : κ → V) : (∑ h, ⟪x h, y h⟫_ℝ) ^ 2 ≤ (∑ h, ‖x h‖ ^ 2) * ∑ h, ‖y h‖ ^ 2 := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun h => ‖x h‖) fun h => ‖y h‖)
  exact sq_le_sq' ((neg_le_neg (sum_le_sum fun h _ => abs_real_inner_le_norm _ _)).trans
    (by rw [← sum_neg_distrib]; exact sum_le_sum fun h _ => neg_abs_le _)) (sum_le_sum fun h _ => real_inner_le_norm _ _)

omit [DecidableEq κ] in
/-- Dropping the direction `c` from two families. -/
theorem sum_drop (x y : κ → V) {c : κ → ℝ} {s : ℝ} (hs : s = ∑ h, c h ^ 2) (h0 : s ≠ 0) :
    ∑ h, ⟪x h - (c h / s) • ∑ i, c i • x i, y h - (c h / s) • ∑ i, c i • y i⟫_ℝ =
      ∑ h, ⟪x h, y h⟫_ℝ - ⟪∑ i, c i • x i, ∑ i, c i • y i⟫_ℝ / s := by
  set X := ∑ i, c i • x i with hX
  set Y := ∑ i, c i • y i with hY
  have e1 : ∑ h, c h / s * ⟪x h, Y⟫_ℝ = ⟪X, Y⟫_ℝ / s := by
    rw [hX, sum_inner, sum_div]; exact sum_congr rfl fun h _ => by rw [real_inner_smul_left]; ring
  have e2 : ∑ h, c h / s * ⟪X, y h⟫_ℝ = ⟪X, Y⟫_ℝ / s := by
    rw [hY, inner_sum, sum_div]; exact sum_congr rfl fun h _ => by rw [real_inner_smul_right]; ring
  have e3 : ∑ h, c h / s * (c h / s * ⟪X, Y⟫_ℝ) = ⟪X, Y⟫_ℝ / s := by
    have : ∀ h, c h / s * (c h / s * ⟪X, Y⟫_ℝ) = c h ^ 2 * (⟪X, Y⟫_ℝ / s ^ 2) := fun h => by ring
    simp_rw [this]
    rw [← sum_mul, ← hs]; field_simp
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sum_sub_distrib, e1, e2, e3]
  ring

omit [Fintype κ] in
theorem one_le (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) {m : ℝ} (hm : ∀ i, ‖p i‖ ^ 2 ≤ m) (i : κ) :
    1 ≤ m * ‖η i‖ ^ 2 := by
  have h1 := real_inner_le_norm (p i) (η i)
  rw [hd, if_pos rfl] at h1
  calc (1 : ℝ) ≤ (‖p i‖ * ‖η i‖) ^ 2 := one_le_pow₀ h1
    _ ≤ m * ‖η i‖ ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

/-- The largest eigenvalue of the Gram matrix of the duals is its trace less the others, which the inequality of means
bounds from below. -/
theorem peak (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) {m : ℝ} (hm : ∀ i, ‖p i‖ ^ 2 ≤ m) (h0 : 0 < m)
    (hT : (0 : ℝ) < Fintype.card κ) (c : κ → ℝ) : ‖∑ i, c i • η i‖ ^ 2 ≤
      (∑ i, ‖η i‖ ^ 2 - (Fintype.card κ - 1) ^ 2 / (Fintype.card κ * m)) * ∑ i, c i ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, c i ^ 2 := ⟨_, rfl⟩
  rcases (hs ▸ sum_nonneg fun i _ => sq_nonneg (c i) : 0 ≤ s).eq_or_lt with e | e
  · have : ∀ i, c i = 0 := fun i =>
      pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 (hs ▸ e.symm) i (mem_univ _))
    simp [this]
  have key := sq_sum_le (fun h => p h - (c h / s) • ∑ i, c i • p i) fun h => η h - (c h / s) • ∑ i, c i • η i
  have pos : 0 ≤ ∑ h, ‖η h - (c h / s) • ∑ i, c i • η i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [← real_inner_self_eq_norm_sq] at key pos
  rw [sum_drop _ _ hs e.ne'] at pos
  rw [sum_drop _ _ hs e.ne', sum_drop _ _ hs e.ne', sum_drop _ _ hs e.ne', inner_both hd] at key
  simp only [real_inner_self_eq_norm_sq, hd, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sq, ← hs,
    div_self e.ne'] at key pos
  have h1 : ∑ h, ‖p h‖ ^ 2 - ‖∑ i, c i • p i‖ ^ 2 / s ≤ Fintype.card κ * m :=
    (sub_le_self _ (by positivity)).trans ((sum_le_sum fun h _ => hm h).trans (by simp))
  have h2 := (div_le_iff₀' (mul_pos hT h0)).2 (key.trans (mul_le_mul_of_nonneg_right h1 pos))
  rw [← hs, ← div_le_iff₀ e]
  linarith

theorem gap (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) {t : ℝ} (ht : 0 ≤ t) {c : κ → ℝ}
    (h : ‖∑ i, c i • η i‖ ^ 2 ≤ t * ∑ i, c i ^ 2) : ∑ i, c i ^ 2 ≤ t * ‖∑ i, c i • p i‖ ^ 2 := by
  have h1 := real_inner_mul_inner_self_le (∑ i, c i • p i) (∑ i, c i • η i)
  rw [inner_both hd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  simp only [← sq] at h1
  rcases (sum_nonneg fun i _ => sq_nonneg (c i) : 0 ≤ ∑ i, c i ^ 2).eq_or_lt with e | e
  · rw [← e]; positivity
  · have := h1.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    exact le_of_mul_le_mul_right (by nlinarith) e

/-- Duals within the spans of two families with one Gram matrix have the same lengths. -/
theorem norm_eq {p' η' : κ → V'} (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0)
    (hd' : ∀ i j, ⟪p' i, η' j⟫_ℝ = if i = j then 1 else 0) (hG : ∀ i j, ⟪p i, p j⟫_ℝ = ⟪p' i, p' j⟫_ℝ) {j : κ}
    (h : η j ∈ Submodule.span ℝ (Set.range p)) (h' : η' j ∈ Submodule.span ℝ (Set.range p')) : ‖η j‖ ^ 2 = ‖η' j‖ ^ 2 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h'
  have e1 : ⟪η j, η j⟫_ℝ = c j := by nth_rw 1 [← hc]; exact inner_left hd c j
  have e2 : ⟪η' j, η' j⟫_ℝ = c' j := by nth_rw 1 [← hc']; exact inner_left hd' c' j
  have e3 : ⟪∑ i, c i • p' i, η' j⟫_ℝ = c' j := by
    rw [← inner_left hd c' j, ← hc, ← hc', real_inner_comm]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hG]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, e1, e2, ← e3, inner_left hd']

theorem inner_even {γ : ℝ} (hG : ∀ i j, ⟪p i, p j⟫_ℝ = if i = j then 1 else γ) (c : κ → ℝ) (i : κ) :
    ⟪p i, ∑ j, c j • p j⟫_ℝ = (1 - γ) * c i + γ * ∑ j, c j := by
  have : ∀ j, ⟪p i, c j • p j⟫_ℝ = (if i = j then (1 - γ) * c j else 0) + γ * c j := fun j => by
    rw [real_inner_smul_right, hG]; split_ifs <;> ring
  simp [inner_sum, this, sum_add_distrib, mul_sum]

theorem gap_even {γ : ℝ} (h0 : 0 ≤ γ) (hG : ∀ i j, ⟪p i, p j⟫_ℝ = if i = j then 1 else γ) (c : κ → ℝ) :
    (1 - γ) * ∑ i, c i ^ 2 ≤ ‖∑ i, c i • p i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, inner_even hG, mul_add, sum_add_distrib, ← sum_mul]
  have : ∑ i, c i * ((1 - γ) * c i) = (1 - γ) * ∑ i, c i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  nlinarith [mul_nonneg h0 (sq_nonneg (∑ i, c i))]

theorem norm_even {γ : ℝ} (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) (h1 : γ < 1)
    (h2 : 0 < 1 + (Fintype.card κ - 1) * γ) (hG : ∀ i j, ⟪p i, p j⟫_ℝ = if i = j then 1 else γ) {j : κ}
    (h : η j ∈ Submodule.span ℝ (Set.range p)) : ‖η j‖ ^ 2 = (1 - γ / (1 + (Fintype.card κ - 1) * γ)) / (1 - γ) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  have e1 : ⟪η j, η j⟫_ℝ = c j := by nth_rw 1 [← hc]; exact inner_left hd c j
  have e2 : ∀ i, (1 - γ) * c i + γ * ∑ k, c k = if i = j then 1 else 0 := fun i => by rw [← inner_even hG, hc, hd]
  have e3 : (1 + (Fintype.card κ - 1) * γ) * ∑ k, c k = 1 := by
    have := sum_congr rfl fun i (_ : i ∈ univ) => e2 i
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at this
    linarith
  have e4 := e2 j
  rw [if_pos rfl, eq_div_of_mul_eq h2.ne' ((mul_comm _ _).trans e3)] at e4
  rw [← real_inner_self_eq_norm_sq, e1, eq_div_iff (sub_pos.2 h1).ne']
  rw [mul_one_div] at e4
  linarith

theorem peak_even {γ : ℝ} (hd : ∀ i j, ⟪p i, η j⟫_ℝ = if i = j then 1 else 0) (h0 : 0 ≤ γ)
    (hG : ∀ i j, ⟪p i, p j⟫_ℝ = if i = j then 1 else γ) (h : ∀ j, η j ∈ Submodule.span ℝ (Set.range p)) (c : κ → ℝ) :
    (1 - γ) * ‖∑ i, c i • η i‖ ^ 2 ≤ ∑ i, c i ^ 2 := by
  obtain ⟨d, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (Submodule.sum_mem _ fun i (_ : i ∈ univ) => Submodule.smul_mem _ (c i) (h i))
  have e1 : ‖∑ i, c i • η i‖ ^ 2 = ∑ i, d i * c i := by
    rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [← hc]; exact inner_both hd d c
  have e2 := gap_even h0 hG d
  have e3 := sum_mul_sq_le_sq_mul_sq univ d c
  rw [hc] at e2
  rw [← e1] at e3
  have hc0 : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rcases le_or_gt (1 - γ) 0 with g | g
  · exact (mul_nonpos_of_nonpos_of_nonneg g (sq_nonneg _)).trans hc0
  rcases (sq_nonneg ‖∑ i, c i • η i‖).eq_or_lt with e | e
  · rw [← e, mul_zero]; exact hc0
  · exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left e3 g.le, mul_le_mul_of_nonneg_right e2 hc0]) e

end LowerBounds.Reject.Masked.Counts.Dual
