import Ml87.Glaze.Moulin.Engine.Program
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Common.MLDSA
import Shared.Gauss.Lemmas.SampDefs
import Moulin.Model.Nonce
import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Glaze.Moulin.Statement.Sampler
-- A copy of `MoulinUnaided.Proof.Placing.A5`, cut to what is used here, with no constant changed.
noncomputable section
namespace MoulinUnaided.Proof.Placing
open Finset

theorem sum_count {ι : Type} [Fintype ι] [DecidableEq ι] (l : List (ι × ι)) (y : ι → ℝ) (i : ι) :
    ∑ j, ((l.countP fun p => p = (i, j)) + (l.countP fun p => p = (j, i)) : ℝ) * y j =
      (l.map fun p => (if p.1 = i then y p.2 else 0) + if p.2 = i then y p.1 else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    rw [List.map_cons, List.sum_cons, ← ih]
    have e : ((if u = i then y v else 0) + if v = i then y u else 0) =
        ∑ j, ((if (u, v) = (i, j) then 1 else 0 : ℝ) + if (u, v) = (j, i) then 1 else 0) * y j := by
      simp only [add_mul, sum_add_distrib, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
        sum_ite_irrel, sum_const_zero]
    rw [e, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [List.countP_cons, decide_eq_true_eq]
    push_cast
    ring
theorem schur {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (h0 : ∀ i j, 0 ≤ M i j) (hs : ∀ i j, M i j = M j i) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ∑ j, M i j * w j ≤ c * w i) (y : ι → ℝ) :
    ∑ i, (∑ j, M i j * y j) ^ 2 ≤ c ^ 2 * ∑ i, y i ^ 2 := by
  have a (i) : (∑ j, M i j * y j) ^ 2 ≤ c * w i * ∑ j, M i j * (y j ^ 2 / w j) := by
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun j => M i j * w j) (g := fun j => M i j * (y j ^ 2 / w j))
      (fun j _ => mul_nonneg (h0 i j) (hw j).le) (fun j _ => mul_nonneg (h0 i j) (div_nonneg (sq_nonneg _) (hw j).le))
      fun j _ => le_of_eq (by have := (hw j).ne'; field_simp)).trans ?_
    exact mul_le_mul_of_nonneg_right (h i) (sum_nonneg fun j _ => mul_nonneg (h0 i j) (div_nonneg (sq_nonneg _) (hw j).le))
  refine (sum_le_sum fun i _ => a i).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have e : ∑ i, c * w i * (M i j * (y j ^ 2 / w j)) = c * (y j ^ 2 / w j) * ∑ i, M j i * w i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hs i j]; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left (h j) (mul_nonneg hc (div_nonneg (sq_nonneg _) (hw j).le))).trans (le_of_eq ?_)
  have := (hw j).ne'; field_simp
open Classical
end MoulinUnaided.Proof.Placing
