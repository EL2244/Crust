import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.InnerProductSpace.Basic
/-! # The orthogonal split of a vector-valued function of independent choices -/
noncomputable section
namespace LowerBounds.Epochs
open Finset Function
open scoped BigOperators InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The mean of vectors. -/
def avg {B : Type} [Fintype B] (f : B → H) : H := (Fintype.card B : ℝ)⁻¹ • ∑ a, f a

theorem inner_avg {B : Type} [Fintype B] (x : H) (f : B → H) : ⟪x, avg f⟫_ℝ = 𝔼 a, ⟪x, f a⟫_ℝ := by
  rw [avg, real_inner_smul_right, inner_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]

theorem expect_update (e : ι) (f : (∀ e, A e) → ℝ) : 𝔼 u, f u = 𝔼 u, 𝔼 U : A e, f (update u e U) := by
  have inv : Involutive fun p : (∀ e, A e) × A e => (update p.1 e p.2, p.1 e) := fun p => by simp
  have a := expect_equiv (s := univ) (t := univ) inv.toPerm (f := fun p => f (update p.1 e p.2)) (g := fun p => f p.1) (by simp)
    fun _ _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at a
  rw [a]
  exact expect_congr rfl fun u _ => (expect_const univ_nonempty _).symm

theorem expect_one (e : ι) (g : A e → ℝ) : 𝔼 u : ∀ e, A e, g (u e) = 𝔼 U, g U := by
  rw [expect_update e]
  simp only [update_self]
  exact expect_const univ_nonempty _

/-- The mean of `φ` given the choice `e`. -/
def given (φ : (∀ e, A e) → H) (e : ι) (U : A e) : H := avg fun u => φ (update u e U)

theorem inner_given (φ : (∀ e, A e) → H) (e : ι) (g : A e → H) : 𝔼 U, ⟪g U, given φ e U⟫_ℝ = 𝔼 u, ⟪g (u e), φ u⟫_ℝ := by
  rw [expect_update e, expect_comm]
  simp only [given, inner_avg, update_self]

theorem avg_given (φ : (∀ e, A e) → H) (e : ι) : avg (given φ e) = avg φ :=
  ext_inner_left ℝ fun x => by rw [inner_avg, inner_avg, inner_given φ e fun _ => x]

/-- The mean and the parts that read one choice each are orthogonal, so their squares sum to at most the mean square. -/
theorem split (φ : (∀ e, A e) → H) : ‖avg φ‖ ^ 2 + ∑ e, 𝔼 U, ‖given φ e U - avg φ‖ ^ 2 ≤ 𝔼 u, ‖φ u‖ ^ 2 := by
  set m := avg φ with hm
  set d : ∀ e, A e → H := fun e U => given φ e U - m with hd
  have zero : ∀ x e, 𝔼 U, ⟪x, d e U⟫_ℝ = 0 := fun x e => by
    simp only [hd, inner_sub_right]
    rw [expect_sub_distrib, ← inner_avg, avg_given, expect_const univ_nonempty, sub_self]
  have zero' : ∀ x e, 𝔼 u : ∀ e, A e, ⟪x, d e (u e)⟫_ℝ = 0 := fun x e => (expect_one e fun U => ⟪x, d e U⟫_ℝ).trans (zero x e)
  have own : ∀ e, 𝔼 u, ⟪d e (u e), φ u⟫_ℝ = 𝔼 U, ‖d e U‖ ^ 2 := fun e => by
    rw [← inner_given φ e (d e), ← add_zero (𝔼 U, ‖d e U‖ ^ 2), ← zero m e, ← expect_add_distrib]
    refine expect_congr rfl fun U _ => ?_
    rw [← real_inner_self_eq_norm_sq, real_inner_comm (d e U) m, ← inner_add_right, hd, sub_add_cancel]
  have cross : ∀ e e', 𝔼 u : ∀ e, A e, ⟪d e (u e), d e' (u e')⟫_ℝ = if e = e' then 𝔼 U, ‖d e U‖ ^ 2 else 0 := fun e e' => by
    split_ifs with h
    · subst h
      simp only [real_inner_self_eq_norm_sq]
      exact expect_one e fun U => ‖d e U‖ ^ 2
    · rw [expect_update e']
      exact expect_eq_zero fun u _ => by simp only [update_self, update_of_ne h, zero]
  have a : 𝔼 u, ⟪m + ∑ e, d e (u e), φ u⟫_ℝ = ‖m‖ ^ 2 + ∑ e, 𝔼 U, ‖d e U‖ ^ 2 := by
    simp only [inner_add_left, sum_inner, expect_add_distrib, expect_sum_comm, own]
    rw [← inner_avg, real_inner_self_eq_norm_sq]
  have b : 𝔼 u : ∀ e, A e, ‖m + ∑ e, d e (u e)‖ ^ 2 = ‖m‖ ^ 2 + ∑ e, 𝔼 U, ‖d e U‖ ^ 2 := by
    simp only [norm_add_sq_real, ← real_inner_self_eq_norm_sq (∑ e, d e _), sum_inner, inner_sum, expect_add_distrib, ← mul_expect,
      expect_sum_comm, zero', cross, expect_const univ_nonempty]
    simp
  have c : 0 ≤ 𝔼 u, ‖(m + ∑ e, d e (u e)) - φ u‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  simp only [norm_sub_sq_real, expect_add_distrib, expect_sub_distrib, ← mul_expect, a, b] at c
  linarith

end LowerBounds.Epochs
