import Pingo.Robust.Statement.Responses
import Pingo.Seeds.Proof.Sharing
/-! # Rows and weighted Shamir points -/
noncomputable section
namespace Pingo.Robust.Proof
open Finset Common Seeds Seeds.Proof Classical
open scoped Polynomial
namespace Responses
variable {N d : ℕ} {F : Type} [Field F] (π : Places N F)

/-- The weights of `S` interpolate each polynomial of degree under `#S` at 0. -/
theorem interpolates (S : Finset (Fin N)) {g : F[X]} (h : g.degree < #S) : ∑ j ∈ S, weight π S j * g.eval (π.x j) = g.eval 0 := by
  have e := Lagrange.eq_interpolate (s := S) (v := π.x) π.inj.injOn (f := g) h
  conv_rhs => rw [e, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, Lagrange.basis, Polynomial.eval_prod, weight]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  rw [← neg_sub (π.x l), inv_neg, zero_sub, neg_mul_neg, div_eq_inv_mul]

theorem sum_points (p : Sets N d → F) {S : Finset (Fin N)} (h : #S = d + 1) : ∑ i ∈ S, weight π S i * π.point p i = value p := by
  rw [← eval_poly_zero π, ← interpolates π S ((degree_poly π p).trans_lt (by rw [h]; exact_mod_cast d.lt_succ_self))]
  simp only [eval_poly_at]
end Responses

theorem points : Points := by
  intro N d F _ π p
  refine ⟨fun i l => ⟨?_, fun p' h => sum_congr rfl fun U hU => by rw [h U (mem_filter.1 hU).2.1 (mem_filter.1 hU).2.2]⟩,
    fun i => ⟨funext fun l => ?_, ?_⟩, fun S C h => ?_⟩
  · simp only [row, and_comm (a := i ∉ _), mul_comm (π.phi _ (π.x i))]
  · rw [row, Places.point, sum_filter, sum_filter]
    refine sum_congr rfl fun U _ => ?_
    by_cases a : i ∈ U.1 <;> by_cases b : l ∈ U.1 <;> simp [without, a, b]
    ring
  · rw [value, Places.point, sum_filter]
    exact sum_congr rfl fun U _ => by by_cases a : i ∈ U.1 <;> simp [without, a]
  · rw [← Responses.sum_points π p h, ← sum_inter_add_sum_sdiff S C, eq_sub_iff_add_eq, add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [point_congr π (p' := p) fun U hU => if_neg (not_hidden (mem_inter.1 hi).2 hU)]

end Pingo.Robust.Proof
