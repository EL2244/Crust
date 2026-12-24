import Gyre.Adaptive.Proof.Defs
import Gyre.Engine.Proof.Points
/-! # The polynomials that vanish at the fallen parties -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {F : Finset (Party p)} {j : Party p}

theorem bump_eval (F : Finset (Party p)) (y : Fq) : (bump F).eval y = ∏ c ∈ F, (1 - (point c)⁻¹ * y) := by
  simp [bump, eval_prod]
theorem bump_zero (F : Finset (Party p)) : (bump F).eval 0 = 1 := by simp [bump_eval]
theorem bump_empty : bump (∅ : Finset (Party p)) = 1 := by simp [bump]
theorem bump_root (hN : p.N ≤ 128) (h : j ∈ F) : (bump F).eval (point j) = 0 := by
  rw [bump_eval]
  exact prod_eq_zero h (by rw [inv_mul_cancel₀ (point_ne_zero hN j), sub_self])
theorem bump_natDegree (F : Finset (Party p)) : (bump F).natDegree ≤ #F := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _c ∈ F, 1 := sum_le_sum fun c _ => by compute_degree
    _ = #F := by simp
theorem bump_insert (h : j ∉ F) : bump (insert j F) = bump F - C (point j)⁻¹ * X * bump F := by
  rw [bump, prod_insert h, bump]; ring
/-- The coefficients of a polynomial of degree at most `f` give it back. -/
theorem poly_coeff {P : Fq[X]} (h : P.natDegree ≤ p.f) : Poly.poly (p := p) (fun k => P.coeff k) = P := by
  rw [Poly.poly, ← Finset.sum_range fun k => monomial k (P.coeff k)]
  exact (P.as_sum_range' _ (Nat.lt_succ_of_le h)).symm
theorem bumpCoef_poly (h : #F ≤ p.f) : (bumpCoef F).poly = bump F := poly_coeff ((bump_natDegree F).trans h)
theorem bumpCoef_zero (F : Finset (Party p)) : bumpCoef F 0 = 1 := by
  show (bump F).coeff 0 = 1
  rw [coeff_zero_eq_eval_zero, bump_zero]
theorem bumpCoef_at (hN : p.N ≤ 128) (h : #F ≤ p.f) (hj : j ∈ F) : (bumpCoef F).at j = 0 := by
  rw [← Poly.eval_poly, bumpCoef_poly h, bump_root hN hj]
theorem dent_poly' (h : #F < p.f) (j : Party p) : (dent F j).poly = C (point j)⁻¹ * X * bump F := by
  refine poly_coeff (natDegree_mul_le.trans ?_)
  have h1 : (C (point j)⁻¹ * X : Fq[X]).natDegree ≤ 1 := by compute_degree
  have := bump_natDegree F
  omega
theorem dent_poly (h : #F < p.f) (hj : j ∉ F) : (dent F j).poly = bump F - bump (insert j F) := by
  rw [dent_poly' h, bump_insert hj]; ring
theorem dent_zero (F : Finset (Party p)) (j : Party p) : dent F j 0 = 0 := by
  show (C (point j)⁻¹ * X * bump F).coeff 0 = 0
  simp [coeff_zero_eq_eval_zero]
theorem dent_eval_zero (F : Finset (Party p)) (j : Party p) : (dent F j).poly.eval 0 = 0 := by
  rw [Poly.eval_zero_poly, dent_zero]
theorem dent_root (hN : p.N ≤ 128) (h : #F < p.f) {c : Party p} (hc : c ∈ F) : (dent F j).poly.eval (point c) = 0 := by
  rw [dent_poly' h, eval_mul, bump_root hN hc, mul_zero]
theorem dent_at (hN : p.N ≤ 128) (h : #F < p.f) {c : Party p} (hc : c ∈ F) : (dent F j).at c = 0 := by
  rw [← Poly.eval_poly, dent_root hN h hc]
theorem one_poly : Poly.poly (p := p) (Pi.single 0 1) = 1 := by
  have : (Pi.single 0 1 : Poly p) = fun k : Fin (p.f + 1) => (1 : Fq[X]).coeff k := by
    funext k; rw [coeff_one, Pi.single_apply]; exact if_congr Fin.ext_iff rfl rfl
  rw [this, poly_coeff (by simp)]
end Gyre.Adaptive
