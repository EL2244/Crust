import Refine.MoulinHelped.Core.Statement.Readings.Fields
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # Coefficients of Lagrange's basis polynomials -/
noncomputable section
namespace Refine.Helped
open Rust hiding slice_eq array_eq
open moulin_core
open Finset Polynomial
variable {K ι : Type} [Field K]

theorem coeff_X_sub_C_mul (P : K[X]) (b : K) (k : ℕ) :
    ((X - C b) * P).coeff k = (if k = 0 then 0 else P.coeff (k - 1)) - b * P.coeff k := by
  rw [mul_comm]
  cases k with
  | zero => simp [mul_sub, mul_comm]
  | succ k => rw [coeff_mul_X_sub_C]; simp [mul_comm]

theorem coeff_quotient {P Q : K[X]} {a : K} (h : P = (X - C a) * Q) (c : ℕ) :
    Q.coeff c = P.coeff (c + 1) + a * Q.coeff (c + 1) := by
  rw [h, coeff_X_sub_C_mul]; simp

theorem coeff_quotient_top {Q : K[X]} {f : ℕ} (h : Q.natDegree ≤ f) : Q.coeff (f + 1) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

open Classical in
theorem prod_sub_erase (s : Finset ι) (v : ι → K) {a : ι} (ha : a ∈ s) :
    ∏ b ∈ s, (X - C (v b)) = (X - C (v a)) * ∏ b ∈ s.erase a, (X - C (v b)) :=
  (mul_prod_erase s (fun b => X - C (v b)) ha).symm

open Classical in
theorem natDegree_prod_erase (s : Finset ι) (v : ι → K) {a : ι} (ha : a ∈ s) :
    (∏ b ∈ s.erase a, (X - C (v b))).natDegree = #s - 1 := by
  rw [natDegree_prod _ _ fun b _ => X_sub_C_ne_zero (v b)]
  simp [card_erase_of_mem ha]

open Classical in
theorem basis_eq_C_mul (s : Finset ι) (v : ι → K) (a : ι) :
    Lagrange.basis s v a = C (∏ b ∈ s.erase a, (v a - v b))⁻¹ * ∏ b ∈ s.erase a, (X - C (v b)) := by
  rw [Lagrange.basis, ← prod_inv_distrib, map_prod, ← prod_mul_distrib]
  rfl

open Classical in
theorem basis_coeff (s : Finset ι) (v : ι → K) (a : ι) (c : ℕ) :
    (Lagrange.basis s v a).coeff c = (∏ b ∈ s.erase a, (X - C (v b))).coeff c * (∏ b ∈ s.erase a, (v a - v b))⁻¹ := by
  rw [basis_eq_C_mul, coeff_C_mul, mul_comm]
end Refine.Helped
