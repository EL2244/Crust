import Graupel.Keygen.Program.Proof.Roots
/-! # The cyclotomic polynomial, three matrices with inverses, and the product at points -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Polynomial Sizes

/-- The coefficients of the 77th cyclotomic polynomial, lowest first. -/
def table : List ℤ := [1, -1, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 1, 0, -1, 0, 1, 0, -1, 1, 0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, -1, 1]
theorem cyclotomic_eq : cyclotomic 77 Fp = ∑ f ∈ range 61, C ((table.getD f 0 : ℤ) : Fp) * X ^ f := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h := cyclotomic_expand_eq_cyclotomic_mul (p := 7) (n := 11) (by norm_num) (by norm_num) Fp
  refine mul_right_cancel₀ (cyclotomic_ne_zero 11 Fp) (h.symm.trans ?_)
  rw [cyclotomic_prime Fp 11, map_sum]
  simp only [table, sum_range_succ, range_zero, sum_empty, List.getD_cons_succ, List.getD_cons_zero, map_pow, expand_X, Int.cast_one,
    Int.cast_neg, Int.cast_zero, map_one, map_neg, map_zero]
  ring

namespace Remainder
/-- The polynomial with the coefficients c, and the coefficients of a remainder. -/
def poly {n : ℕ} (e : ℕ → ℕ) (c : Fin n → Fp) : Fp[X] := ∑ j, C (c j) * X ^ e j
def red (f : Fp[X]) : Fin 60 → Fp := fun d => (f %ₘ cyclotomic 77 Fp).coeff d
theorem monic : (cyclotomic 77 Fp).Monic := cyclotomic.monic 77 Fp
theorem deg : (cyclotomic 77 Fp).degree = 60 := by rw [degree_cyclotomic]; rfl
theorem poly_coeff {n : ℕ} {f : Fp[X]} (h : f.degree < n) : poly id (fun d : Fin n => f.coeff d) = f := by
  conv_rhs => rw [← sum_fin (fun i a => C a * X ^ i) (by simp) h |>.trans (sum_C_mul_X_pow_eq f) |>.symm.symm]
  rfl
theorem poly_red (f : Fp[X]) : poly id (red f) = f %ₘ cyclotomic 77 Fp :=
  poly_coeff (n := 60) ((degree_modByMonic_lt f monic).trans_eq deg)
theorem reduced_mul {n : ℕ} (e : ℕ → ℕ) (w : Fin n → Fp) : (reduced e).mulVec w = red (poly e w) := funext fun d => by
  have := map_sum (modByMonicHom (cyclotomic 77 Fp)) (fun j : Fin n => w j • (X ^ e j : Fp[X])) univ
  simp only [modByMonicHom_apply, smul_eq_C_mul] at this
  rw [red, poly, this, finsetSum_coeff, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun j _ => by rw [← smul_eq_C_mul, smul_modByMonic, coeff_smul, reduced, mul_comm]; rfl
theorem red_eq {f g : Fp[X]} : red f = red g ↔ cyclotomic 77 Fp ∣ f - g := by
  rw [← modByMonic_eq_zero_iff_dvd monic, sub_modByMonic, sub_eq_zero, ← poly_red, ← poly_red]
  exact ⟨fun h => h ▸ rfl, fun h => funext fun d => by rw [red, red, ← poly_red, ← poly_red, h]⟩
theorem dvd_red (f : Fp[X]) : cyclotomic 77 Fp ∣ poly id (red f) - f := by
  rw [poly_red, modByMonic_eq_sub_mul_div f, sub_sub_cancel_left]; exact (dvd_mul_right _ _).neg_right
theorem powers_mul {n : ℕ} (c : Fin n → Fp) (k : Fin 119) : (powers n).mulVec c k = (poly id c).eval (rootOf 120 ^ k.val) := by
  rw [poly, eval_finsetSum, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun d _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]; rfl
theorem root120 : rootOf 120 = 12822336864175 := by
  show (7 : ZMod 16476570255361) ^ 137304752128 = 12822336864175
  reduce_mod_char
theorem root5 : rootOf 5 = 13148289651916 := by
  show (7 : ZMod 16476570255361) ^ 3295314051072 = 13148289651916
  reduce_mod_char
end Remainder
open Remainder
theorem unit_power : IsUnit (reduced (n := 60) exponent).det := by
  have each (d : Fin 60) : ∃ w, (reduced (n := 60) exponent).mulVec w = Pi.single d 1 := by
    refine ⟨fun i => (coord 7 3 (i / 10) (2 * d) * coord 11 2 (i % 10) (8 * d) : ℤ), ?_⟩
    have one : red (X ^ d.val) = Pi.single d 1 := funext fun i => by
      rw [red, (modByMonic_eq_self_iff monic).2 (by rw [deg, degree_X_pow]; exact_mod_cast d.2), coeff_X_pow, Pi.single_apply]
      simp [Fin.ext_iff]
    rw [reduced_mul, ← one, red_eq, ← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero, poly, map_sum, map_pow, AdjoinRoot.mk_X]
    have z : Z ^ d.val = (Z ^ 11) ^ (2 * d.val) * (Z ^ 7) ^ (8 * d.val) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, show 11 * (2 * d.val) + 7 * (8 * d.val) = 77 * d.val + d.val by ring, pow_add, pow_mul,
        full, one_pow, one_mul]
    rw [show AdjoinRoot.root _ = Z from rfl, z, power_eq (g := 3) (by norm_num) seven (by decide) (by decide),
      power_eq (g := 2) (by norm_num) eleven (by decide) (by decide), sum_mul_sum]
    refine Eq.trans (sum_congr rfl fun (i : Fin 60) _ => ?_) ((Fin.sum_univ_eq_sum_range (fun i =>
      ((coord 7 3 (i / 10) (2 * d) * coord 11 2 (i % 10) (8 * d) : ℤ) : AdjoinRoot _) * Z ^ exponent i) 60).trans ?_)
    · rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_intCast]
    refine (sum_runs _ 10 6).trans (sum_congr rfl fun b _ => sum_congr rfl fun c hc => ?_)
    have hc := mem_range.1 hc
    rw [unit_eq, show (10 * b + c) / 10 = b by omega, show (10 * b + c) % 10 = c by omega]
    push_cast
    ring
  choose w hw using each
  refine Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i d => w d i) (Matrix.ext fun i d => ?_)
  have := congrFun (hw d) i
  rw [Matrix.one_apply, ← Pi.single_apply, ← this]; rfl
theorem unit_powers : IsUnit (powers 119).det := by
  have prim : IsPrimitiveRoot (rootOf 120) 120 := by
    rw [root120]
    exact .mk_of_lt _ (by norm_num) (by decide +kernel) (fun l h1 h2 => (show ∀ l < 120, 0 < l → (12822336864175 : Fp) ^ l ≠ 1 by
      decide +kernel) l h2 h1)
  refine isUnit_iff_ne_zero.2 ((Matrix.det_vandermonde_ne_zero_iff (v := fun k : Fin 119 => rootOf 120 ^ k.val)).2 fun a b e => ?_)
  exact Fin.ext (prim.pow_inj (by omega) (by omega) e)
theorem unit_parts : IsUnit toParts.det := by
  refine Matrix.isUnit_det_of_left_inverse (B := Matrix.of ![![14022645714306, 3294370978775, 2629657930383, 13006465887257], ![3294370978775, 2629657930383, 13006465887257, 14022645714306], ![2629657930383, 13006465887257, 14022645714306, 3294370978775], ![13006465887257, 14022645714306, 3294370978775, 2629657930383]]) ?_
  unfold toParts
  rw [root5]
  decide +kernel
theorem multiplies : Multiplies := by
  refine ⟨Matrix.nonsing_inv_mul _ unit_parts, fun u v => ?_⟩
  let a := poly id (red (poly exponent u)); let b := poly id (red (poly exponent v))
  have low (f : Fp[X]) : (poly id (red f)).natDegree ≤ 59 := by
    have := (degree_modByMonic_lt f monic).trans_eq deg
    rw [poly_red]; exact natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ this)
  have top : (a * b).degree < (119 : ℕ) := degree_le_natDegree.trans_lt (by
    exact_mod_cast natDegree_mul_le.trans_lt (Nat.lt_succ_of_le (add_le_add (low _) (low _))))
  have values : toPoints.mulVec u * toPoints.mulVec v = (powers 119).mulVec fun d => (a * b).coeff d := funext fun k => by
    rw [powers_mul, poly_coeff top, eval_mul, Pi.mul_apply, toPoints, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, reduced_mul,
      reduced_mul, powers_mul, powers_mul]
  have back : (reduced exponent).mulVec (fromPoints.mulVec (toPoints.mulVec u * toPoints.mulVec v)) = red (a * b) := by
    rw [values, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, fromPoints, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ unit_power, Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit_powers, Matrix.mul_one,
      reduced_mul, poly_coeff top]
  rw [reduced_mul, red_eq] at back
  have := (back.add ((dvd_red (poly exponent u)).mul_right b)).add ((dvd_red (poly exponent v)).mul_left (poly exponent u))
  show _ ∣ poly exponent _ - poly exponent u * poly exponent v
  convert this using 1
  simp only [a, b]; ring
end Graupel.Keygen.Program
