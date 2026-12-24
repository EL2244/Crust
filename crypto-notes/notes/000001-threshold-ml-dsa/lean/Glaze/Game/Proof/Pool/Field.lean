import Glaze.Game.Statement.Relation
/-! # The cubic extension is a field

Seven is no cube modulo `P`, so a product with an element other than zero is a bijection. -/
noncomputable section
namespace Glaze.Game.Hybrid
open Polynomial

theorem seven_no_cube (b : Score) : b ^ 3 ≠ 7 := fun h => by
  have b0 : b ≠ 0 := by
    rintro rfl
    revert h; show ((0 : ZMod 16476570255361) ^ 3 = 7 → False); decide +kernel
  have e := ZMod.pow_card_sub_one_eq_one b0
  rw [show prime - 1 = 3 * 5492190085120 by norm_num, pow_mul, h] at e
  revert e; show ((7 : ZMod 16476570255361) ^ 5492190085120 = 1 → False); reduce_mod_char; decide
theorem Ext.mul_comm (a b : Ext) : a.mul b = b.mul a := by
  funext j; fin_cases j <;> simp [Ext.mul] <;> ring
theorem Ext.mul_add (a b c : Ext) : a.mul (b + c) = a.mul b + a.mul c := by
  funext j; fin_cases j <;> simp [Ext.mul] <;> ring
theorem Ext.mul_sub (a b c : Ext) : a.mul (b - c) = a.mul b - a.mul c := by
  funext j; fin_cases j <;> simp [Ext.mul] <;> ring
theorem Ext.mul_smul (a b : Ext) (x : Score) : a.mul (x • b) = x • a.mul b := by
  funext j; fin_cases j <;> simp [Ext.mul] <;> ring
theorem Ext.mul_zero (a : Ext) : a.mul 0 = 0 := by
  funext j; fin_cases j <;> simp [Ext.mul]
theorem Ext.mul_eq_zero {a b : Ext} (h : a.mul b = 0) : a = 0 ∨ b = 0 := by
  let f (a : Ext) : Score[X] := C (a 2) * X ^ 2 + C (a 1) * X + C (a 0)
  have irr : Prime (X ^ 3 - C (7 : Score)) := (X_pow_sub_C_irreducible_of_prime Nat.prime_three seven_no_cube).prime
  have small (a : Ext) (d : X ^ 3 - C (7 : Score) ∣ f a) : a = 0 := by
    have z : f a = 0 := eq_zero_of_dvd_of_degree_lt d (by
      rw [degree_X_pow_sub_C (by norm_num)]; exact degree_quadratic_le.trans_lt (by norm_num))
    funext j
    have c (n : ℕ) : (f a).coeff n = 0 := by rw [z, coeff_zero]
    fin_cases j
    · simpa [f] using c 0
    · simpa [f] using c 1
    · simpa [f, coeff_X] using c 2
  have h0 := congrArg C (congrFun h 0); have h1 := congrArg C (congrFun h 1); have h2 := congrArg C (congrFun h 2)
  simp only [Ext.mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, map_add, map_mul, map_zero] at h0 h1 h2
  refine (irr.dvd_or_dvd ⟨C (a 1) * C (b 2) + C (a 2) * C (b 1) + C (a 2) * C (b 2) * X, ?_⟩).imp (small a) (small b)
  simp only [f]
  linear_combination h0 + X * h1 + X ^ 2 * h2
theorem Ext.mul_bijective {a : Ext} (ha : a ≠ 0) : Function.Bijective a.mul :=
  Finite.injective_iff_bijective.1 fun b c e =>
    sub_eq_zero.1 ((Ext.mul_eq_zero (by rw [Ext.mul_sub, e, sub_self])).resolve_left ha)
theorem Ext.mul_right_bijective {a : Ext} (ha : a ≠ 0) : Function.Bijective fun b : Ext => b.mul a := by
  simpa only [Ext.mul_comm _ a] using Ext.mul_bijective ha

end Glaze.Game.Hybrid
