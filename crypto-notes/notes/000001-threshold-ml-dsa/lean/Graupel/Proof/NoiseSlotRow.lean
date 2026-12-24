import Graupel.Proof.NoiseSlotRing
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Graupel.Proof.Rows

theorem eps_odd : (∀ a : Fin 256, slotExponent a = 2 * (slotExponent a / 2 % 256) + 1) ∧
    Injective fun a : Fin 256 => Fin.ofNat 256 (slotExponent a / 2) := by decide +kernel
theorem point_zero : point 0 = 1 := pow_zero _
theorem point_eps (a : Fin 256) : point (slotExponent a) ^ 256 = -1 := by
  rw [point_pow, ← point_half]; exact point_mod (by have := eps_odd.1 a; omega)
theorem sum_points {d : ℕ} (h : d % 256 ≠ 0) : ∑ a : Fin 256, point (slotExponent a * d) = 0 := by
  have one : ∑ a : Fin 256, point (slotExponent a * d) = point d * ∑ m ∈ range 256, point (2 * d) ^ m := by
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range fun m => point d * point (2 * d) ^ m]
    refine Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 eps_odd.2) _ _ fun a => ?_
    rw [point_pow, ← point_add, Fin.val_ofNat]
    conv_lhs => rw [eps_odd.1 a]
    congr 1; ring
  have unit : IsUnit (point (2 * d) - 1) := unit_of_low fun z => by
    rw [← lowHom_apply, map_sub, map_one, low_point, sub_eq_zero] at z
    have := psi_prim.dvd_of_pow_eq_one _ z
    omega
  rw [one, unit.mul_left_eq_zero.1 ((geom_sum_mul ..).trans (by
    rw [point_pow, point_mod (b := 0) (by omega), point_zero, sub_self])), mul_zero]
theorem inverse_held : Inverse := fun c => funext fun i => by
  simp only [coef, spell, sum_mul, mul_assoc, ← point_add, ← mul_add]
  rw [sum_comm, sum_eq_single i (fun j _ ne => by
    rw [← mul_sum, sum_points (by have := Fin.val_ne_of_ne ne; omega), mul_zero]) (by simp)]
  simp only [show i.val + (512 - i.val) = 512 by omega, fun e => point_mod (a := e * 512) (b := 0) (by omega), point_zero]
  rw [sum_const, card_univ, Fintype.card_fin, mul_one, ← Nat.cast_smul_eq_nsmul (ZMod P4), ← mul_smul,
    show (256 : ZMod P4)⁻¹ * (256 : ℕ) = 1 by decide +kernel, one_smul]
theorem times_held : Times := fun f g => funext fun a => by
  simp only [Pi.mul_apply, spell, polyMul, ← point_pow, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  have := point_eps a
  generalize point (slotExponent a) = x at this
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun e _ => Fintype.sum_equiv (.addRight e) _ _ fun i => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have v := Fin.val_add i e
  split_ifs with h
  · rw [show (i + e).val = i + e by have := Fin.le_def.1 h; omega]; ring
  · have : x ^ i.val * x ^ e.val = -x ^ (i + e).val := by
      rw [← pow_add, show i.val + e.val = (i + e).val + 256 by have := Fin.le_def.not.1 h; omega, pow_add, this]; ring
    push_cast; linear_combination (f i * g e : PairRing) * this

def basisAt (a : Fin 4) (t : ℕ) (r : Fin 3 × Fin 20) : PairRing := pairRoot (77 * 2 ^ (1 + 2 * (r.2.val / 10)) * 2 ^ a.val) *
  (pairRoot (55 * 3 ^ (2 * r.1.val) * 3 ^ (t / 10)) * pairRoot (35 * 2 ^ (r.2.val % 10) * 2 ^ (t % 10)))
theorem exponents_row (a : Fin 4) (t : Fin 60) (r : Fin 3 × Fin 20) : rootExponents (60 * a + t) (row r) =
    [77 * 2 ^ (1 + 2 * (r.2.val / 10)) * 2 ^ a.val % 385, 55 * 3 ^ (2 * r.1.val) * 3 ^ (t.val / 10) % 385,
      35 * 2 ^ (r.2.val % 10) * 2 ^ (t.val % 10) % 385] := by
  have n : row r = 60 + 120 * (r.2 / 10) + r.2 % 10 + 20 * r.1 := rfl
  rw [rootExponents, show (60 * a.val + t) / 60 + row r / 60 = 1 + 2 * (r.2 / 10) + a by omega,
    show (60 * a.val + t) / 10 % 6 + row r / 10 % 6 = 2 * r.1 + t / 10 by omega,
    show (60 * a.val + t) % 10 + row r % 10 = r.2 % 10 + t % 10 by omega]
  simp only [pow_add, mul_assoc]
theorem basisAt_eq (a : Fin 4) (t : Fin 60) (r) : pairRoot ((rootExponents (60 * a + t) (row r)).sum % 385) = basisAt a t r := by
  rw [exponents_row, basisAt, ← zeta_add, ← zeta_add]
  exact zeta_mod (by simp only [List.sum_cons, List.sum_nil]; omega)
theorem slots_elt (m : Parts) (r : Fin 3 × Fin 20) (x : Fin 256) : slots (RingSk.element m) (r.1, r.2, x) =
    spell (fun i => ∑ a, ∑ t : Fin 60, m a ⟨256 * t + i, by omega⟩ • basisAt a t r) x := by
  simp only [slots, leftInverse_invFun elt_bijective.1 m, valueAt, partsValue, spell, sum_mul, zeta_pow, point_pow]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (finProdFinEquiv (m := 60) (n := 256)) _ _ fun ⟨t, i⟩ => ?_).symm
  have e : finProdFinEquiv (t, i) = (⟨256 * t + i, by omega⟩ : Fin 15360) := Fin.ext (add_comm ..)
  simp only [e, basisAt, show (256 * t.val + i.val) % 256 = i by omega, show (256 * t.val + i.val) / 2560 = t / 10 by omega,
    show (256 * t.val + i.val) / 256 = t by omega, zsmul_eq_mul]
  ring
theorem onRow_elt (m : Parts) (r i) : onRow (RingSk.element m) r i = ∑ a, ∑ t : Fin 60, m a ⟨256 * t + i, by omega⟩ • basisAt a t r := by
  rw [onRow, funext (slots_elt m r), inverse_held]
end Graupel.Proof.Noise.Slots
