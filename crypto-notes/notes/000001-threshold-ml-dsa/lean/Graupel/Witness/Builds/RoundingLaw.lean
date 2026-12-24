import Graupel.Proof.TwoRowsSwitch
import Graupel.Witness.Builds.RoundingSpec
/-! # Graupel: the error of the product with digits from 0 upward and a division that rounds down -/
noncomputable section
namespace Graupel.Proof.Two.Rows
open Classical Finset Real Graupel.Proof.Rows Graupel.Builds
open Common (Vec)
open Graupel (RQ)
open Graupel.Proof.Bind (mkQ)

def floored (y : LockRing) : Coefficients := fun i => LockRing.centred y i / lockSpecial
def rest (y : LockRing) : Coefficients := fun i => LockRing.centred y i % lockSpecial
theorem floored_eq (y : LockRing) : LockRing.centred y = (lockSpecial : ℤ) • floored y + rest y :=
  funext fun _ => (Int.mul_ediv_add_emod ..).symm
theorem ring_floor (y : LockRing) : ring (floorSpecial y) = ringElement (floored y) := ring_cast _
theorem rest_le (y : LockRing) (i) : 2 * |rest y i| ≤ (2 * lockSpecial : ℕ) := by
  have pos : (0 : ℤ) < lockSpecial := by decide +kernel
  rw [rest, abs_of_nonneg (Int.emod_nonneg _ pos.ne')]
  push_cast
  linarith [Int.emod_lt_of_pos (LockRing.centred y i) pos]
theorem digit_le (c : Vec 60 (ZMod Q)) (g : ℕ) [NeZero (digitPrimes g).prod] (i) :
    2 * |plainDigit c g i| ≤ (2 * (digitPrimes g).prod : ℕ) := by
  rw [plainDigit, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mod_lt _ (NeZero.pos _)).le
theorem plain_join (c : Vec 60 (ZMod Q)) : share 0 * ringElement (plainDigit c 0) + share 1 * ringElement (plainDigit c 1) = ring c := by
  obtain ⟨-, split, one, -⟩ := facts
  have d (g : ℕ) (i) : ((digitPrimes g).prod : ℤ) ∣ plainDigit c g i - (c i).val :=
    (Nat.modEq_iff_dvd.1 (Nat.mod_modEq _ _).symm)
  rw [← Int.cast_natCast (R := RQ) (share 0), ← Int.cast_natCast (R := RQ) (share 1), ← Bind.red_smul, ← Bind.red_smul, ← Bind.red_add, ring, ringElement_eq_iff]
  intro i
  obtain ⟨a, ha⟩ := d 0 i; obtain ⟨b, hb⟩ := d 1 i
  have e : (share 0 + share 1 : ℤ) = Q * ((share 0 + share 1) / Q : ℕ) + 1 := by
    exact_mod_cast (Nat.div_add_mod (share 0 + share 1) Q).symm.trans (by rw [one])
  have q : (Q : ℤ) = (digitPrimes 0).prod * (digitPrimes 1).prod := by exact_mod_cast split
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 ⟨-(inverseMod (digitPrimes 1).prod (digitPrimes 0).prod * a +
    inverseMod (digitPrimes 0).prod (digitPrimes 1).prod * b + ((share 0 + share 1) / Q : ℕ) * (c i).val), ?_⟩
  have s0 : (share 0 : ℤ) = (digitPrimes 1).prod * inverseMod (digitPrimes 1).prod (digitPrimes 0).prod := Nat.cast_mul ..
  have s1 : (share 1 : ℤ) = (digitPrimes 0).prod * inverseMod (digitPrimes 0).prod (digitPrimes 1).prod := Nat.cast_mul ..
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize (inverseMod (digitPrimes 1).prod (digitPrimes 0).prod : ℤ) = u at *
  generalize (inverseMod (digitPrimes 0).prod (digitPrimes 1).prod : ℤ) = u' at *
  linear_combination -(share 0 : ℤ) * ha - (share 1 : ℤ) * hb - ((c i).val : ℤ) * e - (digitPrimes 0).prod * a * s0 -
    (digitPrimes 1).prod * b * s1 + (u * a + u' * b) * q

theorem rough_law {y : Coefficients} {D : ℕ → Coefficients} {c0 c1 k} {e : Fin 4 → Coefficients} (hy : ∀ i, |y i| ≤ 1)
    (he : ∀ j, Bind.norm (e j) ≤ 42200) (H : Holds y D c0 c1 k e) (ct : CiphertextCoefficients) :
    ∃ u, Bind.norm u ≤ 2 ^ (-109 : ℝ) * Q ∧
      ring (floorSpecial (plainGather c0.2.2.2 k ct)) + ring (floorSpecial (plainGather c1.2.2.2 k ct)) * ringElement y =
      ringElement (D 0) * ring ct.1 + ringElement (D 1) * (ring ct.2 * ringElement y) + ringElement u := by
  obtain ⟨eight, split, -, gad, -, -, sp, q0, q1⟩ := facts
  let C (j : Fin 4) : RingOk := RingOk.element (plainDigit (if j.val / 2 = 0 then ct.1 else ct.2) (j % 2))
  let mk : RingOk →+* LockRing := Ideal.Quotient.mk _
  let s := RingOk.element y
  let P (j : Fin 4) : RingOk := share (j % 2) * RingOk.element (D (j / 2)) * s ^ (j.val / 2)
  set y0 := plainGather c0.2.2.2 k ct
  set y1 := plainGather c1.2.2.2 k ct
  have g (j : Fin 4) : (lockGadget (j % 2) : LockRing) = lockSpecial * share (j % 2) := by
    rw [← Nat.cast_mul, ← map_natCast mk, ← map_natCast mk]
    refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)).symm
    simpa using map_dvd (Int.castRingHom RingOk) (Nat.modEq_iff_dvd.1 (gad _ (Nat.mod_lt _ two_pos)))
  have sum : mk (RingOk.element (LockRing.centred y0) + RingOk.element (LockRing.centred y1) * s) = mk (∑ j, C j * (lockSpecial * P j + RingOk.element (e j))) := by
    rw [map_add, map_mul, map_sum]
    refine (congrArg₂ (fun a b => a + b * LockRing.element y) (cut8_centred y0) (cut8_centred y1)).trans ?_
    simp only [y0, y1, plainGather, sum_mul, ← sum_add_distrib, mul_assoc, ← mul_add, H _, g, P, map_mul, map_add, map_pow,
      map_natCast]
    rfl
  obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 sum)
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element (floored y0) + RingOk.element (floored y1) * s - ∑ j, C j * P j - Q * W)
  have key : RingOk.element ((lockSpecial : ℤ) • u) = ∑ j, C j * RingOk.element (e j) - RingOk.element (rest y0) - RingOk.element (rest y1) * s := by
    rw [floored_eq y0, floored_eq y1, Bind.elt_add, Bind.elt_add, RingOk.element_smul, RingOk.element_smul, eight] at hW
    simp only [mul_add, sum_add_distrib, mul_left_comm (C _), ← mul_sum] at hW
    rw [RingOk.element_smul, hu]; push_cast at hW ⊢; linear_combination hW
  refine ⟨u, ?_, ?_⟩
  · have : NeZero lockSpecial := ⟨by decide +kernel⟩
    have dig (j : Fin 4) : ‖wide (C j * RingOk.element (e j))‖ ≤ 8700.3 * (2 * (digitPrimes (j % 2)).prod : ℕ) * (87.64 * 42200) := by
      have : NeZero (digitPrimes (j % 2)).prod := ⟨by revert j; decide +kernel⟩
      exact (wide_mul _ (by norm_num) fun σ => (hom_norm σ _).trans (mul_le_mul_of_nonneg_left (he j) (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (wide_le fun i => digit_le _ _ i) (by norm_num))
    have l0 := wide_le (v := rest y0) (rest_le y0)
    have l1 := (wide_mul (RingOk.element (rest y1)) (by norm_num) fun σ => hom_ternary σ hy).trans
      (mul_le_mul_of_nonneg_right (wide_le (v := rest y1) (rest_le y1)) (by norm_num))
    have all := (le_wide ((lockSpecial : ℤ) • u)).trans ((congrArg (‖wide ·‖) key).trans_le ((wide_three _ _ _).trans
      (add_le_add (add_le_add (sum_le_sum fun j _ => dig j) l0) l1)))
    have scale : Bind.norm ((lockSpecial : ℤ) • u) = lockSpecial * Bind.norm u := by
      simp only [Bind.norm, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_pow, ← mul_sum]
      rw [sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]
    rw [scale, Fin.sum_univ_four] at all
    rw [rpow_neg zero_le_two, show (109 : ℝ) = (109 : ℕ) by norm_num, rpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity), split]
    norm_num [sp, q0, q1] at all ⊢
    linarith
  · have z : mkQ (Q : RingOk) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [ring_floor, ring_floor, ← plain_join ct.1, ← plain_join ct.2, show ringElement u = mkQ (RingOk.element u) from rfl, hu]
    simp only [map_sub, map_add, map_mul, map_pow, Fin.sum_univ_four, C, P, z]
    show ringElement _ + ringElement _ * ringElement y = _ + (ringElement _ + ringElement _ * ringElement y - (ringElement (plainDigit ct.1 0) * (share 0 * ringElement (D 0) * ringElement y ^ 0) +
      ringElement (plainDigit ct.1 1) * (share 1 * ringElement (D 0) * ringElement y ^ 0) + ringElement (plainDigit ct.2 0) * (share 0 * ringElement (D 1) * ringElement y ^ 1) +
      ringElement (plainDigit ct.2 1) * (share 1 * ringElement (D 1) * ringElement y ^ 1)) - _)
    ring
end Graupel.Proof.Two.Rows
