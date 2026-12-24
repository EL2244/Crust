import Graupel.Proof.BindWitSlots
import Graupel.Proof.TwoRowsLock
import Graupel.Proof.TwoRowsWide
noncomputable section
namespace Graupel.Proof.Two.Rows
open Classical Finset Real Graupel.Proof.Rows
open Common (Vec)
open Graupel (RQ)
open Graupel.Proof.Bind (mkQ)

def share (g : ℕ) : ℕ := (digitPrimes (1 - g)).prod * inverseMod (digitPrimes (1 - g)).prod (digitPrimes g).prod
theorem facts : lockModulus = Q * lockSpecial ∧ Q = (digitPrimes 0).prod * (digitPrimes 1).prod ∧ (share 0 + share 1) % Q = 1 ∧
    (∀ g < 2, lockGadget g % lockModulus = lockSpecial * share g % lockModulus) ∧ lockSpecial.gcd Q = 1 ∧ Q = Q ∧
    lockSpecial = 871713767325237761 ∧ (digitPrimes 0).prod = 12680437169496269250542081 ∧
    (digitPrimes 1).prod = 12937290778239263817525761 := by decide +kernel
theorem half_le (n : ℕ) [NeZero n] (x : ZMod n) : 2 * |x.valMinAbs| ≤ n := by
  have := x.valMinAbs_mem_Ioc
  rw [← abs_two, ← abs_mul, abs_le]; constructor <;> linarith [this.1, this.2]
theorem ring_cast (v : Coefficients) : ring (fun i => (v i : ZMod Q)) = ringElement v := (ringElement_eq_iff ..).2 fun i => by
  rw [← facts.2.2.2.2.2.1, Int.cast_natCast, ZMod.natCast_zmod_val]
def quot (y : LockRing) : Coefficients := fun i => (LockRing.centred y i - lowSpecial y i) / lockSpecial
theorem centred_eq (y : LockRing) : LockRing.centred y = (lockSpecial : ℤ) • quot y + lowSpecial y := funext fun i => by
  have : NeZero lockSpecial := ⟨by decide +kernel⟩
  have : (lockSpecial : ℤ) ∣ LockRing.centred y i - lowSpecial y i := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (ZMod.coe_valMinAbs _)
  simp only [quot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel' this, sub_add_cancel]
theorem ring_down (y : LockRing) : ring (divideSpecial y) = ringElement (quot y) := by
  rw [← ring_cast]
  refine congrArg ring (funext fun i => ?_)
  rw [divideSpecial, congrFun (centred_eq y) i, Pi.add_apply, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, mul_right_comm, ZMod.coe_mul_inv_eq_one _ facts.2.2.2.2.1, one_mul]
theorem digits_join (c : Vec 60 (ZMod Q)) : share 0 * ringElement (gswDigit c 0) + share 1 * ringElement (gswDigit c 1) = ring c := by
  obtain ⟨-, split, one, -⟩ := facts
  have d (g : ℕ) [NeZero (digitPrimes g).prod] (i) : ((digitPrimes g).prod : ℤ) ∣ gswDigit c g i - (c i).val :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 ((Int.cast_natCast _).trans (ZMod.coe_valMinAbs _).symm)
  have : NeZero (digitPrimes 0).prod := ⟨by decide +kernel⟩
  have : NeZero (digitPrimes 1).prod := ⟨by decide +kernel⟩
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

theorem wide_three (f : Fin 4 → RingOk) (a b : RingOk) : ‖wide (∑ j, f j - a - b)‖ ≤ ∑ j, ‖wide (f j)‖ + ‖wide a‖ + ‖wide b‖ := by
  rw [map_sub, map_sub, map_sum]
  exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add (norm_sum_le ..) le_rfl)) le_rfl)
theorem switch_law {y : Coefficients} {D : ℕ → Coefficients} {c0 c1 k} {e : Fin 4 → Coefficients} (hy : ∀ i, |y i| ≤ 1)
    (he : ∀ j, Bind.norm (e j) ≤ 42200) (H : Holds y D c0 c1 k e) (ct : CiphertextCoefficients) :
    ∃ u, Bind.norm u ≤ 2 ^ (-110.09 : ℝ) * Q ∧ ring (gswProduct c0 c1 k ct).1 + ring (gswProduct c0 c1 k ct).2 * ringElement y =
      ringElement (D 0) * ring ct.1 + ringElement (D 1) * (ring ct.2 * ringElement y) + ringElement u := by
  obtain ⟨eight, split, -, gad, -, -, sp, q0, q1⟩ := facts
  let C (j : Fin 4) : RingOk := RingOk.element (gswDigit (if j.val / 2 = 0 then ct.1 else ct.2) (j % 2))
  let mk : RingOk →+* LockRing := Ideal.Quotient.mk _
  let s := RingOk.element y
  let P (j : Fin 4) : RingOk := share (j % 2) * RingOk.element (D (j / 2)) * s ^ (j.val / 2)
  set y0 := gswGather c0.2.2.2 k ct
  set y1 := gswGather c1.2.2.2 k ct
  have g (j : Fin 4) : (lockGadget (j % 2) : LockRing) = lockSpecial * share (j % 2) := by
    rw [← Nat.cast_mul, ← map_natCast mk, ← map_natCast mk]
    refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)).symm
    simpa using map_dvd (Int.castRingHom RingOk) (Nat.modEq_iff_dvd.1 (gad _ (Nat.mod_lt _ two_pos)))
  have sum : mk (RingOk.element (LockRing.centred y0) + RingOk.element (LockRing.centred y1) * s) = mk (∑ j, C j * (lockSpecial * P j + RingOk.element (e j))) := by
    rw [map_add, map_mul, map_sum]
    refine (congrArg₂ (fun a b => a + b * LockRing.element y) (cut8_centred y0) (cut8_centred y1)).trans ?_
    simp only [y0, y1, gswGather, sum_mul, ← sum_add_distrib, mul_assoc, ← mul_add, H _, g, P, map_mul, map_add, map_pow,
      map_natCast]
    rfl
  obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 sum)
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element (quot y0) + RingOk.element (quot y1) * s - ∑ j, C j * P j - Q * W)
  have key : RingOk.element ((lockSpecial : ℤ) • u) = ∑ j, C j * RingOk.element (e j) - RingOk.element (lowSpecial y0) - RingOk.element (lowSpecial y1) * s := by
    rw [centred_eq y0, centred_eq y1, Bind.elt_add, Bind.elt_add, RingOk.element_smul, RingOk.element_smul, eight] at hW
    simp only [mul_add, sum_add_distrib, mul_left_comm (C _), ← mul_sum] at hW
    rw [RingOk.element_smul, hu]; push_cast at hW ⊢; linear_combination hW
  refine ⟨u, ?_, ?_⟩
  · have : NeZero lockSpecial := ⟨by decide +kernel⟩
    have dig (j : Fin 4) : ‖wide (C j * RingOk.element (e j))‖ ≤ 8700.3 * ((digitPrimes (j % 2)).prod : ℕ) * (87.64 * 42200) := by
      have : NeZero (digitPrimes (j % 2)).prod := ⟨by revert j; decide +kernel⟩
      exact (wide_mul _ (by norm_num) fun σ => (hom_norm σ _).trans (mul_le_mul_of_nonneg_left (he j) (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (wide_le fun i => half_le _ _) (by norm_num))
    have l0 := wide_le (v := lowSpecial y0) fun i => half_le lockSpecial _
    have l1 := (wide_mul (RingOk.element (lowSpecial y1)) (by norm_num) fun σ => hom_ternary σ hy).trans
      (mul_le_mul_of_nonneg_right (wide_le (v := lowSpecial y1) fun i => half_le lockSpecial _) (by norm_num))
    have all := (le_wide ((lockSpecial : ℤ) • u)).trans ((congrArg (‖wide ·‖) key).trans_le ((wide_three _ _ _).trans
      (add_le_add (add_le_add (sum_le_sum fun j _ => dig j) l0) l1)))
    have scale : Bind.norm ((lockSpecial : ℤ) • u) = lockSpecial * Bind.norm u := by
      simp only [Bind.norm, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_pow, ← mul_sum]
      rw [sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]
    have pow := (Reshare.Range.rpow_lt_nat (1090 * 2 ^ 100) 11009 100 (e := 110.09) (by norm_num) (by norm_num) (by decide +kernel)).le
    rw [scale, Fin.sum_univ_four] at all
    rw [rpow_neg zero_le_two, inv_mul_eq_div, le_div_iff₀ (by positivity), split]
    refine (mul_le_mul_of_nonneg_left pow (Bind.norm_nonneg' u)).trans ?_
    norm_num [sp, q0, q1] at all ⊢
    linarith
  · have z : mkQ (Q : RingOk) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [gswProduct, ring_down, ring_down, ← digits_join ct.1, ← digits_join ct.2, show ringElement u = mkQ (RingOk.element u) from rfl, hu]
    simp only [map_sub, map_add, map_mul, map_pow, Fin.sum_univ_four, C, P, z]
    show ringElement _ + ringElement _ * ringElement y = _ + (ringElement _ + ringElement _ * ringElement y - (ringElement (gswDigit ct.1 0) * (share 0 * ringElement (D 0) * ringElement y ^ 0) +
      ringElement (gswDigit ct.1 1) * (share 1 * ringElement (D 0) * ringElement y ^ 0) + ringElement (gswDigit ct.2 0) * (share 0 * ringElement (D 1) * ringElement y ^ 1) +
      ringElement (gswDigit ct.2 1) * (share 1 * ringElement (D 1) * ringElement y ^ 1)) - _)
    ring
theorem switched_held : Switched := fun y D c0 c1 k e hy he H ct => by
  obtain ⟨u, small, law⟩ := switch_law hy he H ct
  exact ⟨u, small, by rw [law, mul_add]⟩
end Graupel.Proof.Two.Rows
