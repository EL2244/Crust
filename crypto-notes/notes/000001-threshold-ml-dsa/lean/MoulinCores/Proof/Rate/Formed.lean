import MoulinCores.Proof.Rate.Plan
import MoulinCores.Proof.Honest.Format
import MoulinCores.Proof.Fit

/-! # When a response on its coset passes the format -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Function Classical
open Finset hiding image

theorem arc_centre : ∀ w : ZMod 16, useHint false (523776 * (w.val : Fq)) = w ∧ (decompose (523776 * (w.val : Fq))).2 = 0 := by
  decide +kernel
/-- A point less than `γ₂` from the centre of an arc has the high part of this arc. -/
theorem high_of_near (w : ZMod 16) {η : ℤ} (h : η.natAbs < 261888) : useHint false (523776 * (w.val : Fq) + η) = w := by
  rw [high_stable _ η (by rw [(arc_centre w).2]; simpa using h), (arc_centre w).1]

/-- A sixteenth of the low part less its dither, as a point of the arc. -/
theorem sixteenth (w : ZMod 16) (ψ : Fq) : ∃ t : ℤ, (ψ.val : ℤ) - 15 ≤ 16 * t ∧ 16 * t ≤ ψ.val + 15 ∧ 0 ≤ t ∧ t ≤ 523776 ∧
    (ψ - ((w - 0 + ψ.val : ZMod 16).val : Fq)) * 16⁻¹ = 523776 * (w.val : Fq) + t := by
  set U : ZMod 16 := w - 0 + ψ.val with hU
  have d : (16 : ℤ) ∣ (w.val : ℤ) + ψ.val - U.val := by
    have : (((w.val : ℤ) + ψ.val - U.val : ℤ) : ZMod 16) = 0 := by
      push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id]; rw [hU]; simp
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 this
  obtain ⟨t, ht⟩ := d
  have h1 := w.val_lt; have h2 := U.val_lt; have h3 : ψ.val < 8380417 := ψ.val_lt
  refine ⟨t, by omega, by omega, by omega, by omega, ?_⟩
  have h4 : ((w.val : Fq) + ψ - U.val) = 16 * t := by
    have := congrArg (Int.cast : ℤ → Fq) ht
    push_cast at this; rwa [ZMod.natCast_zmod_val ψ] at this
  have h5 : ψ - U.val = 16 * (523776 * (w.val : Fq) + t) := by linear_combination h4 - (w.val : Fq) * q_zero
  have inv : (16 : Fq) * 16⁻¹ = 1 := ZMod.mul_inv_of_unit _ (IsUnit.of_mul_eq_one (7856641 : Fq) (by decide))
  rw [h5]
  linear_combination (523776 * (w.val : Fq) + t) * inv

/-- The noise `y` may carry the point over an edge of its arc. -/
def Upper (δ y : ℤ) (ψ : Fq) : Prop := 16 * δ + ψ.val - 15 ≤ 16 * y
def Lower (δ y : ℤ) (ψ : Fq) : Prop := q - 16 - ψ.val - 16 * δ ≤ -16 * y

/-- The error that stands before the noise `y'`. -/
def before (t : Vec 6 Fq) (c : Chal) (e : Vec 6 Fq) : Vec 6 ℤ := centred (e + 261888) + scale c (low t)

theorem point_eq {A : Mat} {t e m : Vec 6 Fq} {c : Chal} {Z : Pair} (h : image A Z = e + m + scale c t) :
    A.app (modq Z.1) - scale c (scaleUp (high t)) = m + modq (before t c e - Z.2) - 261888 := by
  rw [before, verifier_point, modq_sub, modq_add, modq_centred, modq_scale, eq_sub_of_add_eq h]
  generalize scale c (modq (low t)) = u, scale c t = v, modq Z.2 = y, (261888 : Vec 6 Fq) = g
  abel

theorem formed {k : Public} {c : Chal} {w : High} {e ψ : Vec 6 Fq} {Z : Pair}
    (h : image k.1.2 Z = e + (fun i => (ψ i - (ditherOf w 0 ψ).modq i) * 16⁻¹) + scale c k.2) (short : ∀ i, |Z.1 i| < 524092)
    (near : ∀ i, |before k.2 c e i - Z.2 i| < 261888)
    (few : #{i | Upper (before k.2 c e i) (Z.2 i) (ψ i) ∨
      Lower (before k.2 c e i) (Z.2 i) (ψ i)} ≤ 55) : Formed k c w (modq Z.1) := by
  set δ := before k.2 c e with hδ
  have point (i : Place) : ∃ t : ℤ, ((ψ i).val : ℤ) - 15 ≤ 16 * t ∧ 16 * t ≤ (ψ i).val + 15 ∧ 0 ≤ t ∧ t ≤ 523776 ∧
      (k.1.2.app (modq Z.1) - scale c (scaleUp (high k.2))) i = 523776 * ((w i).val : Fq) + (t - 261888 + (δ i - Z.2 i) : ℤ) := by
    obtain ⟨t, a, b, a', b', ht⟩ := sixteenth (w i) (ψ i)
    refine ⟨t, a, b, a', b', ?_⟩
    rw [point_eq h, Pi.sub_apply, Pi.add_apply]
    simp only [ditherOf, Dither.modq, Pi.zero_apply, ht, modq, ← hδ, Pi.ofNat_apply, Pi.sub_apply]
    push_cast; ring
  refine ⟨(size_centred_modq _).trans_lt ((size_lt_iff (by norm_num)).2 fun i => by have := abs_lt.1 (short i); omega), ?_, ?_⟩
  · simp only [signature]
    refine useHint_of_near ((size_lt_iff (by norm_num)).2 fun i => ?_)
    obtain ⟨t, -, -, a, b, ht⟩ := point i
    have := abs_lt.1 (near i)
    refine lt_of_le_of_lt (size_le_of_int (e := t - 261888 + (δ i - Z.2 i)) (B := 523775) ?_ (by omega)) (by norm_num)
    rw [Pi.sub_apply, ht]; ring
  · refine le_trans (card_le_card fun i hi => ?_) few
    simp only [signature, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi ⊢
    by_contra n
    obtain ⟨t, a, b, -, -, ht⟩ := point i
    simp only [Upper, Lower, not_or, not_le, q, Nat.cast_ofNat] at n
    exact hi ((congrArg (useHint false) ht).trans (high_of_near _ (by omega)))

theorem error_le {c : Chal} (hc : Fit c) (t e : Vec 6 Fq) {B : ℕ} (he : 2 * size (centred (e + 261888)) ≤ B) (i : Place) :
    2 * |before t c e i| ≤ B + 2 * 200704 := by
  have a := abs_le_size (centred (e + 261888)) i
  have b := abs_scale_le c (low t) 4096 (fun j => (abs_le_size _ j).trans (by exact_mod_cast size_low_le t)) i
  have := hc.2.2
  have := abs_add_le (centred (e + 261888) i) (scale c (low t) i)
  rw [before, Pi.add_apply]
  omega

end MoulinCores.Rate
