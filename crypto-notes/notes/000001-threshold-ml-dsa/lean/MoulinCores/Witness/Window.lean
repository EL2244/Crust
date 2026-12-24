import MoulinCores.Witness.Dither
import MoulinCores.Proof.Honest.Format

/-! # Control: a response beside a low part outside the window -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function

/-- What anyone computes from the public key, the error `e`, the challenge, `w₁`, `υ`, the low part and the response. -/
def residual (k : Public) (e : Vec 6 Fq) (c : Chal) (w υ : High) (ψ : Vec 6 Fq) (z : Vec 5 Fq) : Vec 6 ℤ :=
  centred (k.1.2.app z - scale c k.2 - e - fun i => (ψ i - (ditherOf w υ ψ).modq i) * 16⁻¹)

theorem far_off {y : ℤ} (hy : |y| < 261888) {U V m : ZMod 16} (hV : V = U - m) (hm : m = 1 ∨ m = -1) :
    261888 < |((-(y : Fq) + ((V.val : Fq) - U.val) * 16⁻¹ : Fq)).valMinAbs| := by
  have h : ∃ t : ℤ, (523776 ≤ |t| ∧ |t| ≤ 523777) ∧ ((V.val : Fq) - U.val) = 16 * t := by
    have key : ∀ U m : ZMod 16, m = 1 ∨ m = -1 → ((U - m).val : ℤ) - U.val ∈ [1, -1, 15, -15] := by decide
    have e : ((V.val : Fq) - U.val) = (((V.val : ℤ) - U.val : ℤ) : Fq) := by push_cast; rfl
    have := key U m hm
    rw [← hV] at this
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h <;> rw [h]
    exacts [⟨-523776, by norm_num, by decide⟩, ⟨523776, by norm_num, by decide⟩, ⟨523777, by norm_num, by decide⟩, ⟨-523777, by norm_num, by decide⟩]
  obtain ⟨t, ht, e⟩ := h
  have : (-(y : Fq) + ((V.val : Fq) - U.val) * 16⁻¹ : Fq) = ((t - y : ℤ) : Fq) := by
    rw [e]; push_cast; linear_combination (t : Fq) * Honest.sixteen_inv
  rw [this, (ZMod.valMinAbs_spec _ (t - y)).2 ⟨rfl, by constructor <;> (simp only [abs_lt, abs_le, le_abs] at *; push_cast; omega)⟩]
  simp only [abs_lt, abs_le, le_abs, lt_abs] at *
  omega

/-- Control: let a response leave on true values whose low part may lie outside the window. Let `m` in `{-1, 0, 1}` count how often the lift wraps at
each place, and let the second part of the noise be under `γ₂` in size. Then the residual, which reads public values alone, is under `γ₂` in size
exactly at the places with no wrap. -/
theorem response_shows_wrap (key : Key) (y : Pair) (U : Dither) (υ w : High) (e ψ : Vec 6 Fq) (c : Chal) (m : Place → ℤ)
    (hy : size y.2 < 261888) (hψ : ψ = 16 * (image key.1.2 y - scale c (modq key.2.2) - e) + U.modq) (hm : ∀ i, |m i| ≤ 1)
    (hw : ∀ i, w i = U i + υ i - (((ψ i).val + 16 * scale c key.2.2 i + q * m i : ℤ) : ZMod 16)) (i : Place) :
    |residual key.pub e c w υ ψ (modq (y.1 + scale c key.2.1)) i| < 261888 ↔ m i = 0 := by
  have h16 : (16 : ZMod 16) = 0 := by decide
  have hq : (8380417 : ZMod 16) = 1 := by decide
  have d : ditherOf w υ ψ i = U i - m i := by
    simp only [ditherOf, hw]; push_cast; rw [h16, hq]; ring
  have a : key.pub.1.2.app (modq (y.1 + scale c key.2.1)) - scale c key.pub.2 = image key.1.2 y - scale c (modq key.2.2) - modq y.2 := by
    show key.1.2.app _ - scale c (image key.1.2 key.2) = _
    rw [modq_add, modq_scale, app_add, app_scale]
    simp only [Common.image, scale_add]
    abel
  have r : residual key.pub e c w υ ψ (modq (y.1 + scale c key.2.1)) i =
      (-(y.2 i : Fq) + (((ditherOf w υ ψ i).val : Fq) - (U i).val) * 16⁻¹).valMinAbs := by
    rw [residual, a]
    show ZMod.valMinAbs _ = _
    congr 1
    have := congrFun hψ i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, Dither.modq, modq] at this ⊢
    linear_combination (-(16 : Fq)⁻¹) * this - (image key.1.2 y i - scale c (modq key.2.2) i - e i) * Honest.sixteen_inv
  have hy' : |y.2 i| < 261888 := by have := (size_lt_iff (by norm_num)).1 hy i; rw [Int.abs_eq_natAbs]; exact_mod_cast this
  rw [r]
  refine ⟨fun h => by_contra fun n => ?_, fun h => ?_⟩
  · have : m i = 1 ∨ m i = -1 := by have := abs_le.1 (hm i); omega
    exact absurd h (not_lt.2 (far_off hy' d (this.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl)).le)
  · rw [d, h, Int.cast_zero, sub_zero, sub_self, zero_mul, add_zero, ← Int.cast_neg,
      (ZMod.valMinAbs_spec _ (-y.2 i)).2 ⟨rfl, by constructor <;> (simp only [abs_lt] at hy'; push_cast; omega)⟩, abs_neg]
    exact hy'

end MoulinCores.Witness
