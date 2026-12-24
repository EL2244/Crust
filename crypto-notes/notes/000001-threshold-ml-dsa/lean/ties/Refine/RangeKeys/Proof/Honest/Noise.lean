import Refine.RangeKeys.Proof.Honest.Plan
import Refine.RangeKeys.Proof.Honest.Published
import Refine.Nilas.Witness.SignsParts
/-! # A nonce that cancels the shift of the steering, under a short key -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec ShortLived
open Refine.Nilas.Signs (pick_small highBits_small take_real bitPack_zero)

/-- The nonce -X^0 in the first element. -/
def back : Pair := (-Nilas.unit 0, 0)
theorem back_short : size back.1 ≤ 4 ∧ size back.2 ≤ 4 :=
  ⟨size_le_iff.2 fun i => by simp only [back, Pi.neg_apply, Nilas.unit]; split <;> simp, size_zero.le.trans (Nat.zero_le _)⟩
theorem image_back (A : Mat) : image A back = -column A := by
  rw [back, image, modq_neg, app_neg, Nilas.app_unit, modq_zero, add_zero, Fin.val_zero, Nat.cast_zero, rot_zero]
variable {R : Run} (P : Published)
/-- The run has the published key, the nonce back, and the empty context and message. -/
structure Plain (R : Run) : Prop where
  (h : Refine.Nilas.RealH R.O.toOracles) (a : R.g.a = P.a) (s : R.s = P.s) (y : R.y = back) (ctx : R.ctx = []) (M : R.M = [])
  (b : R.g.b = 9) (radius : (R.g.row.radius.val : ℤ) = 46818)
  w : R.w = ([image R.g.a.2 back, image R.g.a.2 0].map (enc R.g.b)).sum
variable {P}
theorem Plain.steers (h : Plain P R) : size (centred (dec R.w + column P.a.2)) ≤ 20000 ∧ ShortLived.pick 46818 P.a.2 (dec R.w) = 0 ∧
    steered 46818 P.a.2 (dec R.w) = 0 := by
  have r := dec_sum_enc R.g.b [image R.g.a.2 back, image R.g.a.2 0]
  rw [← h.w] at r
  generalize dec R.w = W at r ⊢
  rw [h.b, h.a, image_back, image_zero, List.sum_cons, List.sum_singleton, add_zero, sub_neg_eq_add] at r
  have small : size (centred (W + column P.a.2)) ≤ 20000 := by
    have : (Common.q : ℕ) = 8380417 := rfl
    simp only [List.length_cons, List.length_nil, this] at r; omega
  exact ⟨small, pick_small small, by rw [steered, pick_small small, Fin.val_zero, Nat.cast_zero, rot_zero, highBits_small small]⟩
theorem Plain.pk (h : Plain P R) : R.pk = (PK.of P.a (image P.a.2 P.s)).encode := by rw [Run.pk, h.a, h.s]
theorem Plain.challenge (h : Plain P R) : R.c.1 = plainHash R.pk ∧ R.c.2 = sampleInBall (Fips204.real.out (plainHash R.pk)) := by
  have hi : w1Encode 0 = .replicate 768 0 := by
    rw [w1Encode_form, show (fun i => ((0 : Vec 6 (ZMod 16)) i).val) = fun _ => 0 from funext fun _ => ZMod.val_zero, bitPack_zero]
  have e : R.c.1 = plainHash R.pk := by
    simp only [Run.c, Spec.challenge, h.radius, h.a, h.steers.2.2, hi, Run.mu, h.ctx, h.M]
    rw [take_real h.h _ (by norm_num), take_real h.h _ (by norm_num), take_real h.h _ (by norm_num)]; rfl
  have hh : R.O.h = Fips204.real.out := funext fun x => funext (h.h x)
  exact ⟨e, by rw [← e, ← hh]; simp only [Run.c, Spec.challenge]⟩
theorem Plain.quiet (h : Plain P R) : R.Quiet := by
  obtain ⟨small, κ, w1⟩ := h.steers
  obtain ⟨c1, c2⟩ := h.challenge
  simp only [Run.Quiet, h.radius, h.a, h.s, h.y, κ, w1, c1, c2]
  generalize Fips204.real.out _ = o
  have s1 := (size_centred_modq _).trans (size_scale_challenge_int o P.short.1)
  have s2 := (size_centred_modq _).trans (size_scale_challenge_int o P.short.2)
  have t0 := size_challenge_low o (image P.a.2 P.s)
  have z : modq (back.1 + scale (sampleInBall o) P.s.1) + modq (Nilas.unit 0) = modq (scale (sampleInBall o) P.s.1) := by
    rw [back, modq_add, modq_neg]; abel
  rw [z]
  refine ⟨?_, by omega, ?_, h.pk ▸ P.ball⟩
  · rw [_root_.RangeKeys.Progress.noise, image_back, sub_neg_eq_add, back, zero_add]
    have := size_add (dec R.w + column P.a.2) (modq (scale (sampleInBall o) P.s.2))
    exact (size_sub ..).trans_lt (by omega)
  · have gap := gap_of_response P.a.2 (sampleInBall o) 0 P.s
    rw [image_zero, Prod.fst_zero, Prod.snd_zero, zero_add, zero_add, zero_sub] at gap
    have u := (size_neg _).symm.trans_le (gap ▸ size_sub (modq (scale (sampleInBall o) P.s.2)) _)
    generalize P.a.2.app _ - _ = r at u ⊢
    have lo : lowBits 0 = 0 := funext fun i => by simp [lowBits_form, decompose_form, modpm]
    have := highBits_stable (w := 0) (s := r) (by rw [lo, size_zero]; omega)
    rw [zero_add, highBits_small (v := 0) (by simp [centred_zero, size])] at this
    simp [weight, Nilas.hintsFor, this]
/-- A response that assembles brings the verifier's point near 0. -/
theorem Plain.near (h : Plain P R) (C : R.Combines) {z : Vec 5 Fq} (some : (R.key.assemble R.found (List.ofFn z)).isSome) :
    size (centred (P.a.2.app (z + modq (Nilas.unit 0)) - scale R.c.2 (scaleUp (high (image P.a.2 P.s))))) ≤ 523777 := by
  obtain ⟨-, κ, w1⟩ := h.steers
  have := C.assemble (h.challenge.1 ▸ h.pk ▸ P.ball) z
  simp only [h.radius, h.a, h.s, κ, w1] at this
  have near := (this.1 some).1
  generalize P.a.2.app _ - _ = u at near ⊢
  refine size_le_iff.2 fun i => ?_
  have far := useHint_near (Nilas.hintsFor u 0 i) (u i)
  rwa [near, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_sub, ZMod.natAbs_valMinAbs_neg] at far
theorem Plain.far (h : Plain P R) : 1700000 ≤ size (centred (scale R.c.2 (scaleUp (high (image P.a.2 P.s))))) := by
  obtain ⟨i, a, b⟩ := P.far
  rw [h.challenge.2, h.pk]
  refine le_trans ?_ (natAbs_le_size _ i)
  rw [centred, ZMod.valMinAbs_def_pos]
  generalize ZMod.val _ = x at a b ⊢
  have : (Common.q : ℕ) = 8380417 := rfl
  rw [this]
  split <;> omega
/-- Without the key the response is 0 after the shift, and no hints bring -c t₁ 2^d to the high bits 0. -/
theorem Plain.misses (h : Plain P R) (C : R.Combines) : R.key.assemble R.found (List.ofFn (modq R.y.1)) = none := by
  refine Option.not_isSome_iff_eq_none.1 fun some => ?_
  have near := h.near C some
  rw [h.y, back, modq_neg, neg_add_cancel, app_zero, zero_sub, size_neg] at near
  have := h.far; omega
/-- Two responses that sum to the true response plus the nonce do not both assemble. -/
theorem Plain.apart (h : Plain P R) (C : R.Combines) {a b : Vec 5 Fq} (e : a + b = modq (R.y.1 + scale R.c.2 R.s.1) + modq R.y.1) :
    R.key.assemble R.found (List.ofFn a) = none ∨ R.key.assemble R.found (List.ofFn b) = none := by
  by_contra c
  rw [not_or, ← Option.not_isSome_iff_eq_none, ← Option.not_isSome_iff_eq_none, not_not, not_not] at c
  have na := h.near C c.1
  have nb := h.near C c.2
  have nr := h.near C (C.quiet h.quiet)
  have far := h.far
  generalize modq (R.y.1 + scale R.c.2 R.s.1) = r at e nr
  rw [h.y, back, modq_neg] at e
  generalize scale R.c.2 (scaleUp (high (image P.a.2 P.s))) = t at na nb nr far
  generalize modq (Nilas.unit 0) = κ at e na nb nr
  have s : (P.a.2.app (r + κ) - t) - ((P.a.2.app (a + κ) - t) + (P.a.2.app (b + κ) - t)) = t := by
    have : b = r + -κ - a := by rw [← e]; abel
    simp only [this, app_add, app_sub, app_neg]; abel
  have t1 := size_sub (P.a.2.app (r + κ) - t) ((P.a.2.app (a + κ) - t) + (P.a.2.app (b + κ) - t))
  have t2 := size_add (P.a.2.app (a + κ) - t) (P.a.2.app (b + κ) - t)
  rw [s] at t1; omega

end Refine.RangeKeys.Honest
