import Refine.Digest.Proof.Digits
import Refine.Mldsa.Abs

/-! # The response, the hint and the challenge that digits give -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest _root_.Digest Fips204 Refine.Mldsa

def response (X : Digits) : Vector R 5 :=
  .ofFn fun m => .ofFn fun u => digit X m u + 1024 * digit X (5 + m) u - 524091
def hint (X : Digits) : Vector R2 6 := .ofFn fun k => .ofFn fun u => (digit X 10 u).toNat.testBit k
def challenge (X : Digits) : R := .ofFn fun u => digit X 10 u / 64 % 2 - digit X 10 u / 128 % 2

theorem response_eq (x : RustDigits) (hx : InRange (digits x)) : digits.response_of x ⦃ z =>
    AllRed z.val 5 ∧ vq z.val 5 = modq (response (digits x)) ∧ centre (vq z.val 5) = response (digits x) ∧
      Fips204.Within (-524288) 524288 (response (digits x)) ⦄ := by
  have low : ∀ m < 5, ∀ u < 256, (cell x m u).val ≤ 1654 := fun m hm u hu =>
    ((inRange_iff x).1 hx m (by omega) u hu).trans (by unfold digits.BOUND; interval_cases m <;> simp)
  have high : ∀ m < 5, ∀ u < 256, (cell x (5 + m) u).val ≤ 1022 := fun m hm u hu =>
    ((inRange_iff x).1 hx (5 + m) (by omega) u hu).trans (by unfold digits.BOUND; interval_cases m <;> simp)
  have entry : ∀ m (hm : m < 5) u (hu : u < 256), (response (digits x))[m][u] =
      (cell x m u).val + 1024 * (cell x (5 + m) u).val - 524091 := fun m hm u hu => by
    simp only [response, Vector.getElem_ofFn, digit_cell x m (by omega), digit_cell x (5 + m) (by omega)]
  refine spec_mono (response_of_spec x hx) fun z hz => ⟨⟨by simp, fun m hm u hu => ?_⟩, ?_, ?_, fun m u => ?_⟩
  · exact (hz m hm u hu).trans_lt (Nat.mod_lt _ (by decide))
  · refine Vector.ext fun m hm => Vector.ext fun u hu => ?_
    simp only [vq, rq, modq, toRq, Vector.getElem_ofFn, Vector.getElem_map, entry]
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff', show (z.val[m]!.val[u]!).val = _ from hz m hm u hu]
    simp only [q]; omega
  · refine Vector.ext fun m hm => Vector.ext fun u hu => ?_
    have := low m hm u hu
    have := high m hm u hu
    simp only [vq, rq, centre, Vector.getElem_ofFn, Vector.getElem_map, entry, ZMod.val_natCast]
    rw [show (z.val[m]!.val[u]!).val = _ from hz m hm u hu]
    simp only [modpm, q]; split_ifs <;> omega
  · have := low m m.isLt u u.isLt
    have := high m m.isLt u u.isLt
    have := entry m m.isLt u u.isLt
    simp only [Fin.getElem_fin]; omega

theorem hint_eq (x : RustDigits) : digits.hint_of x ⦃ h => v2 h.val 6 = hint (digits x) ⦄ := by
  refine spec_mono (hint_of_spec x) fun h hh => Vector.ext fun k hk => Vector.ext fun u hu => ?_
  simp only [v2, r2, hint, Vector.getElem_ofFn, digit_cell x 10 (by omega), Int.toNat_natCast]
  exact hh k hk u hu

theorem challenge_eq (x : RustDigits) :
    digits.challenge_of x ⦃ c => Red c ∧ rq c = toRq (challenge (digits x)) ⦄ := by
  refine spec_mono (challenge_of_spec x) fun c hc => ⟨fun u hu => ?_, Vector.ext fun u hu => ?_⟩
  · exact (hc u hu).trans_lt (Nat.mod_lt _ (by decide))
  · simp only [rq, toRq, challenge, Vector.getElem_ofFn, Vector.getElem_map, digit_cell x 10 (by omega)]
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff', hc u hu]
    simp only [q]; omega

end Refine.Digest
