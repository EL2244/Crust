import MoulinHelped.Threshold.Proof.Signs
import MoulinHelped.Threshold.Proof.SigningRun
import MoulinHelped.Threshold.Proof.FastRun
import MoulinHelped.Witness.NonzeroKeyFast.All
/-! # The witnesses of courses that end in a signature -/
namespace MoulinHelped.Threshold
theorem some_course_signs : Signs :=
  let ⟨G, o, _, v, _, _, _, _, _, _, hG, hC, h, e, _, ok, hs, sg, valid⟩ := signing_run; ⟨G, o, v, hG, hC, ends_of hG h e ok hs sg valid⟩
theorem some_short_course_signs : SignsShort :=
  let ⟨G, o, _, b, _, _, _, _, _, _, hG, hC, _, h, helper, e, ok, hs, sg, valid⟩ := Fast.Witness.keyed_run
    (good := fun _ b o z A a s q σ ok => ¬ (ok ∧ Fast.Witness.Whole b o z A a s q σ)) fun _ _ _ _ _ _ _ _ _ w => not_not.2 ⟨trivial, w⟩
  ⟨G, o, b, hG, hC, helper, ends_of (v := b.phase) hG h e ok hs sg valid⟩
theorem some_short_course_signs_beside_corrupt : SignsShortBeside :=
  let ⟨G, o, _, b, _, _, _, _, _, _, hG, bad, helper, h, e, _, ok, hs, sg, valid⟩ := fast_run
  ⟨G, o, b, hG, bad, helper, ends_of (v := b.phase) hG h e ok hs sg valid⟩
theorem messages_are_logged : Logged := logged
end MoulinHelped.Threshold
