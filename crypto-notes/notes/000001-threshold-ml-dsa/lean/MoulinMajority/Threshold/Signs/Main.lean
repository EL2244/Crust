import MoulinMajority.Threshold.Proof.Signs
import MoulinMajority.Threshold.Proof.SigningRun
/-! # The witness of a course that ends in a signature -/
namespace MoulinMajority.Threshold
theorem some_course_signs : Signs :=
  let ⟨G, o, _, v, _, _, _, _, _, _, hG, hC, h, e, _, ok, hs, sg, valid⟩ := signing_run; ⟨G, o, v, hG, hC, ends_of hG h e ok hs sg valid⟩
theorem messages_are_logged : Logged := logged
end MoulinMajority.Threshold
