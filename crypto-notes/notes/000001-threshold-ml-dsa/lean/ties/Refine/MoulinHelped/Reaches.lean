import Refine.MoulinHelped.Witness.Signs
namespace Refine.MoulinHelped

/-- Witness: an honest run of the translated calls with a six-round phase and no helper, under a key other than 0, reaches a
signature that the verifier accepts, with the response tied to the key and the nonce that the code holds. -/
theorem signs : Refine.Helped.Signs := Refine.Helped.Honest.signs_of (by decide)
end Refine.MoulinHelped
