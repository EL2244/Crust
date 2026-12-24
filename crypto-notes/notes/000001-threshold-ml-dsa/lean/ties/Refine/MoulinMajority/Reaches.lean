import Refine.MoulinMajority.Witness.Signs
namespace Refine.MoulinMajority

/-- Witness: an honest run of the translated calls under a key other than 0 reaches a signature that the verifier accepts, with
the response tied to the key and the nonce that the code holds. -/
theorem signs : Refine.Moulin.Signs := Refine.Moulin.Honest.signs_of (by decide)
end Refine.MoulinMajority
