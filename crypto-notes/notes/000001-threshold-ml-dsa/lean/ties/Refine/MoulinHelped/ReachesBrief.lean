import Refine.MoulinHelped.Witness.SignsBrief
namespace Refine.MoulinHelped

/-- Witness: an honest four-round phase of the translated calls, with no helper, reaches a signature that the verifier accepts
under a key other than 0. The claim stands in Witness/BriefClaim.lean. -/
theorem signsBrief : Refine.Helped.SignsBrief := Refine.Helped.Honest.signsBrief_of (by decide)
end Refine.MoulinHelped
