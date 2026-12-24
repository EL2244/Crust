import MoulinMajority.Sealed.Adaptive.Same.Proof.Maps
/-! # The processes under falls are those of the sealed layer: the theorems -/
namespace MoulinMajority.Adaptive.Sealed.Same
theorem oneToOne : OneToOne := oneToOne_holds
theorem formsMatch : FormsMatch := formsMatch_holds
theorem sameSteps : SameSteps := sameSteps_holds
theorem sameRuns : SameRuns := sameRuns_holds
end MoulinMajority.Adaptive.Sealed.Same
