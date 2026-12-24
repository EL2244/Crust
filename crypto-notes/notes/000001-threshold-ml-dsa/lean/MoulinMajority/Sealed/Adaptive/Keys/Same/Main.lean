import MoulinMajority.Sealed.Adaptive.Keys.Same.Proof
/-! # The processes of key runs under falls are those of the static layer: the theorems -/
namespace MoulinMajority.Adaptive.Sealed.Keys.Same
theorem oneToOne : OneToOne := oneToOne_holds
theorem sameSteps : SameSteps := sameSteps_holds
end MoulinMajority.Adaptive.Sealed.Keys.Same
