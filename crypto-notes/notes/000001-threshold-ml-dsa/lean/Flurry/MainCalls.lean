import Flurry.Main
import Flurry.Proof.Published
/-! # The top theorems on the reductions' calls, and on the step to the published SelfTargetMSIS -/
namespace Flurry.Main
/-- With ideal set-up, the lattice reductions' calls of the hash are counted from the player's calls on the paths whose draws can
occur, on any replies. -/
theorem idealCalls : IdealCalls := Flurry.idealCalls
/-- Around a classical adversary of the full game, the calls of the hash by each reduction in the bounds are counted in the same way. -/
theorem fullCalls : Setup.FullCalls := Setup.fullCalls
/-- The reductions to the identity keys and the KEM ask for few signatures and decapsulations. -/
theorem fewOwnCalls : Setup.FewOwnCalls := Setup.fewOwnCalls
/-- The classical bounds in numbers hold at the published form of SelfTargetMSIS, at a price for each opened offer. -/
theorem published : Setup.Published := Setup.published_of figures gridFigures.1 samplerFigures
/-- The same for the bounds with one target, which pay the price once. -/
theorem oneTargetPublished : OneTarget.Published :=
  OneTarget.published_of oneTargetFigures.2.1 oneTargetGridFigures.1 oneTargetSamplerFigures
end Flurry.Main
