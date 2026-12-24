import Ogive.Proof.Attempt.Top
import Ogive.Proof.Core.All
/-! # The step from the core to MLWE and SelfTargetMSIS, in both forms -/
namespace Ogive

theorem Three.coreStep : Three.CoreStep := coreStep_from freshInputs gridDraws sounds nears
theorem Pairs.coreStep : Pairs.CoreStep := coreStep_from freshInputs gridDraws sounds
end Ogive
