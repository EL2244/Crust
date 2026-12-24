import MoulinMajority.Adaptive.Proof.Ahead
import MoulinMajority.Adaptive.Proof.Check
import MoulinMajority.Adaptive.Proof.HeldAll
import MoulinMajority.Adaptive.Proof.LinkAll
import MoulinMajority.Adaptive.Proof.More
import MoulinMajority.Adaptive.Proof.Packed
import MoulinMajority.Adaptive.Proof.PackedSolve
import MoulinMajority.Adaptive.Proof.Plain
import MoulinMajority.Adaptive.Proof.Solve
import MoulinMajority.Adaptive.Proof.Split
import MoulinMajority.Adaptive.Proof.TopAll
import MoulinMajority.Adaptive.Proof.Wrap
/-! # All steps -/
namespace MoulinMajority.Adaptive
theorem allSteps : AllSteps where
  checks := checks
  splits := splits
  wraps := wraps
  held := held.1
  wides := held.2.1
  sums := held.2.2.1
  links := linksHeld
  hands := held.2.2.2
  ahead := ahead
  more := oneMore ⟨Patch.solvableMake, Patch.solvableBatch, Patch.solvablePacked, Patch.worksPlain, Patch.worksPacked⟩
theorem simulated_holds : SimulatedFalls := simulatedFalls allSteps
end MoulinMajority.Adaptive
