import MoulinHelped.Adaptive.Proof.Ahead
import MoulinHelped.Adaptive.Proof.BriefAll
import MoulinHelped.Adaptive.Proof.Check
import MoulinHelped.Adaptive.Proof.HeldAll
import MoulinHelped.Adaptive.Proof.Lies
import MoulinHelped.Adaptive.Proof.LinkAll
import MoulinHelped.Adaptive.Proof.More
import MoulinHelped.Adaptive.Proof.Packed
import MoulinHelped.Adaptive.Proof.PackedSolve
import MoulinHelped.Adaptive.Proof.Plain
import MoulinHelped.Adaptive.Proof.Solve
import MoulinHelped.Adaptive.Proof.Split
import MoulinHelped.Adaptive.Proof.TopAll
import MoulinHelped.Adaptive.Proof.Wrap
/-! # All steps -/
open MoulinMajority
namespace MoulinHelped.Adaptive
theorem allSteps : AllSteps where
  checks := checks
  splits := splits
  lies := lies splitsEver
  wraps := wraps
  held := held.1
  briefs := briefsHeld
  wides := held.2.1
  sums := held.2.2.1
  links := linksHeld
  hands := held.2.2.2
  ahead := ahead
  more := oneMore ⟨Patch.solvableMake, Patch.solvableBatch, Patch.solvablePacked, Patch.worksPlain, Patch.worksPacked⟩
theorem simulated_holds : SimulatedFalls := simulatedFalls allSteps
end MoulinHelped.Adaptive
