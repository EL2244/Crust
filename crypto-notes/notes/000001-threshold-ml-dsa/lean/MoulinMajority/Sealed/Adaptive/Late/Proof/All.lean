import MoulinMajority.Sealed.Adaptive.Late.Proof.Ahead
import MoulinMajority.Sealed.Adaptive.Late.Proof.Check
import MoulinMajority.Sealed.Adaptive.Late.Proof.HeldHands
import MoulinMajority.Sealed.Adaptive.Late.Proof.HeldWide
import MoulinMajority.Sealed.Adaptive.Late.Proof.Link
import MoulinMajority.Sealed.Adaptive.Late.Proof.More
import MoulinMajority.Sealed.Adaptive.Late.Proof.Redraw
import MoulinMajority.Sealed.Adaptive.Late.Proof.Split
import MoulinMajority.Sealed.Adaptive.Late.Proof.TopCalls
import MoulinMajority.Sealed.Adaptive.Late.Proof.TopKey
import MoulinMajority.Sealed.Adaptive.Late.Proof.TopShape
import MoulinMajority.Sealed.Adaptive.Late.Proof.TopSim
import MoulinMajority.Sealed.Adaptive.Late.Proof.Wrap
/-! # All steps -/
namespace MoulinMajority.Adaptive.Late
theorem allLate : AllLate where
  checks := checksLate
  splits := splitsLate
  wraps := wrapsLate
  redraws := redrawsLate
  wides := widesLate
  sums := sumsLate
  links := linksLate
  hands := handsLate
  ahead := aheadLate
  more := moreLate
theorem simulated_holds : Simulated := simulated_of allLate
end MoulinMajority.Adaptive.Late
