import Honest.Chance
import Honest.CMomentB
/-! The tail of a sum of wide integers. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- The sum of N wide integers passes 8,145,675,212 = (P - 1)/2 - 90,112 in size with a small chance. -/
theorem wide_tail (N : Nat) (hN : N ≤ 128) :
    2902 * (draws wideL 0 N).Pr (fun w => decide (8145675212 < (Sig.sumTo N w).natAbs)) ≤ wrapBound N := by
  unfold wrapBound
  split
  · exact Mo.tail_of Mo.fine25 ‹_› (by decide)
  · split
    · exact Mo.tail_of Mo.fine64 ‹_› (by decide)
    · exact Mo.tail_of Mo.fine128 hN (by decide)
end Threshold.Moulin.Hon
