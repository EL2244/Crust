import LowerBounds.Seeds.Proof.Short
import LowerBounds.Seeds.Proof.Setup
import LowerBounds.Seeds.Proof.LeftOut
import LowerBounds.Seeds.Proof.Stock
/-! # Lower bounds on seeds: the theorems -/
namespace LowerBounds.Seeds

/-- Releases of degree `D` in a state of `L` elements run out after `C(L + D, D)` rounds. -/
theorem low_degree : ClaimLowDegree := lowDegree_holds
/-- A seed from hashes alone needs set-up entropy that grows with the rounds, or many wide points. -/
theorem stock : Stock.Claim := Stock.claim_holds
/-- Public data and `q - f` shares fix a perfectly unique value. -/
theorem pins : ClaimPins := pins_holds
/-- If each vote is judged alone, the check binds each share. -/
theorem judged_alone : ClaimAlone := alone_holds
/-- The set-up publishes or delivers `N - q` values a round. -/
theorem setup_price : ClaimSetup := setup_holds
/-- The pins for a late party's vote have `f + 1` makers. -/
theorem late_makers : ClaimMakers := makers_holds
/-- A late party's vote, judged alone, holds `f + 1` values. -/
theorem late_vote : ClaimLateVote := lateVote_holds
/-- A run in which the network holds some parties' messages looks like one in which they crashed. -/
theorem held_like_crashed : LeftOut.ClaimHeld := LeftOut.held_holds
/-- If a set-up leaves crashed parties out, held honest parties lower the release point in the same way. -/
theorem left_out : LeftOut.ClaimLeftOut := LeftOut.leftOut_holds
/-- Each party left out lowers the release point by one vote. -/
theorem release : ClaimRelease := release_holds
/-- Dropping late parties from the committee costs liveness, and then safety. -/
theorem drop_late : LeftOut.ClaimDrop := LeftOut.drop_holds

end LowerBounds.Seeds
