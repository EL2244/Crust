import LowerBounds.Reject.Rests.Proof.Whole
import LowerBounds.Reject.Rests.Proof.Point
import LowerBounds.Reject.Rests.Proof.Keep
import LowerBounds.Reject.Rests.Proof.Share
/-! # The two bounds in closed form -/
namespace LowerBounds.Reject.Rests

theorem wholeRoot_holds : WholeRoot := wholeRoot_of point_holds keepMean_holds

theorem nearShare_holds : NearShare := nearShare_of energy_holds

end LowerBounds.Reject.Rests
