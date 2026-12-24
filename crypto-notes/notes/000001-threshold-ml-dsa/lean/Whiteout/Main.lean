import Whiteout.Proof.OneCopy
import Whiteout.Proof.Steer
import Whiteout.Proof.Sums
import Whiteout.Proof.Table
import Whiteout.Proof.Top
/-! # Whiteout: the theorems -/

namespace Whiteout.Main
theorem unforgeable : Unforgeable := Whiteout.unforgeable
theorem unforgeable_stock : UnforgeableStock := Whiteout.unforgeableStock
theorem steering : Steering := Whiteout.steering
theorem cosines : Cosines := Whiteout.cosines
theorem recombines : Recombines := Whiteout.recombines
theorem from_one_copy : AdaptiveHints.FromOneCopy := AdaptiveHints.fromOneCopy

end Whiteout.Main
