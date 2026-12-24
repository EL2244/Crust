import LateApproval.Proof.Tops.RunGlue
import LateApproval.Proof.Gate.Run

/-! # The theorems on the engine, from the bounds with no gate -/
namespace LateApproval.Three.Run

theorem unforgeable_of (core : CoreLate) (tr : Wire.Translates) (batches : ToBatches) : Unforgeable := unforgeable_from holds core tr batches
theorem chained_of (core : CoreLate) (tr : Wire.Translates) (batches : ToBatches) (shown : Wire.Shown) : Chained :=
  chained_from holds core tr batches shown

end LateApproval.Three.Run
