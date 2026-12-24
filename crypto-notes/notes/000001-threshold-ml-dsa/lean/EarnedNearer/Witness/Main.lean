import EarnedNearer.Witness.Row
import EarnedNearer.Witness.Matrix
import EarnedNearer.Witness.Base
import EarnedNearer.Witness.ControlSum
/-! # Witnesses and controls for the masked sum -/
namespace EarnedNearer.Witness.Main
theorem gains : Gains := Witness.gains
theorem live : Live := Witness.live
theorem matrices : Matrices := Witness.matrices
theorem atRow : AtRow := Witness.atRow
theorem atBase : AtBase := Witness.atBase
theorem needsGood : NeedsGood := Witness.needsGood
theorem needsBand : NeedsBand := Witness.needsBand
theorem needsSum : NeedsSum := Witness.needsSum
end EarnedNearer.Witness.Main
