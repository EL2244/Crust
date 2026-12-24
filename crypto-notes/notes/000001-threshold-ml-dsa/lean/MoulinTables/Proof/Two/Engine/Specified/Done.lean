import MoulinTables.Proof.Two.Engine.Specified.Whole
import MoulinTables.Proof.Engine.Opened.Done

/-! # Frazil on the engine as specified: the claims, closed on the engine's theorems, in two rounds -/
namespace MoulinTables.Two.Run
theorem specifiedToRuns : SpecifiedToRuns := specifiedToRuns_of Opened.toLate
theorem unforgeableAsSpecified (wire : Wire.UnforgeableOnMessages) (numbers : Wire.NumbersOnMessages) : UnforgeableAsSpecified :=
  unforgeableAsSpecified_of Opened.toLate wire numbers
theorem joinedAsSpecified (wire : Wire.JoinedNumbers) : JoinedAsSpecified := joinedAsSpecified_of Opened.toLate wire
theorem deployedAsSpecified (wire : Wire.JoinedNumbers) : DeployedAsSpecified := deployedAsSpecified_of (joinedAsSpecified wire)
theorem specifiedNumbers : SpecifiedNumbers := specifiedNumbers_of Opened.figures
end MoulinTables.Two.Run
