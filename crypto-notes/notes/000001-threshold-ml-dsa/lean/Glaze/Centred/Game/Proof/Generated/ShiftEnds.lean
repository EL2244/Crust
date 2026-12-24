import Glaze.Centred.Game.Proof.Generated.ShiftEndsFilled
import Glaze.Centred.Game.Proof.Generated.ShiftEndsCalls
import Glaze.Centred.Game.Proof.Generated.ShiftEndsLattices
-- A copy of `Glaze.Game.Proof.Generated.ShiftEnds` for lists of rows, files and three widths.
/-! # Under a shifted key: more corrupt parties, the calls of the forger, and the end at lattice problems -/
namespace Glaze.Game.Generated

theorem filledLate : FilledLate := Ending.filled
theorem callingLate : CallingLate := Ending.calling
theorem endsLate : EndsLate := Ending.ends

end Glaze.Game.Generated
