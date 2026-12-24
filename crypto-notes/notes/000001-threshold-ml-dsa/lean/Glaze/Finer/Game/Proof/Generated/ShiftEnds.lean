import Glaze.Finer.Game.Proof.Generated.ShiftEndsFilled
import Glaze.Finer.Game.Proof.Generated.ShiftEndsCalls
import Glaze.Finer.Game.Proof.Generated.ShiftEndsLattices
-- A copy of `Glaze.Game.Proof.Generated.ShiftEnds` for cells of 11 bits and more signers.
/-! # Under a shifted key: more corrupt parties, the calls of the forger, and the end at lattice problems -/
namespace Glaze.Game.Generated

theorem filledLate : FilledLate := Ending.filled
theorem callingLate : CallingLate := Ending.calling
theorem endsLate : EndsLate := Ending.ends

end Glaze.Game.Generated
