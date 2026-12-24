import Glaze.Game.Proof.Generated.ShiftEndsFilled
import Glaze.Game.Proof.Generated.ShiftEndsCalls
import Glaze.Game.Proof.Generated.ShiftEndsLattices
/-! # Under a shifted key: more corrupt parties, the calls of the forger, and the end at lattice problems -/
namespace Glaze.Game.Generated

theorem filledLate : FilledLate := Ending.filled
theorem callingLate : CallingLate := Ending.calling
theorem endsLate : EndsLate := Ending.ends

end Glaze.Game.Generated
