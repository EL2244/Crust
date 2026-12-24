import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftEndsFilled
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftEndsCalls
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftEndsLattices
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftEnds` at the constants of ML-DSA-87.
/-! # Under a shifted key: more corrupt parties, the calls of the forger, and the end at lattice problems -/
namespace Glaze.Game.Generated

theorem filledLate : FilledLate := Ending.filled
theorem callingLate : CallingLate := Ending.calling
theorem endsLate : EndsLate := Ending.ends

end Glaze.Game.Generated
