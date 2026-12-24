import Ml87.Glaze.Centred.Statement.Linked
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftEnds
import Ml87.Glaze.Centred.Game.Proof.Continuous
-- A copy of `Glaze.Centred.Proof.Shifted.Linked` at the constants of ML-DSA-87.
/-! # The ends on the grid are at most the ends at continuous errors -/
noncomputable section
namespace Glaze.Game
open JointTest

theorem endsLinked_of (ends : Ends) : EndsLinked := fun _ U B row lt => (if_neg lt.ne).trans_le (grid_le ends row lt U B)
theorem Generated.shiftedLinked : Generated.ShiftedLinked := fun Γ C n Qr U j A row lt =>
  step_link row lt (Generated.Ending.ideal_le (T := Γ.test U n.extracted.realized.Z) (B := Generated.solver' C n Qr U j A)
    (fun _ _ _ => .of_eq (Generated.Ending.forger'_eq ..)) (onGrid (Γ.ρ.grid.1, Γ.ρ.grid.2)) fun x => toOpen U x.1)

end Glaze.Game
