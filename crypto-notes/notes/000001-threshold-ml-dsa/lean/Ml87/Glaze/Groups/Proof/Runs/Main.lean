import Ml87.Glaze.Groups.Proof.Figures.Main
import Ml87.Glaze.Groups.Proof.Honest.Main
import Ml87.Glaze.Groups.Proof.Honest.Path
import Ml87.Glaze.Groups.Proof.Runs.Accepts
import Ml87.Glaze.Groups.Proof.Runs.Controls
import Ml87.Glaze.Groups.Proof.Runs.Dealt
import Ml87.Glaze.Groups.Proof.Runs.Lax
import Ml87.Glaze.Groups.Proof.Runs.Near
import Ml87.Glaze.Groups.Proof.Runs.Signs
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Main` for keys on small groups.
/-! # Honest runs sign: the theorems -/
namespace Glaze.Game.Joined

theorem signsUnder : SignsUnder := Run.signsUnder_of runs correct
theorem signs₃ : Signs₃ := signs₃_of specFigured
theorem signsNamed : SignsNamed := signsNamed_of signs₃
theorem signsDealt : SignsDealt := signsDealt_of signsNamed

end Glaze.Game.Joined
