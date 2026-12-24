import Glaze.Joined.Proof.Figures.Main
import Glaze.Joined.Proof.Honest.Main
import Glaze.Joined.Proof.Honest.Path
import Glaze.Joined.Proof.Runs.Accepts
import Glaze.Joined.Proof.Runs.Controls
import Glaze.Joined.Proof.Runs.Dealt
import Glaze.Joined.Proof.Runs.Lax
import Glaze.Joined.Proof.Runs.Near
import Glaze.Joined.Proof.Runs.Signs
/-! # Honest runs sign: the theorems -/
namespace Glaze.Game.Joined

theorem signsUnder : SignsUnder := Run.signsUnder_of runs correct
theorem signs₃ : Signs₃ := signs₃_of specFigured
theorem signsNamed : SignsNamed := signsNamed_of signs₃
theorem signsDealt : SignsDealt := signsDealt_of signsNamed

end Glaze.Game.Joined
