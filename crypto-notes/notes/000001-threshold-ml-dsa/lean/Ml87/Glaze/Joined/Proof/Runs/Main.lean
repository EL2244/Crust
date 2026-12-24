import Ml87.Glaze.Joined.Proof.Figures.Main
import Ml87.Glaze.Joined.Proof.Honest.Main
import Ml87.Glaze.Joined.Proof.Honest.Path
import Ml87.Glaze.Joined.Proof.Runs.Accepts
import Ml87.Glaze.Joined.Proof.Runs.Controls
import Ml87.Glaze.Joined.Proof.Runs.Dealt
import Ml87.Glaze.Joined.Proof.Runs.Lax
import Ml87.Glaze.Joined.Proof.Runs.Near
import Ml87.Glaze.Joined.Proof.Runs.Signs
-- A copy of `Glaze.Joined.Proof.Runs.Main` at the constants of ML-DSA-87.
/-! # Honest runs sign: the theorems -/
namespace Glaze.Game.Joined

theorem signsUnder : SignsUnder := Run.signsUnder_of runs correct
theorem signs₃ : Signs₃ := signs₃_of specFigured
theorem signsNamed : SignsNamed := signsNamed_of signs₃
theorem signsDealt : SignsDealt := signsDealt_of signsNamed

end Glaze.Game.Joined
