import Freshet.Dealing.Proof.RealLazy.Assembly
import Freshet.Dealing.Proof.RealLazy.SentLaw
import Freshet.Dealing.Proof.RealLazy.Deal
import Freshet.Dealing.Proof.RealLazy.PrepSteps
import Freshet.Dealing.Proof.RealLazy.Spares
import Freshet.Dealing.Proof.RealLazy.Act
/-! # The dealing hides the honest lots and rows (`RealToLazy`)

The real game is forged with an honest vouch at most as often as the lazy game, plus the chance of `badR` in the lazy run.
The proof couples the real game with the eager form of the lazy game move by move (`RealLazy.Assembly`). -/
namespace Freshet.Dealing
open RealLazy

theorem realToLazy : RealToLazy := realToLazy_of fun _ hG =>
  ⟨sentLaw hG, dealStep, prepStep hG, stepsPrep, sparesStep hG, actStep hG, stepsAct⟩
end Freshet.Dealing
