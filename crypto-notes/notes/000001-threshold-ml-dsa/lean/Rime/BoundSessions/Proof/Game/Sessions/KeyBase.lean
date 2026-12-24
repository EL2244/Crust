import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live

theorem bind_eq {α β : Type} {a a' : Option α} {f f' : α → Option β} (h : a = a') (h' : ∀ x, f x = f' x) :
    a.bind f = a'.bind f' := by rw [h, funext h']
end Rime.BoundSessions.Model.Key
