import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
namespace Rime.Counted.Library.Programs
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val
open Cost.Data (code)

def tuple : List Val → Val := List.foldr pair (num 0)

end Rime.Counted.Library.Programs
