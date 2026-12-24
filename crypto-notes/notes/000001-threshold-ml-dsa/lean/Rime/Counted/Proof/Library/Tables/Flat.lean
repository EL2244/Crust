import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Counted.Library.Tables
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)

def bytesOf {n : ℕ} (w : _root_.Cost.Val) : Fin n → Fin 256 := fun i => .ofNat 256 (w.nat / 256 ^ i.val)

end Rime.Counted.Library.Tables
