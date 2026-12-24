import Common.Hops.Proof.Eval
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Library.Tables
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Counted.Library.Named
open Common (Layer Gains Nothing Sends)

def digits {n : ℕ} (s : Fin n → Fin 256) : ℕ := ∑ i, (s i).val * 256 ^ i.val

end Rime.Counted.Library.Tables
