import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Cost.Statement.Machine
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
/-! # The code of the empty type, for games with no call below -/
noncomputable section
namespace Rime.Counted.Library.Programs
open Rime.Counted.Library.Named
open Cost.Data (code)
instance : _root_.Cost.Data Empty := ⟨(·.elim)⟩
end Rime.Counted.Library.Programs
