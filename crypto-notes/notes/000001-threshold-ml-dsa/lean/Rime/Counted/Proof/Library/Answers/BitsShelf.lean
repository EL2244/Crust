import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
set_option exponentiation.threshold 600
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Library.Programs.Ans
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
variable
  {w y : Bytes}

theorem pack_inj (h : Cost.pack w = Cost.pack y) : w = y := Cost.Inj.out (congrArg num h)

end Rime.Counted.Library.Programs.Ans
