import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Rime.Counted.Proof.Library.AnsListFold
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace Cost.Flat
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
variable {E : Library}
  {x : Bytes}

theorem to_fst {x y : Val} : To E (pair x y) .fst x 1 := .now rfl
theorem to_snd {x y : Val} : To E (pair x y) .snd y 1 := .now rfl

end Cost.Flat
