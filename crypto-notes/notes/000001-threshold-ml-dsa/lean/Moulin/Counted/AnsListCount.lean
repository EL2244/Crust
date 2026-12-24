import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Moulin.Counted.AnsListFold
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
namespace Cost.Flat
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
variable {E : Library} {ρ D a g m m' n N k : ℕ} {c f test : Code}
  {v w ctx T : Val}

theorem To'.get {c' : Code} (h : To' E v c T m) (h' : To' E v c' w m') : To' E v (ap .get c c') (T.get w.path) (m + m' + 2 * w.size + 2) :=
  (h.op .get h').le (by simp only [Op.run]; omega)

end Cost.Flat
