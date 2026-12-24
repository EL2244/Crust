import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Counted.Proof.Library.IntPad
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 8000
set_option maxRecDepth 4000
namespace Cost
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val}
theorem ev_fst {α : Type} {x : α} {r : Rep α} (h : r x v.fst) : Ev E v x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem ev_snd' {α : Type} {x : α} {r : Rep α} (h : r x v.snd) : Ev E v x r .snd 1 := ⟨_, _, rfl, h, le_rfl⟩

end Cost
