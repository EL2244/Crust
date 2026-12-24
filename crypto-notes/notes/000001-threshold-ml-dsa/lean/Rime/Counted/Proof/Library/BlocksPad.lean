import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesRime
open Cost.Val hiding put
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n K N : ℕ}

instance (priority := 900) {i : Fin n} [hn : Up E v n N c' m'] [h : Ev E v i (sized b) c m] : Ev E v i.val (upto N) c m :=
  h.as fun _ t => ⟨t.1, i.isLt.le.trans hn.ev.most⟩

end Cost
