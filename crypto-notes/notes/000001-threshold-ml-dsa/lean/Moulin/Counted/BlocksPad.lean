import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin
open Cost.Val hiding put
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n K N : ℕ}

section
variable {x y : ZMod (2 ^ k)}
instance (priority := 1100) [h : Ev E v ((x.val + y.val) % 2 ^ k) (sized b) c m] : Ev E v (x + y) (sized b) c m :=
  h.zmod (ZMod.val_add ..)
end
instance (priority := 900) {i : Fin n} [hn : Up E v n N c' m'] [h : Ev E v i (sized b) c m] : Ev E v i.val (upto N) c m :=
  h.as fun _ t => ⟨t.1, i.isLt.le.trans hn.ev.most⟩

end Cost
