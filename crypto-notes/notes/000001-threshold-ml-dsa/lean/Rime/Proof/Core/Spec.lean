import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Shared.Games.Roster.Core
open Classical Finset Function Common
variable {Q α : Type} {R : Q → Type}

def cut (p : Q → Bool) (d : α) : Prog Q R α → ℕ → Prog Q R α
  | .ret a, _ => .ret a
  | .draw l k, n => .draw l fun b => cut p d (k b) n
  | .ask x k, n => if p x ∧ n = 0 then .ret d else .ask x fun r => cut p d (k r) (n - (p x).toNat)

end Shared.Games.Roster.Core
