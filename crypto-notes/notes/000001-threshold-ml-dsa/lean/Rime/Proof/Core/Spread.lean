import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Core.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Shared.Games.Roster.Core.Spread
open Classical Finset Function Common MeasureTheory
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  show fixed g (p.bind f) = _
  induction p with
  | ret a => simp [Prog.bind, fixed]
  | draw p k ih => simp only [Prog.bind, fixed, PMF.bind_bind, ih]
  | ask z k ih => simp only [Prog.bind, fixed, ih]
def head (o : Out) : Rho := fun i => o (i.castLE (by decide))

end Shared.Games.Roster.Core.Spread
