import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime
namespace BoundSessions
namespace Model
namespace Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Common.Hop (avg_map avg_le_avg avg_const)
open scoped ENNReal
variable {α β O : Type}

theorem avg_fixed_bind {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) (F) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [Live.fixed_bind]; exact avg_bind ..
theorem avg_fixed_pure {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (a : α) (F) : avg (fixed g (pure a)) F = F a := avg_pure ..
theorem avg_fixed_map {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → β) (F) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by rw [Hop.fixed_map]; exact avg_map ..
end Key
end Model
end BoundSessions
end Rime
