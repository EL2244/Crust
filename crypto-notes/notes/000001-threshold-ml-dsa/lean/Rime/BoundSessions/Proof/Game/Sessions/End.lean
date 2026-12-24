import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common End
open scoped ENNReal
variable {O α β : Type}

theorem avg_draw {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF β) (f : β → Prog Q R α) (s : σ)
    (F : α × σ → ℝ≥0∞) : avg (lawWith h (sample p >>= f) s) F = avg p fun b => avg (lawWith h (f b) s) F := avg_bind p _ F
theorem avg_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) (F : β → ℝ≥0∞) :
    avg (fixed g (sample p)) F = avg p F := congrArg (avg · F) (PMF.bind_pure p)
end Rime.BoundSessions.Model
