import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Quantum.Proof.BaseServe
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

theorem avg_same {β : Type} {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, F b = F' b) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun b hb => (h b hb).le) (avg_le_avg fun b hb => (h b hb).ge)

end Rime.BoundSessions.Model.Flags
