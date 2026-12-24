import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.Seeds
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Q α β γ σ τ Z : Type}

theorem avg_add' (p : PMF β) (F F' : β → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ :=
  avg_bind p f φ

end Rime.Seeds
