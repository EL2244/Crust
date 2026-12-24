import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Moulin.Model.Numbers
open Shared.Gauss.Numbers
noncomputable section
namespace Shared.Gauss.Core.Mix
open Classical Function Common
open scoped ENNReal
variable {I Q α β γ σ τ κ Z : Type} {V : Z → Type}

theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : Common.avg (p.bind f) φ = Common.avg p fun b => Common.avg (f b) φ := avg_bind p f φ
theorem avg_mono (p : PMF β) {f f' : β → ℝ≥0∞} (h : ∀ b, f b ≤ f' b) : Common.avg p f ≤ Common.avg p f' := Hop.avg_le_avg fun b _ => h b
theorem avg_add (p : PMF β) (f f' : β → ℝ≥0∞) : Common.avg p (fun b => f b + f' b) = Common.avg p f + Common.avg p f' := by
  unfold Common.avg; rw [← ENNReal.tsum_add]; exact tsum_congr fun b => mul_add ..
theorem avg_event (p : PMF β) (E : β → Prop) : Common.avg p (fun b => if E b then 1 else 0) = chance p E := by
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun b => by by_cases h : E b <;> simp [h]
theorem fixed_draw (g : (z : Z) → V z) (p : PMF β) (f : β → Prog Z V α) :
    fixed g (sample p >>= f) = p.bind fun b => fixed g (f b) := rfl

end Shared.Gauss.Core.Mix
