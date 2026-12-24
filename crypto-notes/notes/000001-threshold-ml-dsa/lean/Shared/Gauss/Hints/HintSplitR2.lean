import Shared.Gauss.Lemmas.RimeDefs
import Shared.Gauss.Hints.HintRing

open scoped ENNReal BigOperators
open MeasureTheory

namespace Shared.F3.Hint
open Shared.Mldsa.Rime (wP)

theorem split_wP_apply {α : Type} [Inhabited α] (f : α → ℝ≥0∞) (h0 : ∑' x, f x ≠ 0) (h1 : ∑' x, f x ≠ ∞)
    (x : α) : wP f x = f x * (∑' x, f x)⁻¹ := by
  unfold wP; rw [dif_pos ⟨h0, h1⟩]; exact PMF.normalize_apply h0 h1 x

end Shared.F3.Hint
