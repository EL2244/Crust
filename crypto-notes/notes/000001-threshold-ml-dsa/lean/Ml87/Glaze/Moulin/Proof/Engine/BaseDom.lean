import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
-- A copy of `Moulin.Proof.Engine.BaseDom`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {c c' e e' : ℝ≥0∞} {p p' p'' : Steps G α}

theorem Dom.mono (h : Dom c e p p') (hc : c ≤ c') (he : e ≤ e') : Dom c' e' p p' :=
  fun σ k s g hg => (h σ k s g hg).trans (by gcongr)
theorem Dom.trans (h : Dom c e p p') (h' : Dom c' e' p' p'') : Dom (c * c') (c * e' + e) p p'' :=
  fun σ k s g hg => (h σ k s g hg).trans <| by
    rw [mul_assoc, ← add_assoc, ← mul_add]; gcongr; exact h' σ k s g hg

end Moulin.Engine
