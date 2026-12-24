import Ml87.Quantum.Proof.OpensKeepsSplit
import Ml87.Quantum.Proof.OpensTwin
-- A copy of `Quantum.Proof.OpensKeeps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Keeps: a node matches itself, so agreement within one game is a case of agreement of two -/
noncomputable section
namespace Quantum.Opened
open Classical Finset Function Keeping

theorem Keeping.match_self {Y J K C : Type} (c : Ctx J K Y C) : Match c c :=
  ⟨rfl, rfl, rfl, fun _ _ _ => ⟨id, injective_id, fun _ => ⟨fun _ _ => rfl, Iff.rfl⟩⟩⟩
theorem keeps : Keeps := by
  intro Y J K C B B' _ _ _ _ _ _ c Φ hc
  refine ⟨fun j n O O₀ hO => ⟨split_stepR hO, fun g => ⟨split_stepI hc hO g.1, fun T hT => ?_, unfit_stepI hc g.2.2.1,
      agree_stepI hc hc (match_self c) g.2.1 g.2.1 g.2.2.2 hO⟩, sum_stepR c j O Φ⟩,
    fun O₀ => ⟨split_of_other fun _ _ _ _ => rfl, fun g => ⟨split_of_other (fun _ _ _ _ => rfl) g.1,
      fun T hT => app_zero _ (g.2.1 T hT), fun T w hw => app_zero_at _ (g.2.2.1 T w hw), fun T k y₁ y₀ f₁ f₀ s => ?_⟩⟩,
    fun c' P hn => ⟨fun h => ⟨fun T j hj => sp_iff.2 (sp_showR hn h T hj), fun T j hT hs => zero_showR _ P Φ hT hs⟩,
      fun g => ⟨split_showI hn g.1, fun T hT => if_neg hT, unfit_showI hn g.2.2.1, agree_showI g.2.2.2 hn hn rfl rfl⟩,
      sum_showR _ P Φ⟩⟩
  · unfold stepI
    by_cases hj : j ∈ c.shown
    · simp only [if_pos hj]; exact app_zero O (g.2.1 T hT)
    · simp only [if_neg hj, if_neg hT]
  · unfold app; rw [g.2.2.2 T k y₁ y₀ f₁ f₀ s]
end Quantum.Opened
