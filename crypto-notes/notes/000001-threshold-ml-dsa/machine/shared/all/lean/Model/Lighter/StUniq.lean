import Model.Lighter.StUniqB
/-! A string is a candidate for at most one late shift. -/
set_option exponentiation.threshold 3000
namespace Lighter.Layer
open Skel Sig E2E Classical
variable {K : Layer}
theorem uniq_rare (hL : K.toLevel.Ok) (ho : K.off = K.toLevel.offs) : K.matLaw.Pr (fun A => decide (¬ K.Uniq A)) ≤ 1 / 2 ^ 2800 := by
  obtain ⟨l4, lk, k8, -, -, -, -, hg⟩ := hL
  rcases hg with ⟨g, k6⟩ | g
  · exact StU.rare_of K ho l4 (Or.inl ⟨by unfold Level.m; rw [g], rfl⟩) (StU.fig16 K.k (by omega) k6)
  · exact StU.rare_of K ho l4 (Or.inr ⟨by unfold Level.m; rw [g], rfl⟩) (StU.fig44 K.k (by omega) (by omega))
end Lighter.Layer
