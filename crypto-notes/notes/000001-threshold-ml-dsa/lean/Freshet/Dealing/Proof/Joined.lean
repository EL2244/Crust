import Freshet.Dealing.Statement.Joined
import Freshet.Proof.Views.Count
/-! # The forgery theorem of the preparation and the views

From the simulation, the counts, the views' reduction to the core and the core's bound. The views' reduction sums the core's
chance over the `U K` keys of the views game, and each term takes one of the core's two bounds, at the calls of `H` that `toViews` makes
plus four for each vote. -/
namespace Freshet.Dealing
open Common Finset

theorem unforgeable_of (hs : Simulates) (hc : Counts) (hv : Views.Reduces) (hb : Core.BoundAnswer) : Unforgeable := by
  intro G w hG hw W eS μ e δ hfit he hnear hδ o₀ 𝒜 qh qm h1 h2
  refine (hs G hG 𝒜 qh qm h1 h2).trans ?_
  unfold bound perKey Setting.coreCalls
  rw [add_right_comm, add_assoc (forged 𝒜 + _)]
  obtain ⟨cH, cG, cV⟩ := hc G w hw 𝒜 qh qm h1 h2
  refine add_le_add le_rfl ((hv G.views _ _ _ hG.2.1 cG cV).trans (add_le_add ?_ le_rfl))
  exact sum_le_sum fun j _ => hb _ W eS μ e δ hfit he hnear hδ _ _ o₀ (Views.toCore_calls _ _ _ _ cH cV)

theorem unforgeableLate_of (hs : Simulates) (hc : Counts) (hv : Views.Reduces) (hb : Core.Late.Bound) : UnforgeableLate := by
  intro G w hG hw W eS μ e δ hfit he hnear hδ 𝒜 qh qm h1 h2
  refine (hs G hG 𝒜 qh qm h1 h2).trans ?_
  unfold boundLate perKeyLate Setting.coreCalls
  rw [add_right_comm, add_assoc (forged 𝒜 + _)]
  obtain ⟨cH, cG, cV⟩ := hc G w hw 𝒜 qh qm h1 h2
  refine add_le_add le_rfl ((hv G.views _ _ _ hG.2.1 cG cV).trans (add_le_add ?_ le_rfl))
  exact sum_le_sum fun j _ => hb _ W eS μ e δ hfit he hnear hδ _ _ (Views.toCore_calls _ _ _ _ cH cV)

end Freshet.Dealing
