import ExactSeeds.Robust.Proof.TopJoin
import ExactSeeds.Robust.Proof.Reduce
import ExactSeeds.SlotRuns.Proof.TopReduces
/-! The game on points against the game over the ideal engine, and against the stock signer. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open SlotRuns.Proof (pr_keyed_le)

theorem toValues_of (h : Realizes) : ToValues := by
  intro H E Γ G ρ cap strong B n fits hn W
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H E).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have := pr_keyed_le (bound_nonneg G n) (fun a s => G.onPoints ρ W cap a s (B (a, image a.2 s)))
    (fun a s => onValues W G.corrupt cap a s (G.simulated ρ W (a, image a.2 s) (B (a, image a.2 s))))
    (fun a s y => ok (.of a (image a.2 s)) y.1.1 y.1.2 ∧ if strong then y.1 ∉ y.2.2.1 else y.1.1 ∉ y.2.1)
    fun a s => h H E Γ G ρ cap a s _ _ n fits (hn _)
  simpa only [Engine.game, Robust.game, onValues, toValues, W, eq, pure_bind, map_pure, bind_pure_comp, Functor.map_map] using this

theorem corrupt_le {Γ : Profile} {G : Engine Γ} (fits : G.Fits) : #G.corrupt ≤ Γ.f := (card_le_card fits.corrupt).trans G.plus.2.le

theorem onPoints_of (h : ToValues) : OnPoints := by
  intro H E Γ G ρ Q L B n fits hn small W S B'
  have u := unforgeable H E Γ ρ G.corrupt Q L (G.toValues ρ W B) fits.profile (corrupt_le fits) small
  exact ⟨(h H E Γ G ρ Q false B n fits hn).trans ((add_comm _ _).trans_le (add_le_add le_rfl u.1)),
    (h H E Γ G ρ Q true B n fits hn).trans ((add_comm _ _).trans_le (add_le_add le_rfl u.2)),
    ExactSeeds.Proof.asks _ Γ.setting L Q _ (bounded _ Γ ρ G.corrupt Q _)⟩
end ExactSeeds.Robust.Proof
