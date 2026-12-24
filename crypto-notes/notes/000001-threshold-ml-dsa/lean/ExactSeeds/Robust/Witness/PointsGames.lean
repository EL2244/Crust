import ExactSeeds.Robust.Witness.PointsPlayMet
import ExactSeeds.Robust.Witness.IdealGames
/-! # The robust form on points: the game is won by a control, and a signed message loses it -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Engine
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open ExactSeeds.Witness (Verifies accepts_fixed pick pick_verifies mem_seq mem_pure mem_map pr_one pr_zero heavy)
open Controls Play

/-- The game on points is won by a forger with no bound on its work that asks nothing. -/
theorem points_won (H : Bytes → Out) (e : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (cap : ℕ) (strong : Bool) (m : Bytes) :
    (World.plain H e).Pr (G.game ρ _ cap strong fun pk => pure (m, pick H pk m)) = 1 := by
  refine pr_one fun x h => ?_
  obtain ⟨a, -, h⟩ := mem_seq h
  obtain ⟨s, hs, h⟩ := mem_seq h
  obtain ⟨r, hr, h⟩ := mem_seq h
  obtain ⟨hid, -, hr⟩ := mem_seq hr
  obtain rfl := mem_pure hr
  obtain ⟨b, hb, h⟩ := mem_seq h
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  have hs := Stock.key_short hs
  obtain rfl := mem_pure ((congrArg (fun p => b ∈ (law p).support) (accepts_fixed H _ m _)).mp hb)
  exact (mem_pure h).to_iff.2 ⟨pick_verifies H a hs.1 hs.2 m, by cases strong <;> simp [State.start]⟩
theorem onPoints_map {Γ : Profile} (G : Engine Γ) (ρ : Rule) (W : World) (cap a s) {α β : Type} (f : α → β) (B : G.Caller ρ W α) :
    G.onPoints ρ W cap a s (f <$> B) = (fun y => (f y.1, y.2)) <$> G.onPoints ρ W cap a s B := by
  simp only [Engine.onPoints, aside, serve_map, map_bind, Functor.map_map]
/-- On points, a valid signature on the signed message of the played run loses the ordinary game and wins the strong one. -/
theorem points_signed : ∃ (G : Engine four) (a₀ : Fin G.most), G.Fits ∧ G.Sized ∧ ∀ (H : Bytes → Out) (e : Rho → Mat) (ρ : Rule) (x : Choices G ρ)
    (strong : Bool) (y : Prop), y ∈ (law (G.game ρ (.plain H e) 1 strong fun pk => (fun _ => (x.msg, pick H pk x.msg)) <$> x.play _ a₀ pk)).support →
      (y ↔ strong = true) := by
  obtain ⟨G, a₀, F, S, -, -, k⟩ := play_met
  refine ⟨G, a₀, F, S, fun H e ρ x strong y h => ?_⟩
  obtain ⟨a, -, h⟩ := mem_seq h
  obtain ⟨s, hs, h⟩ := mem_seq h
  obtain ⟨r, hr, h⟩ := mem_seq h
  rw [onPoints_map] at hr
  obtain ⟨z, hz, rfl⟩ := mem_map.1 hr
  obtain ⟨-, -, sg, gv⟩ := of_leaves (k ρ x (.plain H e) a s).2 z hz
  obtain ⟨b, hb, h⟩ := mem_seq h
  replace hs : s ∈ Stock.key.support := Env.law_sample Env.closed Stock.key ▸ hs
  have hs := Stock.key_short hs
  obtain rfl := mem_pure ((congrArg (fun p => b ∈ (law p).support) (accepts_fixed H _ x.msg _)).mp hb)
  rw [(mem_pure h).to_iff, and_iff_right (pick_verifies H a hs.1 hs.2 x.msg)]
  cases strong <;> simp [sg, gv]
end ExactSeeds.Robust.Witness
