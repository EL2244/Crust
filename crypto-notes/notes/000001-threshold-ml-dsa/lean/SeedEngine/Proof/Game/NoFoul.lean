import SeedEngine.Proof.Game.MidRun
/-! Off clashes the simulator keeps the rules of the helper. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

theorem clash_mid {m : Mid G} (hb : m.2.2.bad) (c : G.Call) : ∀ r ∈ (mid X M true c m).support, r.2.2.2.bad := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact clash_inner hb _ y hy

theorem noFoul (ok : G.Ok) (hX : X.Ok M) {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    ∀ r ∈ (runMid X M true A).support, ¬ r.2.2.2.bad → ¬ r.2.2.1.foul := by
  intro r hr hb
  obtain ⟨ω, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  have := lawWith_inv (h := mid X M true) (Inv := fun m => ¬ m.2.2.bad → ∃ Γ, Inv X M m Γ none)
    (fun c m hm r hr hb => by
      obtain ⟨Γ, hs⟩ := hm fun h => hb (clash_mid h c r hr)
      exact keeps ok hX hs c r hr hb) A (fun _ => ⟨_, Inv.first ω⟩) r hr hb
  obtain ⟨Γ, hs⟩ := this
  exact hs.base.fair

end SeedEngine.Proof.Game
