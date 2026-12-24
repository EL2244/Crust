import SeedEngine.Proof.Game.MidInv
/-! The first state of the middle game. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

def Ghost.first : Ghost G := ⟨fun _ _ => none, fun _ _ _ _ => none⟩

theorem Inv.first (ω : Omega G) : Inv X M (Sim₀, Vault.first ω, Tape.first) Ghost.first none where
  base := ⟨fun c => c, Tape.fit_first, fun c => c, ⟨rfl, rfl⟩, rfl, fun _ _ e => (nomatch e), fun _ _ _ _ _ e => (nomatch e),
    fun _ _ _ _ e => (nomatch e), fun _ _ _ _ e => (nomatch e)⟩
  run _ _ _ e := nomatch e
  idle _ _ _ := ⟨rfl, rfl, rfl, fun e => nomatch e⟩
  name _ _ e := nomatch e
  blank _ _ := ⟨rfl, fun _ => rfl, rfl, rfl⟩
  sent _ _ _ := ⟨fun e => (nomatch e), fun ⟨_, _, e, _⟩ => nomatch e⟩
  told _ _ := ⟨fun e => (nomatch e), fun ⟨_, _, e, _⟩ => nomatch e⟩
  made _ e := nomatch e
  holds _ _ := by
    split_ifs with c
    exacts [c.elim, rfl]

end SeedEngine.Proof.Game
