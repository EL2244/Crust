import SeedEngine.Proof.Game.MidSend
import SeedEngine.Proof.Game.MidJoinStep
/-! The test of Join. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem keeps_join (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (y : G.Mac) (f : G.Read → G.Entry) :
    Keeps X M (mid X M true (.join i n y f) m) := keeps_join_of (keeps_send ok hX) hs y f

theorem links_join (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ none) (y : G.Mac) (f : G.Read → G.Entry) :
    Linked X M m Γ (fun u => realHost X (.join i n y f) (realOf m Γ u)) (mid X M true (.join i n y f) m)
      (1 / Fintype.card G.Mac) := links_join_of (fun a b c d => links_send ok hX a b c d) hs y f

end SeedEngine.Proof.Game
