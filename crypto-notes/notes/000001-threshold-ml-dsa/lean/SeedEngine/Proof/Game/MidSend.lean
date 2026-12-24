import SeedEngine.Proof.Game.MidRoundLaw
import SeedEngine.Proof.Game.MidClose
/-! A pending run sends. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem keeps_send (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) : Keeps X M (sendRight X M m i n h T) := fun r hr hb => by
  by_cases hc : h.v.len < h.P.last ∧ i ∈ h.P.preparers
  · exact ⟨_, inv_round ok hX hs hh hT hc.1 hc.2 r hr hb⟩
  · exact ⟨_, inv_close ok hX hs hh hT hc r hr hb⟩

theorem links_send (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) {y : G.Entry} (hy : h.entry (h.sent + 1) = some y) :
    Linked X M m Γ (sendLeft X m Γ i n h y) (sendRight X M m i n h T) 0 := by
  by_cases hc : h.v.len < h.P.last ∧ i ∈ h.P.preparers
  · exact links_round ok hX hs hh hT hc.1 hc.2 hy
  · exact links_close ok hX hs hh hT hc hy

end SeedEngine.Proof.Game
