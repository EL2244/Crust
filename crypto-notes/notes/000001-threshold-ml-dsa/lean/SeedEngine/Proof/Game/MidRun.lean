import SeedEngine.Proof.Game.MidFirst
import SeedEngine.Proof.Game.MidStart
import SeedEngine.Proof.Game.MidJoin
import SeedEngine.Proof.Game.MidReply
import SeedEngine.Proof.Game.MidTest
/-! All steps, and the first state. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G}

theorem keeps (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (c : G.Call) : Keeps X M (mid X M true c m) := by
  cases c with
  | start i x priv => exact keeps_start ok hX hs x priv
  | join i n y f => exact keeps_join ok hX hs y f
  | reply i n e y => exact keeps_reply ok hX hs e y
  | verdict i n y => exact keeps_test ok hX hs y
  | _ => exact keeps_idle ok hX hs trivial

/-- The calls that test. -/
def tests : G.Call → Bool
  | .join .. | .verdict .. => true
  | _ => false

theorem Linked.mono {β : Type} {left right} {δ δ' : ℝ≥0∞} (h : Linked (β := β) X M m Γ left right δ) (e : δ ≤ δ') :
    Linked X M m Γ left right δ' := fun φ ψ a b c => (h φ ψ a b c).trans (add_le_add_right e _)

theorem links (ok : G.Ok) (hX : X.Ok M) {k : ℕ} (hk : 1 ≤ k) (hk' : ∀ c ∈ X.used, k ≤ residues (G.ring c).Λ)
    (hs : Backed X M m Γ none) (hb : ¬ Bad X m.2) (c : G.Call) :
    Linked X M m Γ (fun u => realHost X c (realOf m Γ u)) (mid X M true c m)
      ((tests c).toNat * (1 / Fintype.card G.Mac + 1 / k)) := by
  cases c with
  | start i x priv => exact (links_start ok hX hs x priv).mono zero_le'
  | join i n y f => exact (links_join ok hX hs y f).mono (by simp [tests])
  | reply i n e y => exact (links_reply ok hX hs e y).mono zero_le'
  | verdict i n y => exact (links_test ok hX hk hk' hs hb y).mono (by simp [tests])
  | _ => refine (links_idle ok hX hs ?_).mono zero_le'; trivial

end SeedEngine.Proof.Game
