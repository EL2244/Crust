import Mathlib
noncomputable section
namespace Moulin.Base
open Classical Finset

/-- The parties `0, .., n - 1` with their committee `home` and evaluation point, the corrupt set `C`, the threshold `t` of
each committee, and the caps of the game. A person who sits on two committees is two parties. -/
structure _root_.Moulin.Engine.Setup where (n R B N L : ℕ) (C : Finset (Fin n)) (home point : Fin n → ℕ) (t : ℕ → ℕ)
/-- The parties of committee `ρ`. -/
def _root_.Moulin.Engine.Setup.on (G : Engine.Setup) (ρ : ℕ) : Finset (Fin G.n) := {j | G.home j = ρ}
/-- Points lie in `[1, 128]` and rise within a committee. Each committee has a threshold from 2 to 128, fewer corrupt parties than its threshold, and either no
party or at least as many parties as its threshold. -/
def _root_.Moulin.Engine.Setup.Ok (G : Engine.Setup) : Prop := (∀ j, 1 ≤ G.point j ∧ G.point j ≤ 128) ∧ ∀ ρ, StrictMonoOn G.point (G.on ρ) ∧
  2 ≤ G.t ρ ∧ G.t ρ ≤ 128 ∧ #(G.on ρ ∩ G.C) < G.t ρ ∧ (G.on ρ = ∅ ∨ G.t ρ ≤ #(G.on ρ))
variable {G : Engine.Setup}
/-- A party, by its number. -/
abbrev _root_.Moulin.Engine.Party (G : Engine.Setup) := Fin G.n
/-- The honest parties of a set, least first. The head is `i₀`. -/
def _root_.Moulin.Engine.honest (P : Finset (Engine.Party G)) : List (Engine.Party G) := (P \ G.C).sort (· ≤ ·)

end Moulin.Base
