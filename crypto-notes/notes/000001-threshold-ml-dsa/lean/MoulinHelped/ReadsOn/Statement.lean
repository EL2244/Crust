import MoulinHelped.Statement
import Fips204.ReadsOn.Statement
/-! # Helped Moulin where SampleInBall reads on

The bounds hold for every game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace MoulinHelped.ReadsOn
open Common _root_.ReadsOn MoulinMajority
open Moulin.Proof.Box (Ora)

/-- The place of H among the game's oracles. -/
def hash : HashAt Ora.law := ⟨(· matches .h _), fun | .h _, o => o | _, _ => 0, fun | .h _, _ => PMF.map_id _ | .a _, e | .tie .., e => nomatch e⟩
/-- The step, for classical and quantum adversaries with M moves. The game makes at most 1,024 calls for each move. -/
def Step : Prop := ∀ (G : Setup) (A : Adversary G Win) (v : Gains) (M : ℕ), v.Bounds Move.isOra A → Sends Move.isOra A M →
  WithinGames (game (KeyOnly.stock false false)) hash Move.isOra A (forgery G A + max 0 (v.search 1 (1024 * (M + 2)) (1 / 2 ^ 425)))
/-- The bound of `MoulinHelped.Unforgeable`. -/
def Lead : Prop := ∀ G A n M, Classical G A n M → WithinGames (game (KeyOnly.stock false false)) hash Move.isOra A
  (loss G (fun κ => World.rom.nma65 true (forger G κ A) + fixedPoint n M) + collision n M + (n + 1024 * (M + 2) : ℕ) / 2 ^ 425)
/-- The bound of `MoulinHelped.UnforgeableQuantum`. -/
def Quantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply Win) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  WithinGames (game (KeyOnly.stock false false)) hash Move.isOra A.shadow
    (loss G (fun κ => World.rom.nma65 true (forger G κ A.shadow) + v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512)) +
      v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) + v.search 1 (1024 * (M + 2)) (1 / 2 ^ 425))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ y o, o ∈ hash.short (.h y) ↔ o ∈ Fips204.LongBall.short
end MoulinHelped.ReadsOn
