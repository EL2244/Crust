import Gyre.Party.Many.Statement.Drawn
import Common.OracleGames.Statement.Rules
/-! # Seeds against quantum queries, with many records

The step from the game of the code to the game with drawn secrets, with no count of calls of the hash. The hash enters through three uses
of the game Hide, since a seed is fixed only once the seeds above it are hidden: points under a link seed, then points under a
batch seed or a hedge seed, and last points under the hedge of a signature or under the session seed of a batch that has not
disclosed. A point under a session seed names the batch and the dealer but not the size of the record, so it can meet one seed for each of 128 sizes.
The coins of identity keys need not be hidden, since each point under them holds 64 hidden bytes. Link seeds are drawn. The other terms are
collisions of secrets and of fresh bytes. -/
noncomputable section
namespace Gyre.Party.Many.Drawn
open Common Classical Finset
open Gyre.Engine (Setup)

/-- The chances that a point of the three hidden sets is named. -/
def masses (K a : ℕ) : Fin 3 → ℝ := ![K / 2 ^ 512, 2 * a / 2 ^ 512, 2 * a / 2 ^ 512 + 128 / 2 ^ 256]
/-- Under each list of keys the adversary makes at most `a` moves, and its gains in the three uses of Hide are at most `(x i, e i)`. -/
def Hides {p : Setup} (K : ℕ) (𝒜 : Adversary p) (a : ℕ) (x e : Fin 3 → ℝ) : Prop := ∀ k, Law.Calls (fun y => !(y matches .hash _)) (𝒜 k) a ∧
  Hide.ResistsBy (· matches .hash _) (𝒜 k) 1 0 (masses K a 0) (x 0) (e 0) ∧ Hide.ResistsBy (· matches .hash _) (𝒜 k) 1 0 (masses K a 1) (x 1) (e 1) ∧
  Hide.ResistsBy (· matches .hash _) (𝒜 k) 1 0 (masses K a 2) (x 2) (e 2)
/-- The root of the chance in the game of the code is at most that in the game with drawn secrets, with the sums of `e` and of `x` added. -/
def SeedsBy : Prop := ∀ (p : Setup) κ K H E Ends dec wide NG N (𝒜 : Adversary p) (a : ℕ) (x e : Fin 3 → ℝ), p.T ≤ #p.C → a < 2 ^ 64 →
  (∀ i, 0 ≤ x i ∧ 0 ≤ e i) → Hides K 𝒜 a x e →
  Near (Many.game p κ K (fun g => machine (Party.oracles κ g) H E Ends dec) wide H E NG N 𝒜) (game p κ K H E Ends dec wide NG N 𝒜)
    (x 0 + x 1 + x 2) (e 0 + e 1 + e 2 + guessed p K 0 a)
end Gyre.Party.Many.Drawn
