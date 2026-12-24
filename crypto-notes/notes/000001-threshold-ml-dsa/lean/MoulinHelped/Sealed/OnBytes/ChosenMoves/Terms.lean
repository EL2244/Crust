import MoulinHelped.Sealed.OnBytes.Claims
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Reduction
/-! # Helped Moulin, key runs under the sealed layer, on bytes: the terms

The scheme, its budget and its goal are in `ChosenMoves/Process`, and the reduction in `ChosenMoves/Reduction`. M counts all steps of the adversary. Its
calls of the ideal KEM are among them, and from `RealKem/Layer` on it runs the KEM at no counted cost. The term for collisions of hashes covers the hashes of committees too, of which 62 bytes count, so it is taken on 496 bits. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Common Common.Threshold Finset
variable {G : Setup}

/-- The moves of the reduction in the game. -/
def moves (M : ℕ) : ℕ := 2 ^ 12 * M + 2
/-- The calls of oracles by honest code and by the reduction, for M steps. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 11 * G.n + 2 ^ 20) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 12) * (M + 1)
/-- The root terms: nine searches for a secret of 64 bytes, one for the secret of a ciphertext, new streams under seals, and a search for a
sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  9 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.hideX 1 c (1 / 2 ^ 256) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions, guessed coins and ciphertexts, guessed tags of 32 bytes, and verdicts guessed
before their context is closed. -/
def addedTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  9 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.hideE 1 c (1 / 2 ^ 256) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    9 * secrets G M ^ 2 / 2 ^ 513 + v.collide 1 c (1 / 2 ^ 496) + 2 ^ 17 * M ^ 2 / 2 ^ 256 + M * G.n / 2 ^ 256 +
    2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 + M / 2 ^ 183
/-- The caps leave room for M steps. Those on keys and resharings stand in the goal. -/
def Room (G : Setup) (M : ℕ) : Prop := G.Ok ∧ min G.n 256 * M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ 32 * M ≤ G.maxAttempts
/-- The chance of the reduction in the game with late names. -/
def late (W : Wire G) (A : Threshold.Adversary (layered W) Claim) : ℝ := (gameLate (KeyOnly.stock false false)).chance ((unlayer W).run A)

/-- The reduction makes at most one call of the game's oracles for each call of the adversary beside its own, a bounded number of other moves, and at most one test of a
verdict for each step. -/
def Counted : Prop := ∀ (G : Setup) (W : Wire G) n M (A : Threshold.Adversary (layered W) Claim), G.Ok →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((unlayer W).run A i) (n + own G M)) ∧ Sends Move.isOra ((unlayer W).run A) (moves M) ∧
    Probed.Tests ((unlayer W).run A) M
end MoulinHelped.Sealed.OnBytes.ChosenMoves
