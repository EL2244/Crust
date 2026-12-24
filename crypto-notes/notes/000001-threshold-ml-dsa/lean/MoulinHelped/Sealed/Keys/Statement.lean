import MoulinHelped.Sealed.Statement
import MoulinHelped.Sealed.Keys.Reduction
/-! # Helped Moulin, key generation and resharing under the sealed layer: the step to the game with late names

The scheme, its budget and its goal are in `Keys/Layer`, and the reduction in `Keys/Reduction`. M counts all steps of the adversary, its
calls of the KEM among them. -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Common Common.Threshold Finset
variable {G : Setup}

/-- The moves of the reduction in the game. -/
def moves (M : ℕ) : ℕ := 2 ^ 12 * M + 2
/-- The calls of oracles by honest code and by the reduction, for M steps. -/
def own (G : Setup) (M : ℕ) : ℕ := (2 ^ 11 * G.n + 2 ^ 20) * (M + 2)
/-- A bound on the secrets of 64 bytes at each level. -/
def secrets (G : Setup) (M : ℕ) : ℕ := (G.n ^ 2 + 2 ^ 9 * G.n + 2 ^ 11) * (M + 1)
/-- The root terms: eight searches for a secret of 64 bytes, one for the secret of a ciphertext, new streams under seals, and a search for a
sum of 48 bytes. -/
def rootTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  8 * v.hideX 1 c (secrets G M / 2 ^ 512) + v.hideX 1 c (1 / 2 ^ 256) + v.freshX 1 c M (1 / 2 ^ 384) + v.hideX 1 c (1 / 2 ^ 384)
/-- The same under the root, with equal secrets, collisions, guessed coins and ciphertexts, guessed tags of 32 bytes, and verdicts guessed
before their context is closed. -/
def addedTerm (v : Gains) (G : Setup) (c M : ℕ) : ℝ :=
  8 * v.hideE 1 c (secrets G M / 2 ^ 512) + v.hideE 1 c (1 / 2 ^ 256) + v.freshE 1 c M (1 / 2 ^ 384) + v.hideE 1 c (1 / 2 ^ 384) +
    8 * secrets G M ^ 2 / 2 ^ 513 + v.collide 1 c (1 / 2 ^ 512) + 2 ^ 17 * M ^ 2 / 2 ^ 256 + M * G.n / 2 ^ 256 +
    2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 + M / 2 ^ 183
/-- The caps leave room for M steps. Those on keys and resharings stand in the goal. -/
def Room (G : Setup) (M : ℕ) : Prop := G.Ok ∧ min G.n 256 * M ≤ G.maxRuns ∧ M ≤ G.maxBatches ∧ 32 * M ≤ G.maxAttempts
/-- The chance of the reduction in the game with late names. -/
def late (W : Wire G) (A : Threshold.Adversary (layered W) Claim) : ℝ := (gameLate (KeyOnly.stock false false)).chance ((unlayer W).run A)

/-- Against a classical adversary with n calls. -/
def ToLate : Prop := ∀ (G : Setup) (W : Wire G) n M A, Room G M → M ≤ 2 ^ 64 → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Sends Threshold.Move.isOracle A M → forgery W A ≤ late W A + addedTerm (.counted n) G (own G M) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def ToLateQuantum : Prop := ∀ (G : Setup) (W : Wire G) n d h M (A : Quantum.Attacker _ (Threshold.Move (layered W)) Threshold.Move.Reply Claim),
  Room G M → M ≤ 2 ^ 64 → A.Caps Threshold.Move.isOracle 1 n d h → Sends Threshold.Move.isOracle A.shadow M → let v := Gains.quantum n d h
  Near (forgery W A.shadow) (late W A.shadow) (rootTerm v G (own G M) M) (addedTerm v G (own G M) M)
/-- The reduction makes at most one call of the game's oracles for each call of the adversary beside its own, a bounded number of other moves, and at most one test of a
verdict for each step. -/
def Counted : Prop := ∀ (G : Setup) (W : Wire G) n M (A : Threshold.Adversary (layered W) Claim), G.Ok →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  (∀ i, Law.Calls Move.isOra ((unlayer W).run A i) (n + own G M)) ∧ Sends Move.isOra ((unlayer W).run A) (moves M) ∧
    Probed.Tests ((unlayer W).run A) M
end MoulinHelped.Sealed.Keys
