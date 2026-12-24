import MoulinHelped.Model.Claims
/-! # One plain bound on forgery and key recovery over ideal channels -/
open MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.Clean
open Finset Shared.Games Moulin.Proof Common
open Common (Sends)
open Shared.Gauss (selfTarget)

/-- The adversary with the simulator, seen from key number κ. -/
def inner (G : Setup) (κ : ℕ) (A : Adversary G Win) : MoulinMajority.Reduction.Inner := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run A))
/-- The sum of the advantages of the two solvers for key number κ: decision MLWE at the parameters of ML-DSA-65, and
SelfTargetMSIS. -/
def advantage (G : Setup) (κ : ℕ) (A : Adversary G Win) : ℝ :=
  Chain.mlwe ((toMLWE G.caps).run (inner G κ A)) + selfTarget ((toSelfTarget G.caps).run (inner G κ A))
/-- 2^-329 + 2^-169 for each run, plus for each key 1.07 times the advantage to the power 511/512, plus 2^-133. -/
def bound (G : Setup) (A : Adversary G Win) : ℝ :=
  G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, (1.07 * advantage G κ A ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)
/-- At most 2^23 keys, 2^64 batches, 2^64 attempts and 2^90 messages. -/
def Sizes (G : Setup) (M : ℕ) : Prop := G.maxKeys ≤ 2 ^ 23 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 64 ∧ M ≤ 2 ^ 90
/-- The bound on a win with a new μ, a key or a share, and on a win with a new message, which adds the chance e of two
messages with one μ. -/
def Wins (G : Setup) (A : Adversary G Win) (e : ℝ) : Prop :=
  (game (adversaryWins true)).chance A ≤ bound G A ∧ (game (adversaryWins false)).chance A ≤ bound G A + e
/-- The bound holds for classical adversaries with n oracle calls. -/
def AgainstClassical : Prop := ∀ (G : Setup) (M n : ℕ) (A : Adversary G Win), G.Ok → Sizes G M → n ≤ 2 ^ 258 →
  (∀ i, Law.Calls Move.isOra (A i) n) → Sends Move.isOra A M → Wins G A ((n + 1024 * (M + 2)) ^ 2 / 2 ^ 513)
/-- The bound holds for adversaries with n queries in superposition in depth d and h classical queries. -/
def AgainstQuantum : Prop := ∀ (G : Setup) (M n d h : ℕ) (A : Quantum.Attacker Unit (Move G) Move.Reply Win), G.Ok → Sizes G M →
  n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M →
  Wins G A.shadow ((Gains.quantum n d h).collide 1 (1024 * (M + 2)) (1 / 2 ^ 512))
end MoulinHelped.Clean
