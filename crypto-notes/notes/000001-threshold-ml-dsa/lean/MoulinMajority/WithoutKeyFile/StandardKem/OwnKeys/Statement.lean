import MoulinMajority.WithoutKeyFile.StandardKem.Joined
import MoulinMajority.WithoutKeyFile.AnyDepth.Statement
import MoulinMajority.StandardKem.OwnKeys.Statement
/-! # A key of ML-KEM for each committee, where only a new party needs a key file

The claims of `MoulinMajority/StandardKem/OwnKeys/Statement`, with its reading of hosts, for the game of `WithoutKeyFile.combined`. All limits of
`WithoutKeyFile/StandardKem/Joined` and `WithoutKeyFile/AnyDepth/Statement` hold. -/
open MoulinMajority.ManyKeys MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.StandardKem.OwnKeys
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinMajority.StandardKem (standard spread)
open MoulinMajority.StandardKem.OwnKeys (Counts)
open MoulinMajority.WithoutKeyFile.UniformRelay.Approved (coordinated)
open MoulinMajority.AnyDepth (own guessed)
open MoulinMajority.WithoutKeyFile.AnyDepth (fixedTerms)
open Shared.Gauss (selfTarget)
open Moulin.TwoPhase (Circuit)
variable {G : Setup} (k : Kit G) (level n : ℕ)

/-- All terms apart from the hash functions, with Y for the lattice problems at each key and ε for one key of the KEM. -/
def priced (M : ℕ) (Y ε : ℝ) : ℝ := G.maxKeys * (1.07 * Y ^ (511 / 512 : ℝ)) + kemTerm k M ε + fixedTerms k +
  if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)
/-- **Quantum adversaries**, at the circuits of `StandardKem.AtCircuits`, with no cap on depth, runs, ciphertexts or hosts. -/
def AtCircuits : Prop := ∀ (G : Setup) (k : Kit G) (level n M : ℕ), k.Ok → Clean.Sizes G M →
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply OnBytes.Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h → q + h ≤ 2 ^ 258 →
    Common.Sends Play.isOra A.shadow M → ∀ b, ∃ (S : ℕ → _) (T : ℕ → _) (U : ℕ → Party G → _),
    (∀ κ, Circuit (coordinated k n (LightSimulator.deciding G κ)) (fun _ => false) A 2 q d (2 ^ 52 * (M + 2) + 2 * h) false (S κ) ∧
      Circuit (coordinated k n (LightSimulator.solving G κ)) (fun _ => true) A 2 q d (2 ^ 52 * (M + 2) + 2 * h) b (T κ)) ∧
    (∀ m p, Circuit (layers k level n m p) (fun _ => false) A 2 q d (KemSolverCalls.own M + 2 * h) False (U m p) ∧
      ∀ i, Quantum.Same (solver k level n m p A.shadow i) (U m p i)) ∧
    ∀ Y ε : ℝ, (∀ κ < G.maxKeys, Chain.mlwe (S κ) + selfTarget (T κ) ≤ Y) → (∀ m < k.m, ∀ p, k.host p = p → standard k.K (U m p) ≤ ε) →
      (whole k level).chance (met k n A.shadow) ≤ MoulinMajority.AnyDepth.bound q d h (own M) (priced k level n M Y ε)
/-- **Classical adversaries** with h calls. -/
def AtPrograms : Prop := ∀ (G : Setup) (k : Kit G) (level n M : ℕ), k.Ok → Clean.Sizes G M → ∀ (A : CombinedAdversary G) h,
  (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 258 → Common.Sends Play.isOra A M → ∀ Y ε : ℝ,
  (∀ κ < G.maxKeys, Clean.advantage G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) ≤ Y) →
  (∀ m < k.m, ∀ p, k.host p = p → standard k.K (solver k level n m p A) ≤ ε) →
  (whole k level).chance (met k n A) ≤ priced k level n M Y ε + guessed 0 0 h (own M)
/-- Values at 2^73 messages with findings aside, for one start of key generation at each party of 2^23 committees of 25 and of 128, and for 2^39
ciphertexts and 2^30 hosts: the term for the KEM, the bound at 2^128 calls of each kind in depth 2^32 (b) with no hardness term and at the estimates of
`StandardKem.Figures`, and the bound at 2^128 classical calls (c). Last, the term for the KEM alone comes near these figures. -/
def Figures : Prop := ∀ (G : Setup) (k : Kit G),
  let b (x : ℝ) := MoulinMajority.AnyDepth.bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (own (2 ^ 73)) x
  let c (x : ℝ) := x + guessed 0 0 (2 ^ 128) (own (2 ^ 73))
  let x := priced k 0 0 (2 ^ 73)
  (Counts k (2 ^ 23 * (25 * 24)) (2 ^ 23 * 25) → (∀ ε : ℝ, 0 ≤ ε → kemTerm k (2 ^ 73) ε ≤ 15000 * 2 ^ 46 * ε + 1 / 2 ^ 84) ∧
    b (x 0 0) ≤ 1 / 2 ^ 82 ∧ b (x (1 / 2 ^ 59) (1 / 2 ^ 90)) ≤ 1 / 2 ^ 30 ∧ c (x (1 / 2 ^ 96) (1 / 2 ^ 127)) ≤ 1 / 2 ^ 67) ∧
  (Counts k (2 ^ 23 * (128 * 127)) (2 ^ 23 * 128) → (∀ ε : ℝ, 0 ≤ ε → kemTerm k (2 ^ 73) ε ≤ 2 ^ 67 * ε + 1 / 2 ^ 77) ∧
    b (x 0 0) ≤ 1.03 / 2 ^ 77 ∧ b (x (1 / 2 ^ 59) (1 / 2 ^ 90)) ≤ 1 / 2 ^ 23 ∧ c (x (1 / 2 ^ 96) (1 / 2 ^ 127)) ≤ 1 / 2 ^ 60) ∧
  (Counts k (2 ^ 39) (2 ^ 30) → (∀ ε : ℝ, 0 ≤ ε → kemTerm k (2 ^ 73) ε ≤ 2 ^ 69 * ε + 1.001 / 2 ^ 75) ∧
    b (x 0 0) ≤ 1.02 / 2 ^ 75 ∧ b (x (1 / 2 ^ 59) (1 / 2 ^ 90)) ≤ 1.01 / 2 ^ 21 ∧ c (x (1 / 2 ^ 96) (1 / 2 ^ 127)) ≤ 1.01 / 2 ^ 58) ∧
  (k.m = 2 ^ 23 * (25 * 24) → #{p | k.host p = p} = 2 ^ 23 * 25 → 0.9 / 2 ^ 30 ≤ kemTerm k (2 ^ 73) (1 / 2 ^ 90)) ∧
  (k.m = 2 ^ 23 * (128 * 127) → #{p | k.host p = p} = 2 ^ 23 * 128 → 0.99 / 2 ^ 23 ≤ kemTerm k (2 ^ 73) (1 / 2 ^ 90))
end MoulinMajority.WithoutKeyFile.StandardKem.OwnKeys
