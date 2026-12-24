import MoulinHelped.StandardKem.Joined
import MoulinHelped.AnyDepth.Statement
/-! # A key of ML-KEM for each committee

A host of the model is one key of ML-KEM with its process and disk, and it may serve a party in each of several committees. The specification gives
each party a new key for each committee. A machine then counts as one host for each committee, and the cap of 2^20 hosts in `StandardKem/Joined`
caps the honest parties of all committees. Here the step to the usual IND-CCA game starts from `AnyDepth.Main.combined`, which caps neither
ciphertexts nor hosts.

*The price.* For 2^23 committees in which each party starts key generation once, the factor m H on the advantage at one key is 2^59.9 among 25 parties
and 2^67 among 128. Each further start adds ciphertexts, a count that no party keeps, and each resharing adds a committee. At 2^39 ciphertexts and
2^30 hosts the factor is 2^69. At the estimates of `StandardKem/Joined` the quantum bound is near 2^-30, 2^-23 and 2^-21, void from about 2^158, 2^151
and 2^149 calls on. Lattice attacks on ML-DSA-65 still lead these searches, with 2^-17 for quantum and 2^-34 for classical calls as there.

*What these figures leave out* is listed there, and the terms on the KEM grow with m H. Among 25 and among 128 parties, lattice attacks on ML-KEM-1024
give 2^-55 and 2^-48 against classical calls, the classical form of the published term for failures gives 2^-4 and more than 1 with no hash call, the
walk of the solver's last step gives 2^-35 and 2^-28, and the price by length gives 2^-12 and 2^-5. The simulator at which `AtPrograms` reads Y draws about
2^81 and 2^86 values for each session, for all pairs of parties. That of `AtCircuits` draws for the parties of a session. All limits of
`StandardKem/Joined` and `AnyDepth/Statement` hold. -/
open MoulinHelped.ManyKeys MoulinHelped.OnBytes
noncomputable section
namespace MoulinHelped.StandardKem.OwnKeys
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Reduction
open MoulinHelped.UniformRelay.Approved (coordinated)
open MoulinMajority.AnyDepth (own guessed)
open MoulinHelped.AnyDepth (fixedTerms)
open Shared.Gauss (selfTarget)
open Moulin.TwoPhase (Circuit)
variable {G : Setup} (k : Kit G) (level n : ℕ)

/-- At most 2^64 runs, 2^23 keys, m ciphertexts and H hosts, and three chances of the KEM. -/
def Counts (m H : ℕ) : Prop := G.maxRuns ≤ 2 ^ 64 ∧ G.maxKeys ≤ 2 ^ 23 ∧ k.m ≤ m ∧ #{p | k.host p = p} ≤ H ∧
  k.K.fail ≤ 1 / 2 ^ 174 ∧ k.K.clash ≤ 1 / 2 ^ 255 ∧ spread k.K ≤ 1 / 2 ^ 255
/-- All terms apart from the hash functions, with Y for the lattice problems at each key and ε for one key of the KEM. -/
def priced (M : ℕ) (Y ε : ℝ) : ℝ := G.maxKeys * (1.07 * Y ^ (511 / 512 : ℝ)) + kemTerm k M ε + fixedTerms k +
  if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)
/-- **Quantum adversaries**, at the circuits of `StandardKem.AtCircuits`, with no cap on depth, runs, ciphertexts or hosts. -/
def AtCircuits : Prop := ∀ (G : Setup) (k : Kit G) (level n M : ℕ), k.Ok → Clean.Sizes G M →
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Play G) Play.Reply OnBytes.Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h → q + h ≤ 2 ^ 258 →
    Common.Sends Play.isOra A.shadow M → ∀ b, ∃ (S : ℕ → _) (T : ℕ → _) (U : ℕ → Party G → _),
    (∀ κ, Circuit (coordinated k n (LightSimulator.deciding G κ)) (fun _ => false) A 2 q d (2 ^ 52 * (M + 2) + 2 * h) false (S κ) ∧
      Circuit (coordinated k n (LightSimulator.solving G κ)) (fun _ => true) A 2 q d (2 ^ 52 * (M + 2) + 2 * h) b (T κ)) ∧
    (∀ m p, Circuit (layers k level n m p) (fun _ => false) A 2 q d (2 ^ 47 * (M + 2) + 2 * h) False (U m p) ∧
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
/-- For each shape that the model allows, 2^23 committees of N parties with threshold T, f of them corrupt and each party with a key of its own,
meet the premises on the setup and the counts, with no resharing. The KEM of the proof is a stand-in that hides nothing. -/
def Met : Prop := ∀ N T f, 1 ≤ f → f < T → T ≤ N → 2 * f < N → N ≤ 128 → ∃ (G : Setup) (k : Kit G), k.Ok ∧ Clean.Sizes G (2 ^ 73) ∧ (∀ j, k.host j = j) ∧
  (∀ ρ < 2 ^ 23, G.threshold ρ = T ∧ #(G.members ρ) = N ∧ #(G.members ρ ∩ G.corrupt) = f) ∧ G.maxKeys = 2 ^ 23 ∧
  G.maxRuns = 2 ^ 64 ∧ G.maxBatches = 2 ^ 64 ∧ G.maxAttempts = 2 ^ 64 ∧ G.maxReshares = 0 ∧
  k.m = 2 ^ 23 * (N * (N - 1)) ∧ #{p | k.host p = p} = 2 ^ 23 * N ∧ Counts k (2 ^ 23 * (N * (N - 1))) (2 ^ 23 * N)
end MoulinHelped.StandardKem.OwnKeys
