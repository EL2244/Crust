import Shamir.Spec.QuantumComposition
import Shamir.Spec.Menus
import Rep3.Spec.Streams
/-!
# How much of the streams D' reads

This follows Rep3/Spec/StreamBudget.lean. The proofs are in Shamir/EndToEnd/StreamBudget.lean.
-/
namespace Faest.Shamir.E2E
open Rep3.E2E (advCtr advPerm quantumAdvCtr quantumAdvPerm InjectiveBelow squared)

/-- Under the weight w, a stream of key generation costs at most c₀, and one of a batch at most c for each session. -/
def Scenario.Priced (D : Scenario) (w : Nat → Nat) (c₀ c : Nat) : Prop :=
  w (D.length .keyGen) ≤ c₀ ∧ ∀ b nonce, b.proper → b.size ≤ D.qp → w (D.length (.presign b nonce)) ≤ c * b.size

/-- The number of streams of an instance that no corrupt member holds. -/
def Scenario.hiddenStreams (D : Scenario) : Nat := D.ids.countP (hidden D.corrupted)

def StreamBudget : Prop := ∀ (D : Scenario) w c₀ c strong, D.Standard → D.Priced w c₀ c →
  (∀ A, (D.distinguisher strong A).Spends w ((c₀ + c * D.qp) * D.hiddenStreams)) ∧
  ∀ A, (D.quantumDistinguisher strong A).Spends w ((c₀ + c * D.qp) * D.hiddenStreams)

/-- A committee has n (2n - 1) streams, and with seeded double sharings one more for each set of n - d members. -/
def StreamCount : Prop := ∀ n (G : Committee n), G.ids.length = n * (2 * n - 1) + (if G.seeded then G.quorums.length else 0) ∧
  (G.seeded = false → n ≤ 63 → G.ids.length < 2 ^ 13) ∧ (n ≤ 21 → G.ids.length < 2 ^ 19)

/-- With short streams and η = 2^-11, the first term of each bound is at most an advantage against AES as a permutation. -/
def SlackSuffices : Prop := ∀ (D : Scenario) c₀ c strong, D.Standard → InjectiveBelow (2 ^ 64) D.counter →
  D.Priced squared c₀ c → (c₀ + c * D.qp) * D.hiddenStreams ≤ 2 ^ 116 →
  (∀ A, let D' := D.distinguisher strong A; advCtr D.counter (1 / 2 ^ 11) D' ≤ advPerm D.counter D') ∧
  ∀ A, let D' := D.quantumDistinguisher strong A; quantumAdvCtr D.H D.counter (1 / 2 ^ 11) D' ≤ quantumAdvPerm D.H D.counter D'

/-- The deployments of DeploymentExists meet the hypothesis for up to 2^32 sessions, with dealt double sharings or at most 21 members. -/
def OurStreamsArePriced : Prop := ∀ (D : Scenario) s T sk n t f records (e : D.G = ⟨faest s T sk, n, t, f, records⟩) scheme seeded via parts,
  D.length = streamBits s → D.qp ≤ 2 ^ 32 → n ≤ (if seeded then 21 else 63) →
  let R := D.running (ourMenu D e scheme seeded via parts)
  R.Priced squared (2 ^ 50) (2 ^ 61) ∧ (2 ^ 50 + 2 ^ 61 * R.qp) * R.hiddenStreams ≤ 2 ^ 116

end Faest.Shamir.E2E
