import Rep3.Spec.Streams
import Rep3.Spec.StreamLengths
/-!
# How much of the streams `D'` reads

The statements hold for every adversary, hence for those in the adaptive bounds, which are sums of static ones.
The proofs are in `Rep3/EndToEnd/StreamBudget.lean`.
-/
namespace Faest.Rep3.E2E

/-- Under the weight `w`, the stream of key generation costs at most `c₀`, and that of a batch at most `c` for each session. -/
def Scenario.Priced (D : Scenario) (M : Simulation D.C) (w : Nat → Nat) (c₀ c : Nat) : Prop :=
  w (M.length .keyGen) ≤ c₀ ∧ ∀ b nonce, 1 ≤ b.size → b.size ≤ D.qp → w (M.length (.presign b nonce)) ≤ c * b.size

def StreamBudget : Prop := ∀ (D : Scenario) M w c₀ c strong, D.Priced M w c₀ c →
  (∀ A, (D.distinguisher M strong A).Spends w (c₀ + c * D.qp)) ∧ (∀ A, (D.quantumDistinguisher M strong A).Spends w (c₀ + c * D.qp)) ∧
  ∀ A, (D.oracleDistinguisher M strong A).Spends w (c₀ + c * D.qp)

/-- With short streams and `η = 2^-11`, the first term of each bound is at most an advantage against AES as a permutation. -/
def SlackSuffices : Prop := ∀ (D : Scenario) M c₀ c strong, InjectiveBelow (2 ^ 64) D.counter →
  D.Priced M squared c₀ c ∧ c₀ + c * D.qp ≤ 2 ^ 116 ∨ D.Priced M blocks c₀ c ∧ c₀ + c * D.qp ≤ 2 ^ 58 →
  (∀ A, let D' := D.distinguisher M strong A; advCtr D.counter (1 / 2 ^ 11) D' ≤ advPerm D.counter D') ∧
  (∀ A, let D' := D.quantumDistinguisher M strong A; quantumAdvCtr D.H D.counter (1 / 2 ^ 11) D' ≤ quantumAdvPerm D.H D.counter D') ∧
  ∀ A, let D' := D.oracleDistinguisher M strong A; advCtr D.counter (1 / 2 ^ 11) D' ≤ advPerm D.counter D'

/-- The lengths of `StreamsAreShort` meet the hypothesis for up to `2^32` sessions, in batches of any size. -/
def OurStreamsArePriced : Prop := ∀ (D : Scenario) (M : Simulation D.C) s (masked : Job → Bool), D.qp ≤ 2 ^ 32 →
  (∀ job, M.length job = streamBits s (masked job) job) → D.Priced M blocks (2 ^ 19) (2 ^ 25) ∧ 2 ^ 19 + 2 ^ 25 * D.qp ≤ 2 ^ 58

end Faest.Rep3.E2E
