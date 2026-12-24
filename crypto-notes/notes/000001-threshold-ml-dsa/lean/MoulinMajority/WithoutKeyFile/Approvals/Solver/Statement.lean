import MoulinMajority.WithoutKeyFile.Approvals.Statement.Given
import MoulinMajority.WithoutKeyFile.Algorithms.Statement
/-! # A named circuit for the solver of `Given`

Calls are counted and work is not, so the claim would hold for any last step, and a reader checks the method in
`Statement/Given` and the layers' text, where parsers, fits and look-ups are given by choice and a number of approved runs
is written as a list, of a length that is exponential in the message's. The limits in the header of `Algorithms/Statement`
hold here. All oracles are private random functions, which assumes a quantum-secure pseudorandom function with no term in
the bound. At 2^70 messages the counts are 2^113 own calls (up to 2^138 bytes) and 2^102 calls in the game on ML-KEM,
which pass 2^64 from 2^32 messages on. No cap bounds the messages. A routine reads no data. -/
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Finset MoulinMajority MoulinMajority.WithoutKeyFile MoulinMajority.WithoutKeyFile.Approvals Common Moulin.Proof Shared.Games
/-- For N messages, q quantum calls in depth d and h classical calls, the solver against ML-KEM for one key and one ciphertext is a
circuit with 4q quantum calls in depth 4d and 2^43 (N + 2) + 2h classical ones. It makes 2^32 (N + 2) calls in its game. -/
def GivenSolver : Prop := ∀ (G : Setup) (k : Kit G) (n : ℕ) (h : Party G), k.Ok →
  let F (A) := (toKem k n h).run ((safe k false).run ((above k (unmatched k)).run ((gate k).run (noting.run A))))
  Algorithms.IsAlgorithm (noting.comp ((gate k).comp ((above k (unmatched k)).comp ((safe k false).comp (toKem k n h))))) isOra (fun _ => false)
    F (fun _ => ((), ())) (fun _ => True) (2 ^ 43) ∧ MoulinMajority.UniformRelay.Approved.Asks isOra F (2 ^ 32)
end MoulinMajority.WithoutKeyFile.Approvals.Exact
