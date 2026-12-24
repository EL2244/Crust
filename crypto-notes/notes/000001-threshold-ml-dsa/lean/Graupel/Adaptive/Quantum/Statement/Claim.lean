import Graupel.Adaptive.Quantum.Statement.Imitate
import Graupel.Adaptive.Quantum.Statement.Sums
import Graupel.Adaptive.Whole.Statement.Claim
import Graupel.Statement.Quantum
/-! # Graupel with a dealer: unforgeability under adaptive corruption, against calls in superposition

The claims take up Theorem 1 of proofs/adaptive-quantum-graupel.md. The adversary calls the random oracles in
superposition, the PRF on its key and input among them, also under keys that a corruption has shown. Its messages and its
corruptions are classical. Its shadow is the classical program that plays it by Born's rule, so the game of Adaptive.Game
applies to the shadow. The dealer, the limit of T - 1 corruptions, the history that a corruption shows, the caps, the
premise on the evaluator, the three counts and their limits are those of Adaptive.Whole.Statement.Claim. An evaluator that
passes no block meets the premise.

The terms are advantages of programs that run the shadow, which is no feasible program. Solvers names a quantum program
for each term and counts its calls. Two layers differ from those of the classical claim, since an answer to a call in
superposition must keep the state (Imitate and Sums in this folder). The hash F.hash and the evaluator are fixed
functions. The counts q and h do not hold their evaluations, and the term on collisions holds its own quantum search.

The bound has ε under the root and larger constants than Theorem 1 of proofs/adaptive-quantum-graupel.md. Take all advantages at zero,
ε = 2 ^ (-130.91), 2 ^ 64 moves and 2 ^ 64 classical calls. At 2 ^ 64 calls in superposition it is 2 ^ (-130.8) at depth
2 ^ 40 and 2 ^ (-121.3) at depth 2 ^ 64, where the bound there is 2 ^ (-122.8) and the static claim has 2 ^ (-123.8)
beside its term on the PRF. At 2 ^ 128 calls it is 2 ^ (-81.4) and 2 ^ (-57.4) at these depths, against 2 ^ (-82.8) and
2 ^ (-58.8). It says nothing from D = 2 ^ 248.4 on, and the bound there from 2 ^ 250.9 on. It is never under
ε + 2 ^ (-136.6) (all computed; Witness.Spec has proved figures). For a classical adversary the classical claim is sharper. A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth).

The count at a release reads v and b from ciphertexts. AfterClaim has the count in the clear and the bounds after an altered
dealer, Seeded those for a dealer on seeds, and StrongClaim the strong forms. Not covered: the reference dealer's seed, a PRF
that is no random oracle, corruptions or messages in superposition, key generation and resharing. The claims end at key-only
forgery with all of t shown, and Solvers takes them to MLWE and SelfTargetMSIS. No claim ends at chosen-message forgery of
the stock scheme. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common Common.Threshold Graupel.Falls Real
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- A quantum program in the interface of the adaptive game. -/
abbrev QuantumAdversary := Quantum.Attacker (Falls.Given E) (Move (scheme F T N)) Move.Reply (Forgery types)
namespace Steady
/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central (A : Adversary F T N) : Signer.Caller :=
  (Sums.Steady.toSign E T).run ((Wide.Steady.imitate F T N).run ((front F T N).run A))
/-- The bound of Graupel.quantumBound, with D / 2 ^ 251 in place of D / 2 ^ 316 in the outer root. This term pays for a
search for the key of a pair of honest parties and for a key of the gate, which have 32 bytes each. -/
def bound (D ε outer machinery core : ℝ) : ℝ :=
  let Z := (√(machinery + rejection core) + √(D / 2 ^ 252)) ^ 2
  outer + (√(ε + 2 ^ (-193 : ℝ) + (1.048 * Z) ^ (4095 / 4096 : ℝ)) + √(D / 2 ^ 251) + D / 2 ^ 250) ^ 2
/-- The bound for the count that rel chooses. D is the product of depth and calls in superposition, plus the count of the
classical claim. -/
def limit (A : Adversary F T N) (rel : Bool) (ε : ℝ) (q d h M : ℕ) : ℝ :=
  bound (d * q + calls (q + h) M) ε (advCollision F T N A) (Signer.machinery rel (central F T N A))
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * Signer.advForgery rel (central F T N A))
/-- One statement for all evaluators, committees and quantum adversaries that make q calls in superposition in d layers,
h classical oracle calls and M other moves. -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), QuantumAdversary F T N → ℝ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N B ε q d h M, 1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
    (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → p E F T N B ε q d h M
end Steady
/-- A forgery counts on a message that is not opened, as in Unforgeable. -/
def QuantumUnforgeable : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forge F T N .opened B.shadow ≤ Steady.limit F T N B.shadow false ε q d h M
/-- A forgery counts as in UnforgeableAtLastMessage. The terms are those of the count at a release. -/
def QuantumUnforgeableAtLastMessage : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forge F T N .answered B.shadow ≤ Steady.limit F T N B.shadow true ε q d h M
/-- A forgery counts as in UnforgeableAtRelease. -/
def QuantumUnforgeableAtRelease : Prop := Steady.Always fun _ F T N B ε q d h M =>
  forgeUnreleased F T N B.shadow ≤ Steady.limit F T N B.shadow true ε q d h M
end Graupel.Adaptive
