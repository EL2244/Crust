import Graupel.Statement.OneMore.Reductions
import Graupel.Statement.Quantum
open Graupel.OneMore
/-! # Graupel: one-more unforgeability, counted at the last message

An adversary cannot show more distinct valid signatures on a message than there are answered attempts on it. As a game
for classical adversaries this is weaker than strong unforgeability at the last message: a win of this game gives a win
of the strong game or a collision of the hash (Control.MoreFromStrong, in Witness/Strong/MoreSpec). The bounds do not
compare in this way. The strong bound has a term n ^ 2 / 2 ^ 387, which voids it from about 2 ^ 192.5 calls and which the
bound here lacks, and no quantum program is named for that step.

An answered attempt that was rejected, or on which the coordinator reported false values, or whose response has more
than 55 hints, gives no signature and still counts, so it excuses one new signature at any commitment. One approved
request holds up to 56 attempts, so it excuses up to 56 signatures, also when none came out. The claim does not say that
each release gives one signature alone.

The bound is that of the claim at the last message plus the advantage against MSIS. The proof uses that a uniform answer
of the hash gives a good challenge with chance 0.035 or more, which Graupel/Filter proves. The adversary outputs at most
n signatures. The reductions add 7 n calls of the hash to check them, and under 2 ^ 67 to note the challenge that each
attempt picked (34 calls an attempt in each of two layers). The count calls doubles the 2 ^ 66 that it is given.

The dealer, one committee, the oracle model, static corruption of fewer than T parties, the model of the
parties' builds, the caps of 2 ^ 64 blocks and 2 ^ 60 attempts, the premise E.Correct ε and the floor ε + 2 ^ (-136.6)
are those of Statement/Claim. An evaluator that passes no block meets the premise. Then no attempt is answered, and no
rate of signing follows. The terms on the PRF, the hash, the opening key, circular security, the generator and the lock
are those of Statement/Claim over other reductions. Circular security, the generator, the lock's problem and ε are no
standard problems, and the key-only forger sees all of t. StrongCorollaries puts standard problems in place of two
terms, and Costs, in this folder, names the solvers. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold

/-- Against a classical adversary in the random oracle model. -/
def OneMoreUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : ManyAdversary F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A' := packed F T N n A
  forgeMore F T N C A ≤ advMsis F T N C n A + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- A quantum program in the interface of the one-more game. -/
abbrev QuantumManyAdversary {E : Evaluator} (F : Primitives E) (T N : ℕ) :=
  Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply Many
/-- In the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumOneMoreUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A : ManyAdversary F T N := B.shadow; let A' := packed F T N n A
  forgeMore F T N C A ≤ advMsis F T N C n A + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
end Graupel
