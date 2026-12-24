import Graupel.Adaptive.Whole.Statement.Rows
import Graupel.Resets.Statement.Front
import Graupel.Resets.Statement.Imitate
import Graupel.Resets.Statement.Outer
/-! # Graupel with a dealer: unforgeability under copies, restarts and chosen strings

A trusted dealer makes the key, and fewer than T parties are corrupt from the start. The adversary starts processes of
honest parties on strings of its choice and copies them at any time (Game). It loses unless each list of coin commitments
that all honest signers kept has one good signer. The claims are in the random oracle model, for classical adversaries.
The bound is that of the static claims, with the same terms and no new one, over other reductions. The count n reads
2 ^ 22 for each move that is no oracle call, where the static count reads 2 ^ 21. The guess of a gate key, equal openers
and equal commitments lie in the term n / 2 ^ 255 inside the power. The caps of 2 ^ 64 blocks and 2 ^ 60 attempts count
distinct steps. The premise E.Correct ε, the model of the parties' builds and the floor ε + 2 ^ (-136.6) are those of the
static claims. An evaluator that passes no block meets the premise, so no rate of signing follows. Costs says what the
reductions ask of their problems, and which work of theirs no claim counts.

Corollaries puts standard problems in place of two terms and takes a dealer on seeds. Clear reads v and b in the clear, at
2 ε, and Keys takes a dealer whose output is altered. No claim covers an adversary that breaks the budget but keeps the two
facts (B1) and (B2) that proofs/resets-graupel.md reads from it. A plain case is a process that is restored from a point after the step on the
bodies and goes on with other, unused attempts. If this happens to the only honest signer, or to all signers at once, the
claims here say nothing, while the proof there still holds.

The bound of Theorem 1 in that file is finer. With all advantages at zero, 2 ^ 128 oracle calls and 2 ^ 64 other moves it is 2 ^ (-127.7),
against 2 ^ (-125.8) here (Witness.BoundSpec). A move weighs 2 ^ 21 oracle calls here and one there, and the caps do
not bound the moves that copies answer. So at 2 ^ 128 moves the bound here is near 2 ^ (-105) (computed), and it says
nothing at 2 ^ 233 moves. The claims do not cover quantum adversaries, adaptive corruption, the protocol of key
generation, resharing, signing by tokens or in turns, and the strong and one-more forms.

A reader may take the layers from the adversary down. toPrf and toCollision are in Outer, front in Front, the rules on
single attempts in Requests, and imitate in Imitate. The layers below are those of the adaptive claims: toSign in
Adaptive.Whole.Statement.Sums, and the ideal signer with its solvers in Signer and Rows there. Solvers composes each
reduction into one layer. -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Graupel.Falls
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary E)

/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central : Signer.Caller := (Sums.toSign E T).run ((Wide.imitate F T N C).run ((front F T N C).run A))
/-- The advantage against the PRF of the reduction that plays the game with the count k. -/
def advPrf (k : Count) : ℝ := advantage (prf F) ((toPrf F T N C k).run A ())
/-- The chance that the reduction finds a collision of the hash. -/
def advCollision : ℝ := collision F ((toCollision F T N C).run A ())
/-- A makes at most qH oracle calls and at most M other moves. -/
def Bounded (qH M : ℕ) : Prop := ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- The count n that the bound's term on oracle calls reads. It is a figure of the proof. -/
def calls (qH M : ℕ) : ℝ := 2 * qH + 2 ^ 22 * M + 2 ^ 66
/-- The solvers below the ideal signer list the opened messages for the first count, and the released ones for the others. -/
def Count.late : Count → Bool | opened => false | _ => true
/-- The bound for the count k, with the static factor on key-only forgery: 1 at the opening, and 2 ^ 1.21 later. -/
def limit (k : Count) (ε : ℝ) (qH M : ℕ) : ℝ :=
  bound (calls qH M) ε (advPrf F T N C A k + advCollision F T N C A) (Signer.machinery k.late (central F T N C A))
    ((if k.late then 2 ^ (1.21 : ℝ) else 1) * Signer.advForgery k.late (central F T N C A))
/-- Within the budget of one good signer for each joined list, the chance of a forgery has the static bound, at the
opening, at the last message and at a true release. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary E)
  (qH M : ℕ) (k : Count), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded A qH M →
  forge F T N C k A ≤ limit F T N C A k ε qH M
end Graupel.Resets
