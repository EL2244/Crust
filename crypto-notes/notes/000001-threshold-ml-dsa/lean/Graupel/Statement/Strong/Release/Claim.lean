import Graupel.Statement.OneMore.Claim
import Graupel.Statement.Release.Claim
import Graupel.Statement.Strong.Claim
import Graupel.Statement.Strong.Release.Layers
/-! # Graupel: strong and one-more unforgeability, counted at a true release

An adversary cannot show a valid signature whose commitment hash no released attempt on the message picked, it cannot
show two valid signatures with one hash, and it cannot show more distinct valid signatures on a message than there are
released attempts on it. An attempt is released once all honest signers of its request have sent their last message for
it on the same inputs and pad inputs, with the true value (v' = v) and an accepting bit (b = 1).

The bounds are that of the claim at a true release plus the advantage against MSIS, at 7 more calls of the hash for each
signature that the reductions check. The strong bound adds the chance of two inputs of the hash of FIPS 204 with equal
first 48 bytes, as at the last message. It is n ^ 2 / 2 ^ 387 at n = 2 qH + 2 ^ 21 M + 2 ^ 66 + 14, so near
qH ^ 2 / 2 ^ 385. It leads the classical bound from about 2 ^ 131 calls and makes it void from about 2 ^ 192.5. It makes the
quantum bound void from d q ^ 2 near 2 ^ 378 and from about 2 ^ 188.5 classical calls. A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). With all advantages at zero and
ε = 2 ^ (-130.91), the one-more bound is 2 ^ (-125.8) at 2 ^ 128 oracle calls, and the strong bound 2 ^ (-125.7). Both
quantum bounds are 2 ^ (-123.8) at 2 ^ 64 calls in sequence, where D = 2 ^ 128, and the strong one is 2 ^ (-122.3) at
2 ^ 127 classical calls (computed by code/calc/graupel/lean_bounds.py; Witness/Strong/Release/FigureSpec proves some of these figures). So the bounds are
coarser than those of proofs/graupel-strong.md and proofs/graupel-quantum.md. The proof here uses that a uniform answer of the hash gives a good challenge with chance 0.035
or more, which Graupel/Filter proves.

Theorem 1 of proofs/graupel-strong.md takes a list and marks a signature by the point μ ‖ w₁ that verification
hashes, with no such term, and its form with hashes adds 2 ^ (-257) alone. Points, in this folder, has that notion
with no such term, and List bounds a list with a hash that is not excused without it. The strong game here takes one
signature and a second, and no claim derives the one-more form from it at this count.

A signature is a decoded triple, and the encoding of FIPS 204 gives each accepted triple one string
(Fips204.Main.canonical). A release does not fix which signature comes out, since corrupt signers add an unchecked part to
w and the coordinator finishes z. The count is of attempts and not of requests, so a request that names up to 56 attempts
can release as many. A released attempt need not give a signature: the tests on the norm of z and on the hints come
later, and no honest party checks the sum of the bodies that the coordinator returns. Such an attempt still excuses its
hash, and in the one-more game one signature at any commitment. No honest signer learns the bit, so none can keep this
count. The game reads v and b from the parties' ciphertexts, and Clear, in this folder, reads them in the clear at the
price of a second ε. Release.Reading ties the record's test and pad inputs to the protocol, and OwnPick in
Witness/Strong/Release ties the hash of each attempt to the log.

The dealer, one committee, the oracle model, static corruption of fewer than T parties, the model of the parties' builds,
the caps of 2 ^ 64 blocks and 2 ^ 60 attempts, the premise E.Correct ε and the floor ε + 2 ^ (-136.6) are those of
Statement/Claim. An evaluator that passes no block meets the premise, so no rate of signing follows. Circular security,
the generator, the lock's problem and ε are no standard problems, and the key-only forger sees all of t. The claims do not
cover resharing or signing by tokens.

The layers central, tableless and freshBlocks are those of Release, advCollision is that of Claim, and the other names
of reductions are those of this folder. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
open Graupel.OneMore (packed advMsis)
namespace Release.Marks
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
/-- The advantage against the PRF. -/
def advPrf : ℝ := advantage (prf F) ((toPrf F T N C).run A ())
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe (toOpening.run (central F T N C A) ())
/-- The advantage against circular security. -/
def advCircular : ℝ := advantage circular (toCircular.run (central F T N C A) ())
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((toBlocks caps engine).run (tableless F T N C A) ())
/-- The sum of the five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
  ((toLock caps engine).run (freshBlocks F T N C A)) ())
/-- The sum of the terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key on ideal draws, of which the forger
sees all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((toForger caps engine).run (freshBlocks F T N C A))
/-- The adversary of the strong game with its first signature alone, as a list. -/
def single (A : StrongAdversary F T N) : ManyAdversary F T N := fun x => (fun y => (y.1.origin, y.1.msg, [y.1.sig])) <$> A x
end Release.Marks
open Release.Marks

/-- One-more unforgeability against a classical adversary that outputs at most n signatures. -/
def OneMoreUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : ManyAdversary F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A' := packed F T N n A
  Release.Marks.forgeMore F T N C A ≤ advMsis F T N C n A + bound (calls (qH + 7 * n) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumOneMoreUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A : ManyAdversary F T N := B.shadow; let A' := packed F T N n A
  Release.Marks.forgeMore F T N C A ≤ advMsis F T N C n A + quantumBound (d * q + calls (q + (h + 7 * n)) M) ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- Strong unforgeability against a classical adversary. -/
def StronglyUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : StrongAdversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  let A' := packed F T N 1 (single F T N A); let n := calls (qH + 7) M
  Release.Marks.forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) + n ^ 2 / 2 ^ 387 + bound n ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
/-- The same in the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumStronglyUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumStrongAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : StrongAdversary F T N := B.shadow; let A' := packed F T N 1 (single F T N A); let n := calls (q + (h + 7)) M
  let D := d * q + n
  Release.Marks.forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) + D * n / 2 ^ 379 + quantumBound D ε
    (Release.Marks.advPrf F T N C A' + advCollision F T N C A') (machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Release.Marks.advForgery F T N C A')
end Graupel
