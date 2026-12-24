import Graupel.Statement.OneMore.Reductions
import Graupel.Statement.Quantum
import Graupel.Statement.Strong.Layers
open Graupel.LastMessage Graupel.OneMore Graupel.Reductions
/-! # Graupel: strong unforgeability, counted at the last message

An adversary cannot show a valid signature whose commitment hash no answered attempt on the message picked, and it
cannot show two valid signatures with one hash. The hash of an answered attempt is excused also if the attempt was
rejected or the coordinator reported false values, although no signature came out. So one request excuses up to 56
hashes, and all requests up to 2 ^ 60. The theorem of proofs/graupel-strong.md excuses the hashes of released attempts alone (v' = v and b =
1), and Strong/Release counts at that moment.

The bound is that of the claim at the last message plus the advantage against MSIS and the chance of two inputs of the
hash of FIPS 204 with equal first 48 bytes. That chance makes the classical bound void from about 2 ^ 192.5 calls. In the
quantum bound it is near d q ^ 2 / 2 ^ 378, which is 2 ^ (-58) for 2 ^ 128 calls at depth 2 ^ 64, two bits above the
other terms on calls. It is void from d q ^ 2 near 2 ^ 378, and from about 2 ^ 188.5 classical calls (Witness.LossSpec).
The bound of proofs/graupel-strong.md has no such term in the calls. The proof here uses that a uniform answer of the hash gives a good challenge
with chance 0.035 or more, which Graupel/Filter proves. The reductions add under 2 ^ 67 calls of the hash to note the
challenge that each attempt picked.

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
open Graupel.Proof.Two
namespace Marked
open Graupel.OneMore
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
section
variable (A : Adversary F T N)
/-- The adversary against the game on single attempts. -/
def watched := (marking (rosters E T N C) caps).run ((toWide F T N C).run A)
/-- The same against the game on sums over honest parties. -/
def guarded := (OneMore.guard caps (setup E T N C)).run ((toHanded (rosters E T N C) (links F T N C) caps _).run
  ((Reductions.control (rosters E T N C) (links F T N C) caps _).run (watched F T N C A)))
/-- The adversary against the game with one ideal party. -/
def central := Up.Held.caller (rosters E T N C) caps 0 (guarded F T N C A)
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F T N C A)
/-- The same, once the blocks are fresh. -/
def freshBlocks := (drop caps).run (toInner.run (tableless F T N C A))
/-- The advantage against the PRF. -/
def advPrf : ℝ := advantage (prf F) ((toPrfMarked F T N C).run A ())
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe (LastMessage.toOpening.run (central F T N C A) ())
/-- The advantage against circular security. -/
def advCircular : ℝ := advantage circular (LastMessage.toCircular.run (central F T N C A) ())
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((Sign.Blind.toBlocks caps engine).run (tableless F T N C A) ())
/-- The sum of five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
  ((Sign.Blind.toLock caps engine).run (freshBlocks F T N C A)) ())
/-- The sum of the terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advOpening F T N C A + advCircular F T N C A + advGenerator F T N C A + advLock F T N C A
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key on ideal draws, of which the forger
sees all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((OneMore.toForger caps engine).run (freshBlocks F T N C A))
end
variable (A : StrongAdversary F T N)
/-- The adversary with its first signature alone. -/
def first : Adversary F T N := fun x => (·.1) <$> A x
/-- The adversary with both signatures in one list. -/
def both : ManyAdversary F T N := fun x => (fun y => (y.1.origin, y.1.msg, [y.1.sig, y.2])) <$> A x
end Marked

/-- Against a classical adversary in the random oracle model. -/
def StronglyUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : StrongAdversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  let A' := Marked.first F T N A; let n := calls (qH + 2 ^ 66) M
  forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) + n ^ 2 / 2 ^ 387 + bound n ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')
/-- A quantum program in the interface of the strong game. -/
abbrev QuantumStrongAdversary {E : Evaluator} (F : Primitives E) (T N : ℕ) :=
  Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply (Forgery types × Sig)
/-- In the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumStronglyUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumStrongAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : StrongAdversary F T N := B.shadow; let A' := Marked.first F T N A; let n := calls (q + (h + 2 ^ 66)) M
  let D := d * q + n
  forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) + D * n / 2 ^ 379 + quantumBound D ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')
end Graupel
