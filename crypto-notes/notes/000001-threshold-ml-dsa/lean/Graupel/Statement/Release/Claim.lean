import Graupel.Statement.Quantum
import Graupel.Statement.Release.Layers
open Graupel.Reductions
/-! # Graupel: unforgeability counted at a true release

A message counts as signed only once all honest signers of one request have sent their last message for one attempt on
the same inputs and the same pad inputs, with the true value (v' = v) and an accepting bit (b = 1). Section 1 of proofs/graupel.md counts in this way, with v
and b read in the clear, and Release.Clear counts at least as late, at one more ε. The count is later
than those at the first online round and at the last message, so a forgery also counts after a rejected attempt and after
a false report of the coordinator. Up to the bound, sessions that fail in these ways give no signature on a
message with no released attempt.

The bound has the form of that at the last message, with the same factor 2 ^ 1.21 on key-only forgery and the same forger,
which rejects attempts in advance (see LastMessage.Spare). The dealer, the oracle model, static corruption of fewer than
T parties, the model of the parties' builds, the caps of 2 ^ 64 blocks and 2 ^ 60 attempts, the premise E.Correct ε and
the floor ε + 2 ^ (-136.6) are those of Claim. An evaluator that passes no block meets the premise, so no rate of signing
follows. Strong/Release, Resharing/Release, Turns/Request/Statement/Release, Turns/Crew/Statement/Pass and
Turns/Whole/Statement/Pass have other forms at this count, and the tie
Refine/Graupel carries the classical bound to the crate's calls. A released attempt need not give a signature. The tests on the norm of z and on the hints come later, and an accepted attempt fails
them with chance about 0.2%, 0.5%, 2% and 13.5% at 3, 17, 67 and 128 signers (sampled, specs/graupel.md). No party checks the sum of the
bodies, so a coordinator alone can open a lock on a challenge that gives no valid signature. The message counts as signed
in each case. The figures of Witness.LossSpec and Witness.BoundSpec for the last message carry over. The bound is coarser
than that of Theorem 1 in proofs/graupel.md, with 2 ^ (-125.8) against 2 ^ (-127.7) at 2 ^ 128 oracle calls and all advantages at zero. The
quantum bound gives 2 ^ (-123.8) at D = 2 ^ 128, which is 2 ^ 64 calls in sequence (computed by code/calc/graupel/lean_bounds.py). -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
namespace Release
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)

/-- The adversary against the game in which one ideal party answers for all honest parties. -/
def central := (toSign (rosters E T N C) caps 0 _).run ((toHeld (rosters E T N C) _).run
  ((toHanded (rosters E T N C) (links F T N C) caps _).run
    ((Reductions.control (rosters E T N C) (links F T N C) caps _).run ((toWide F T N C).run A))))
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F T N C A)
/-- The same, once the blocks are fresh. -/
def freshBlocks := toInner.run (tableless F T N C A)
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
def advForgery : ℝ := World.rom.nma65 true ((LastMessage.toForger caps engine).run (freshBlocks F T N C A))
end Release

/-- Against a classical adversary in the random oracle model. -/
def UnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Adversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  Release.forge F T N C A ≤ bound (calls qH M) ε (Release.advPrf F T N C A + advCollision F T N C A)
    (Release.machinery F T N C A) (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A)
/-- In the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableAtRelease : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  Release.forge F T N C A ≤ quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A + advCollision F T N C A)
    (Release.machinery F T N C A) (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A)
end Graupel
