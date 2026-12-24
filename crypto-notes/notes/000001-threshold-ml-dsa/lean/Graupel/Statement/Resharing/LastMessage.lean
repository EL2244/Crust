import Graupel.Statement.LastMessage.Rows
import Graupel.Statement.Resharing.Claim
open Graupel.LastMessage Graupel.Reductions
/-! # Graupel across resharing: unforgeability counted at the last message

A message counts as signed only once all honest signers of one request, in a committee on the key's line, have sent their
last message on the same inputs for at least one attempt. Once they have, the message counts as signed, although no
signature need have come out. The attempt may have been rejected, and the coordinator may have reported a false value to
all signers. The specification calls a message released at a later moment, once the last round has run with the true
value (v' = v) on an accepted attempt (b = 1). Release counts at that moment.

The bound has the form of that in Unforgeable, over other reductions, which drop forgeries on finished messages, with the
factor 2 ^ 1.21 on key-only forgery. The dealer of the first sharing, the oracle model, static corruption, the caps of
2 ^ 64 blocks, 2 ^ 60 attempts and 2 ^ 32 requests to reshare, the premise E.Correct ε and the floor ε + 2 ^ (-136.6) are
those of the first claim across resharing. An evaluator that passes no block meets the premise, so no rate of signing
follows. The term outer holds a game on many ML-KEM keys and capsules, so the figures for one committee do not carry over
until that term is priced. FromCca prices it, and Reshare/Statement/Corollaries puts standard problems in place of it and
of two more terms. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
namespace LastMessage
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
/-- The adversary against the game on single attempts. Its output is dropped if signing was finished on its message. -/
def watched := (watch (rosters E C) caps).run ((toWide F C).run A)
/-- The same against the game in which one ideal signer answers for all honest parties. -/
def central := Up.Held.caller (rosters E C) caps (2 ^ 32) ((toHanded (rosters E C) (links F C) caps _).run
  ((Reductions.control (rosters E C) (links F C) caps _).run (watched F C A)))
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F C A)
/-- The same, once the blocks are fresh. -/
def freshBlocks := toInner.run (tableless F C A)
/-- The terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advantage openingLwe (LastMessage.toOpening.run (central F C A) ()) +
  advantage circular (LastMessage.toCircular.run (central F C A) ()) +
  advantage generator ((Sign.Blind.toBlocks caps engine).run (tableless F C A) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Sign.Blind.toLock caps engine).run (freshBlocks F C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65. -/
def core : ℝ := World.rom.nma65 true ((LastMessage.toForger caps engine).run (freshBlocks F C A))
end LastMessage
/-- Against a classical adversary that makes qH oracle calls and sends M messages. -/
def UnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  forge F .answered C A ≤
    bound (calls qH M) ε (outer F C .answered A) (LastMessage.machinery F C A) (2 ^ (1.21 : ℝ) * LastMessage.core F C A)
/-- Against an adversary that makes q calls in superposition in d layers and h classical calls. -/
def QuantumUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  forge F .answered C A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C .answered A) (LastMessage.machinery F C A)
    (2 ^ (1.21 : ℝ) * LastMessage.core F C A)
end Graupel.Reshare
