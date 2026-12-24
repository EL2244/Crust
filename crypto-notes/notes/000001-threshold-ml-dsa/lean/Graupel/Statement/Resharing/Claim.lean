import Graupel.Statement.Quantum
import Graupel.Statement.Resharing.Thin
open Graupel.Reductions
/-! # Graupel across resharing: the claims of unforgeability

The oracle model, the dealer of the first sharing, the premise on the evaluator and the floor of the bound are those of
the claim on signing, and no rate of signing follows. The caps and the moment at which a message counts as signed are
in Game. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment) (A : Adversary F)

/-! ## The reductions
Each is a chain of layers around the adversary, which it runs once. Those below central are the layers of the claim on
signing. -/
/-- The adversary against the game in which one ideal signer answers for all honest parties. The layers answer lists for
at most 2 ^ 32 runs of resharing. -/
def central := Up.Held.caller (rosters E C) caps (2 ^ 32) ((toHanded (rosters E C) (links F C) caps _).run
  ((Reductions.control (rosters E C) (links F C) caps _).run ((toWide F C).run A)))
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F C A)
/-- The same, once the blocks are fresh. -/
def freshBlocks := toInner.run (tableless F C A)
/-- The terms on the hash, on ML-KEM, and on the PRF under five kinds of keys: those of the set-up, the coin keys of new
shares, the secrets of capsules, the pair keys of runs, and stored pair keys. -/
def outer : ℝ := let B := caller F C moment A
  collision F ((toCollision F C).run A ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B)) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run B ())
/-- The terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advantage openingLwe (toOpening.run (central F C A) ()) +
  advantage circular (toCircular.run (central F C A) ()) +
  advantage generator ((toBlocks caps engine).run (tableless F C A) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run ((toLock caps engine).run (freshBlocks F C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65. -/
def core : ℝ := World.rom.nma65 true ((toForger caps engine).run (freshBlocks F C A))

/-! ## The claims -/
/-- Fewer machines of the dealer's committee than its threshold are corrupt, counting all 128 places, since the dealer's
polynomial has a value at each. Each threshold is at least 1 and at most the size, which is at most 128, and this is asked
of all numbers r, also beyond the last committee. -/
def Fits : Prop := #(bad C 0) < L.t 0 ∧ ∀ r, 0 < L.t r ∧ L.t r ≤ L.n r ∧ L.n r ≤ 128
/-- Unforgeability across resharing, against a classical adversary that makes qH oracle calls and sends M messages. The
bound has the form and the constants of the claim on signing. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  forge F .opened C A ≤ bound (calls qH M) ε (outer F C .opened A) (machinery F C A) (core F C A)
/-- The same against an adversary that makes q calls in superposition in d layers and h classical calls. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  forge F .opened C A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C .opened A) (machinery F C A) (core F C A)
end Graupel.Reshare
