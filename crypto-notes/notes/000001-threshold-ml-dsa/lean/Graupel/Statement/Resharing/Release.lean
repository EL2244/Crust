import Graupel.Statement.Release.Claim
import Graupel.Statement.Resharing.Claim
open Graupel.Reductions
/-! # Graupel across resharing: unforgeability counted at a true release

A message counts as signed only once all honest signers of one request, in a committee on the key's line, have sent their
last message for one attempt on the same inputs and pad inputs, with the true value and an accepting bit. The record is
that of Release/Game, with one change. The game does not hold the shares that corrupt machines get by resharing, so the
two ciphertexts are read with the dealt shares of the first t 0 parties of committee 0, that is, under the key that
encrypts the table. The shares of a later committee may open another value (see TrueShares), and a message can then count
as signed with no signature in reach. No step reads the record.

The bound has the form of that in Resharing/Claim, over other reductions, with the factor 2 ^ 1.21 on key-only forgery. The
dealer of the first sharing, the oracle model, static corruption, the caps, the premise E.Correct ε and the floor
ε + 2 ^ (-136.6) are as there, and the limits that Release/Claim names for a release apply. An evaluator that passes no block
meets the premise. The term outer holds a game on many ML-KEM keys and capsules, which is no published problem, over a
caller that keeps the record, so the figures for one committee do not carry over until that term is priced. ReleaseClear
prices it and reads v and b in the clear, and ReleaseCosts puts standard problems in place of two more terms. -/
noncomputable section
namespace Graupel.Reshare.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
open Graupel.Release (Opens padInputs recorded)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The game -/
/-- An entry of the record: a machine, its run and the two pad inputs. -/
abbrev Entry (L : Line) := Seat L × ℕ × Context × Context
/-- The entries that a move adds, from the machines before it. Each machine of committee 0 holds its dealt share. -/
def entries (core : Seat L → Core E L) : (x : Move (scheme F)) → x.Reply → List (Entry L)
  | .step i run (.inr (.inl (.values v'))), some (.inl (.responseShares _), _) => (core i).held.elim [] fun s =>
    match s.run run with
    | .told _ _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        if Opens (fun j => (core (0, j)).held.getD s) {j | j.val < L.t 0} s.secrets a k l then
          some (i, run, padInputs F.base s.secrets (F.base.hash (.values view v')) a k l) else none
    | _ => []
  | _, _ => []
variable {F} in
/-- Machine c finished a run on the request r with the inputs y, and the record lists it with the pad inputs z. -/
def Released (l : List (Entry L)) (w : Log (scheme F)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4))
    (z : Context × Context) (c : Seat L) (r : Threshold.Request (types L kem.EK)) : Prop :=
  Finished w y c r ∧ ∃ run, w.Started c run (.sign r) ∧ (c, run, z) ∈ l
/-- In no committee on the key's line was a request for the message released at all its honest signers. -/
def Unsigned (l : List (Entry L)) (w : Log (scheme F)) (f : Forgery (types L kem.EK)) : Prop :=
  ∀ y z, (model F).New w (Released l w y z) true 4 f
/-- The chance that A forges, with the machines of C corrupt. -/
def forge (A : Adversary F) : ℝ := (Env.random Oracles.dist).Pr do
  let (pub, state, shared) ← (scheme F).setup
  let r ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (fun x g => (fun r => (r.1, r.2, entries F (fun s => (g.1.state s).1) x r.1 ++ g.2)) <$> (model F).answer x g.1)
    ((⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ : Config (scheme F)), [])
  (model F).forged 4 (Unsigned F r.2.2) r.1 r.2.1

/-! ## The reductions -/
/-- The players, with the record and the last step fin. -/
def noting (fin : Forgery (types L kem.EK) → Players F → List (Entry L) → Prog Oracles Oracles.Ans Bool) :=
  recorded (players F C fun _ _ => pure false) [] (fun x g r l => entries F g.core x r.1 ++ l)
    fun f g l => (fin f g l).via fun z => call (Sum.inr z)
/-- The signature is valid under a protected key, the message was not released, and P holds. -/
def verdict (P : Trace E L → Prop) (f : Forgery (types L kem.EK)) (g : Players F) (l : List (Entry L)) : Prog Oracles Oracles.Ans Bool :=
  (fun ok => decide (ok ∧ Unsigned F l g.log f ∧ P g.trace)) <$> (model F).valid g.log 4 f
variable (A : Adversary F)
/-- The caller of the stores that stands for A, which loses at a collision of the hash. -/
def caller := (noting F C (verdict F (Apart F))).run A
/-- The terms on the hash, on ML-KEM, and on the PRF under five kinds of keys. -/
def outer : ℝ := let B := caller F C A
  collision F ((toCollision F C).run A ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B)) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run B ())
/-- The adversary against the game in which one ideal signer answers for all honest parties. -/
def central := (Graupel.Release.toSign (rosters E C) caps (2 ^ 32) _).run ((toHeld (rosters E C) _).run
  ((toHanded (rosters E C) (links F C) caps _).run ((Reductions.control (rosters E C) (links F C) caps _).run ((toWide F C).run A))))
/-- The same, once the table is uniform. -/
def tableless := (toCore engine.toEngine).run (central F C A)
/-- The same, once the blocks are fresh. -/
def freshBlocks := toInner.run (tableless F C A)
/-- The terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advantage openingLwe (Graupel.Release.toOpening.run (central F C A) ()) +
  advantage circular (Graupel.Release.toCircular.run (central F C A) ()) +
  advantage generator ((Graupel.Release.toBlocks caps engine).run (tableless F C A) ()) +
  ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
    ((Graupel.Release.toLock caps engine).run (freshBlocks F C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65. -/
def core : ℝ := World.rom.nma65 true ((LastMessage.toForger caps engine).run (freshBlocks F C A))

/-! ## The claims -/
/-- Against a classical adversary that makes qH oracle calls and sends M messages. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  forge F C A ≤ bound (calls qH M) ε (outer F C A) (machinery F C A) (2 ^ (1.21 : ℝ) * core F C A)
/-- Against an adversary that makes q calls in superposition in d layers and h classical calls. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ε : ℝ) (B : Quantum.Attacker (Given F) (Move (scheme F)) Move.Reply (Forgery (types L kem.EK))) (q d h M : ℕ),
  Fits C → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F := B.shadow
  forge F C A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C A) (machinery F C A) (2 ^ (1.21 : ℝ) * core F C A)
end Graupel.Reshare.Release
