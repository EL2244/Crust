import Graupel.Statement.IdealKeygen.Claim
import Graupel.Statement.IdealKeygen.Resharing.Layers
/-! # Graupel across resharing after the ideal key generation: unforgeability

The claims follow Theorem 3(a) of proofs/graupel-keygen.md after the ideal key generation, in two forms. The bounds have the
form and the constants of Resharing.Release, over the two problems on the table at width 3.2 and the premise of
IdealKeygen.Game, which an evaluator that passes no block meets. The choice and the change count as messages.

In Unforgeable the links and keys of resharing are real, and the term outer pays for them. It holds a game on many ML-KEM
keys and capsules, which is no published problem. This is not the game that proofs/graupel-keygen.md joins. That file makes links, coins and
tags ideal before the ideal key generation and pays for them once. Its reduction needs the decapsulation keys of honest
parties, since one ML-KEM key serves key generation and later moves, and the real game hides these keys. Ideal is the form
with random functions under the keys of honest ends and no term outer. It holds for each scheme kem, so also for one whose
encapsulation keys show the decapsulation keys (Shown). There the adversary loses at a collision of the hash, so also if a
later group key equals the first, and this stands for the abort of Game. Ideal is near the game that proofs/graupel-keygen.md joins and
differs in three points. An honest machine opens with its real key each capsule that was not made in a move, so a replayed
capsule of key generation is not covered. Unsent tags are tested and coins are values of random functions. Two equal capsules
to different hosts, or a repeated input of coins, lose the game too. No claim here joins either form to the protocol of key
generation, covers seeds from one coin or reads the count in the clear. Graupel.Keygen.Joins.Statement.Resharing joins the first form, for
a variant with second ML-KEM keys, and Moving there with one key for each honest place.

The caps are those of Resharing.Game: 2 ^ 32 requests at honest machines in all, refused ones too. The model of proofs/graupel-keygen.md caps the sessions
with a list at 2 ^ 22 and the capsules at 2 ^ 38. With all advantages at zero, ε = 2 ^ (-131) and 2 ^ 64 messages, the bound
has the floor 2 ^ (-130.97) and is 2 ^ (-125.86) at 2 ^ 128 oracle calls, and the quantum bound is 2 ^ (-123.86) at
q = d = 2 ^ 64 (computed). The other limits of Resharing.Release and of IdealKeygen.Claim hold here too. -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Proof.Two
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Correct)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
/-- The caller of the stores that stands for A. -/
def caller := (toStores F C).run A
/-- The terms on the hash, on ML-KEM, and on the PRF under five kinds of keys. -/
def outer : ℝ := let B := caller F C A
  collision F ((toCollision F C).run A ()) +
  max 0 ((kems L kem true).chance ((toKem F C).run B) - (kems L kem false).chance ((toKem F C).run B)) +
  ∑ level ∈ {1, 2, 4, 5, 6}, advantage (prfs F) ((toPrf F C level).run B ())
/-- The adversary against one ideal signer, then with a uniform table, and then with fresh blocks. -/
def central := (toSign E C).run ((toHeld E C).run ((toHanded F C).run ((control F C).run ((toWide F C).run A))))
def tableless := IdealKeygen.toCore.run (central F C A)
def freshBlocks := IdealKeygen.toInner.run (tableless F C A)
set_option exponentiation.threshold 600 in
/-- The advantages against ring-LWE under the opening key, circular security, the generator and the lock's module-LWE. -/
def machinery : ℝ := advantage IdealKeygen.openingLwe (IdealKeygen.toOpening.run (central F C A) ()) +
  advantage IdealKeygen.circular (IdealKeygen.toCircular.run (central F C A) ()) +
  advantage generator (IdealKeygen.toBlocks.run (tableless F C A) ()) + ∑ m, advantage lockLwe
    ((Lock.reduction (Proof.Sign.setup caps engine) m).run (IdealKeygen.toLock.run (freshBlocks F C A)) ())
/-- Key-only forgery against the stock verifier of ML-DSA-65, with its factor. -/
def core : ℝ := 2 ^ (1.21 : ℝ) * World.rom.nma65 true (IdealKeygen.toForger.run (freshBlocks F C A))
/-- Marks the calls of oracles. -/
abbrev isOracle : Call F → Bool := onBelow (onBelow Move.isOracle)
/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (qH M : ℕ) : Prop := ∀ x, Law.Calls (isOracle F) (A x) qH ∧ Law.Calls (!isOracle F ·) (A x) M
/-- The classical bound, for qH calls of oracles and M messages. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (A : Adversary F) (qH M : ℕ), Fits C → 0 ≤ ε → Correct E ε → Bounded F A qH M →
  forge F C Opens A ≤ bound (calls qH M) ε (outer F C A) (machinery F C A) (core F C A)
/-- A quantum program in the game's interface. -/
abbrev Attacker := Quantum.Attacker (Given F) (Call F) (Reply F) (Forgery (types L kem.EK))
/-- Against an adversary that makes q calls in superposition in d layers and h classical calls, in all phases. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ)
  (B : Attacker F) (q d h M : ℕ), Fits C → 0 ≤ ε → Correct E ε → B.Caps (isOracle F) 1 q d h →
  (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) → let A : Adversary F := B.shadow
  forge F C Opens A ≤ quantumBound (d * q + calls (q + h) M) ε (outer F C A) (machinery F C A) (core F C A)
/-- The count by answered attempts, which Theorem 3(a) of proofs/graupel-keygen.md uses, is the earliest of these counts. -/
def Answered : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F) test,
  forge F C (fun _ _ _ _ _ => True) A ≤ forge F C test A

/-! ## Ideal links -/
/-- The chance of a forgery at a true release when the stores of Resharing.Reductions run at level 6: capsules between honest
machines carry fresh keys, and random functions answer under all keys with no corrupt end. The game is lost at a collision
of the hash among the inputs of honest parties, and unless the stores pass the test sound. -/
def ideal : ℝ := (prfs F false).chance ((toPrf F C 6).run (caller F C A))
/-- Both bounds for this game, with no term on the hash, ML-KEM or the PRF. -/
def IdealAt (kem : Kem) : Prop := ∀ (E : Evaluator) (L : Line) (F : Prims E L kem.CT) (C : Finset (Seat L)) (ε : ℝ) (M : ℕ),
  Fits C → 0 ≤ ε → Correct E ε →
  (∀ (A : Adversary F) qH, Bounded F A qH M → ideal F C A ≤ bound (calls qH M) ε 0 (machinery F C A) (core F C A)) ∧
  ∀ (B : Attacker F) q d h, B.Caps (isOracle F) 1 q d h → (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) M) →
    ideal F C B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε 0 (machinery F C B.shadow) (core F C B.shadow)
def Ideal : Prop := ∀ kem, IdealAt kem
/-- The same scheme, where an encapsulation key also carries its decapsulation key. Capsules, keys and encodings stay. -/
def _root_.Graupel.Reshare.Kem.shown (kem : Kem) : Kem := ⟨kem.EK × kem.DK, kem.DK, kem.CT, kem.keygen.map fun k => (k, k.2),
  fun ek => kem.encaps ek.1, kem.decaps, fun ek => kem.encode ek.1⟩
/-- The bounds hold when the adversary is shown the decapsulation keys of all machines. -/
def Shown : Prop := ∀ kem : Kem, IdealAt kem.shown
/-- In this game too, the count by answered attempts, which Theorem 3(a) of proofs/graupel-keygen.md uses, is no later than a true release. -/
def IdealAnswered : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  (prfs F false).chance ((toPrf F C 6).run ((toStores F C fun _ _ _ _ _ => True).run A)) ≤ ideal F C A
/-- The real game is within the term outer of this game. -/
def Linked : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F), Fits C →
  forge F C Opens A ≤ outer F C A + 1 / 2 ^ 321 + ideal F C A
end Graupel.Reshare.AfterKeygen
