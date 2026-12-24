import Graupel.Reshare.Refused.Statement.Dealt
import Graupel.Witness.Resharing.Spec
/-! # Refused requests across resharing: a witness and a control

The witness sends one request toward a committee off the line and then forges with unbounded time. It wins the stricter
game and loses the game as it stands. The control sends one request that an honest member takes up, toward a committee
with its threshold of corrupt members. After it no forgery counts, in the stricter game too. -/
noncomputable section
namespace Graupel.Reshare.Refused.Witness
open Classical Finset Function Common Common.Threshold
open _root_.Graupel.Reshare.Control (Honestly breaker)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-- The dealt key in the first committee. -/
def home (p : (types L kem.EK).Pub) : Threshold.Holding (types L kem.EK) := ⟨p.1.pk, committee 0⟩
/-- One command to machine i, then A, whose forgery names the dealt key. -/
def after (i : Seat L) (cmd : (types L kem.EK).Pub → Command (types L kem.EK)) (A : Adversary F) : Adversary F := fun v => do
  let _ ← call (Move.step (S := scheme F) i 0 (.inl (cmd v.1))); let f ← A v; pure { f with origin := home v.1 }
/-- A request toward a committee with no party and threshold 0, which is off the line. -/
def away (p : (types L kem.EK).Pub) : Command (types L kem.EK) := .reshare (home p) ⟨0, ∅, 0⟩ (.inr (∅, 0))
/-- A request by the signers S of the dealt sharing toward committee r. -/
def toward (r : L.Place) (S : Finset Party) (p : (types L kem.EK).Pub) : Command (types L kem.EK) :=
  .reshare (home p) (committee r) (.inr (S, F.hash (.inl (.sharing p.1.toPublished (L.t 0) (L.n 0)))))
/-- B holds t 0 - 1 corrupt members of committee 0, and i is an honest member. -/
def Beside (C B : Finset (Seat L)) (i : Seat L) : Prop :=
  B ⊆ C ∧ i ∉ C ∧ (∀ j ∈ insert i B, j.1 = 0 ∧ j.2.val < L.n 0) ∧ #B + 1 = L.t 0
/-- After one refused request the forger wins the stricter game for sure. Beside t 0 - 1 corrupt members it has chance 0 in
the game as it stands. -/
def Won : Prop := Honestly fun _ _ _ F C moment _ _ => ∀ msg i, let A := after F i away fun y => breaker F y.1.1.pk msg
  forge F C moment A = 1 ∧ ∀ B, Beside C B i → Reshare.forge F moment C A = 0
/-- The loss that stays. Beside t 0 - 1 corrupt members, one honest signer takes up a request toward a committee with its
threshold of corrupt members. Then each adversary has the stricter chance 0. -/
def Stays : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C B B' : Finset (Seat L)) i r S moment A,
  Beside C B i → i.2 ∈ S → (∀ j ∈ S, j.val < L.n 0) → L.t 0 ≤ #S → 0 < r → B' ⊆ C → (∀ j ∈ B', j.1 = r ∧ j.2.val < L.n r) →
  L.t r ≤ #B' → forge F C moment (after F i (toward F r S) A) = 0
/-- Two committees of two of three. -/
abbrev pair : Line := ⟨1, fun _ => 2, fun _ => 3⟩
/-- The premises of Won on corruption can be met, with one corrupt member of the first committee. All premises of Stays can
be met, with two honest signers, of which one takes up the request. -/
def Met : Prop := (Fits (L := pair) {(0, 2)} ∧ Beside (L := pair) {(0, 2)} {(0, 2)} (0, 0)) ∧
  ∀ (E : Evaluator) (kem : Kem) (F : Prims E pair kem.CT) moment A,
    forge F {(0, 2), (1, 0), (1, 1)} moment (after F (0, 0) (toward F 1 {0, 1}) A) = 0
end Graupel.Reshare.Refused.Witness
