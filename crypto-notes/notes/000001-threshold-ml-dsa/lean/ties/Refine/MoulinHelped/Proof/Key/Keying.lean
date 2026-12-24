import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
open Common MoulinMajority MoulinMajority.Check MoulinHelped
/-! # The rounds of key generation past the commit point, cut at each reply -/
noncomputable section
namespace Refine.Helped.Key
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} (t : MoulinHelped.Task G) (i : Party G) (sid : Dig)

abbrev Rest (G : Setup) := Broadcast G → (Party G → Vals) → PostCommit G Unit
/-- The message of a list from all parties. -/
def listSent (x : OutputShares → Vals) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.parties then x o else 0 }, echo := t.parties, lists := i ∈ t.parties }
/-- The sums of round 24, and the share that they give. -/
def moving (o : OutputShares) : Vals := cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset i • movedValues o - o .wideMask))
  (weightIn t.dealers.toFinset i • tagRelations o) + o .pad)
/-- The opened image and the further opened values, from the coefficients c of the list of round 27. -/
def tzOf (c : ℕ → Vals) : Vals := cut (1536, 0) fun k => c (k % (t.f + 1)) (k / (t.f + 1))
def restOf (c : ℕ → Vals) : Vals := skip (t.groups 1536, ceilDiv 0 (t.f + 1)) (c 0)
def Small (c : ℕ → Vals) : Prop := (restOf t c 0).1 = 1 ∧ (restOf t c 1).1 = 1 ∧ ∀ k < 1536, (tzOf t c k).1.val < 2 ^ 20 * q
def Tied (g : Weights) (d : Vals) (c : ℕ → Vals) : Prop := ∀ l : Fin 21,
  ((((restOf t c (2 + l)).1 - (d (1280 + l)).1).valMinAbs - weigh g (fun k => (d k).1.valMinAbs) l : ℤ) : Fq) = (restOf t c l).2 + (rowsOn g d l).2
def keyMade (ω : Omega) (c : ℕ → Vals) : KeyInfo := ⟨0, 0, t.committee, rhoOf ω, Moulin.Proof.reduced fun k => (tzOf t c k).1⟩
def after28 (key : KeyInfo) : Rest G := fun _ _ => .ask (.report key) .done
/-- The tag test on the record that the sums d give, and then the store. -/
def tagged (d : Vals) (key : KeyInfo) : PostCommit G Unit :=
  tagTest t i 0 6 (keyTagged d) (skip (4253, 2597) d) 0 >>= fun _ => storing t.parties key (keyTagged d)
def after27 (d : Vals) (ω : Omega) (g : Weights) : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun c =>
  if Small t c then if Tied t g d c then tagged t i d (keyMade t ω c) else .fail else .fail
/-- The values that follow the symbols in round 27. -/
def moreOf (g : Weights) (o : OutputShares) : Vals := cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
def after26 (d : Vals) (ω : Omega) (g : Weights) : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun own =>
  .send (listSent t i fun o => cat (t.groups 1536, ceilDiv 0 (t.f + 1)) (own 0) (moreOf g o)) (after27 t i d ω g)
def spreadSent (A : Mat) : Outgoing G OutputShares :=
  { echo := t.parties, lists := true, spread := true, body := fun o =>
    { toCoordinator := cut (1536, 0) (publicVectorShares A o), entry := fun j => if j ∈ t.parties then codeword t.f (cut (1536, 0) (publicVectorShares A o)) (G.point j) else 0 } }
def omegaOf (c : ℕ → Vals) : Omega := fun l => (c 0 l).1
def after25 (d : Vals) : Rest G := fun _ l => (fit G.point t.parties t.f l).elim .fail fun c =>
  .ask (.matrix (rhoOf (omegaOf c))) fun A => .ask (.weights sid (omegaOf c)) fun g => .send (spreadSent t A) (after26 t i d (omegaOf c) g)
def after24 : Rest G := fun r _ => .send (listSent t i (· .seedCoin)) (after25 t i sid r.sum)

/-- Key generation past the commit point is these rounds in a row. -/
theorem keying_eq : keygenFinish t i sid 0 0 = .send { body := fun o => { sum := moving t i o } } (after24 t i sid) := by
  unfold keygenFinish
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r l
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r' l
  unfold after25
  show (((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) = _
  simp only [fitted]
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some c =>
    show PartySteps.ask _ _ = PartySteps.ask _ _
    congr 1; funext A
    show PartySteps.ask _ _ = PartySteps.ask _ _
    congr 1; funext g
    show PartySteps.send _ _ = PartySteps.send _ _
    congr 1; funext r'' l
    unfold after26
    show ((fitted t.parties t.f l >>= _) >>= _) = _
    simp only [fitted]
    cases fit G.point t.parties t.f l with
    | none => rfl
    | some own =>
      show PartySteps.send _ _ = PartySteps.send _ _
      congr 1; funext r''' l
      unfold after27
      show (((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) = _
      simp only [fitted]
      cases fit G.point t.parties t.f l with
      | none => rfl
      | some a =>
        show (require (Small t a) >>= fun _ => require (Tied t g r.sum a) >>= _) = if Small t a then if Tied t g r.sum a then _ else _ else _
        unfold require
        split_ifs <;> rfl
end Refine.Helped.Key
