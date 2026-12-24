import Refine.MoulinHelpedSealed.Proof.Plan
import Refine.MoulinHelped.Proof.Sign.Online
/-! # The steps of an online phase in the game and beside the code -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
/-- The steps f, where an end counts as a failure. -/
def shut (f : PostCommit G Bool) : PostCommit G (Option ReadyBatch) := f.bind fun _ => .fail
theorem signing_eq (t : MoulinHelped.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    ((fun _ => none) <$> signing t i p ts m : PostCommit G (Option ReadyBatch)) =
      .ask (.spend p.key p.A m) fun mu => .send { echo := t.parties } fun r l => shut (after1 t i p ts mu r l) := by
  unfold signing
  show PartySteps.ask _ _ = _
  congr 1; funext mu
  show PartySteps.send _ _ = _
  congr 1; funext r l
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r l
  unfold after2
  show ((((fitted t.parties t.f l >>= _) >>= _) : PostCommit G _) >>= _) = PartySteps.bind _ _
  simp only [fitted]
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some own =>
    show PartySteps.send _ _ = PartySteps.send _ _
    congr 1; funext r l
    unfold after3
    show (((((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) : PostCommit G _) >>= _) = PartySteps.bind _ _
    simp only [fitted]
    cases fit G.point t.parties t.f l with
    | none => rfl
    | some a =>
      show PartySteps.ask _ _ = PartySteps.ask _ _
      congr 1; funext pick
      unfold fourth
      show ((MoulinHelped.require (liveOf ts pick ≠ []) >>= _ : PostCommit G Unit) >>= _) = PartySteps.bind _ _
      unfold MoulinHelped.require
      by_cases c : liveOf ts pick = []
      · rw [if_neg (not_not.2 c), if_pos c]; rfl
      rw [if_pos c, if_neg c]
      show PartySteps.send _ _ = PartySteps.send _ _
      congr 1; funext r l
      unfold after4
      show ((((fitted t.parties t.f l >>= _) >>= _) : PostCommit G _) >>= _) = PartySteps.bind _ _
      simp only [fitted]
      cases fit G.point t.parties t.f l with
      | none => rfl
      | some v =>
        show PartySteps.send _ _ = PartySteps.send _ _
        congr 1; funext r l
        unfold after5
        show ((((fitted t.parties t.f l >>= _) >>= _) : PostCommit G _) >>= _) = PartySteps.bind _ _
        simp only [fitted]
        cases fit G.point t.parties t.f l with
        | none => rfl
        | some a =>
          show ((MoulinHelped.require (takenOf (liveOf ts pick) (a 0) ≠ []) >>= _ : PostCommit G Unit) >>= _) = PartySteps.bind (if _ then _ else _) _
          unfold MoulinHelped.require
          by_cases c : takenOf (liveOf ts pick) (a 0) = []
          · rw [if_neg (not_not.2 c), if_pos c]; rfl
          · rw [if_pos c, if_neg c]; rfl
end Refine.MoulinHelpedSealed
