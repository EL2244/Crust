import RobustTables.Proof.Joined.Whole.Below
import RobustTables.Proof.Sworn.BlindSigned

/-! # Moves that are passed on do not read the record of ideal signatures -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Sworn.Blinding (wipe step_wipe map_ite lift_map)
namespace Blinding
section Code
variable {Q : Type} {A : Q → Type} (X : Rules F C C') (N : ℕ) (W : Batch.Ports E Q A) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds)
/-- The memory without ideal signatures. -/
def clear (s : Home Y) : Home Y := { s with held := wipe s.held }
theorem party_map {α β : Type} (f : α → β) (x : Y.firm.Whole α) : (party (f <$> x) : Batch.Code Y Q A β) = f <$> party x := via_map ..
theorem stepped_clear (x : Y.firm.Step) (hx : ¬ Ledger.Gone (.late x)) (s : Home Y) :
    (stepped (C := C) N key x (clear s) : Batch.Code Y Q A _) = (fun r => (r.1, clear r.2)) <$> stepped (C := C) N key x s := by
  have e := step_wipe (C := C) (actor x).toFinset N (key.1, 0) x hx { s.held with desk := { s.held.desk with named := fun y => (actor x).map (s.mine · y) } }
    { shifts := s.shifts }
  unfold stepped
  dsimp only
  refine (congrArg (fun c => _ <$> party (lift c)) e).trans ?_
  rw [lift_map, party_map, Functor.map_map, Functor.map_map]; rfl
theorem moved_clear (x : Y.firm.Move) (hx : ¬ Ledger.Gone x) (hp : ∀ j b K, x ≠ .pass j b K) (s : Home Y) :
    (Batch.moved (C := C) (C' := C') N false key x (clear s) : Batch.Code Y Q A _) = (fun r => (r.1, clear r.2)) <$> Batch.moved (C := C) (C' := C') N false key x s := by
  cases x with
  | pass j b K => exact (hp j b K rfl).elim
  | ask | keys => simp only [Batch.moved, Functor.map_map] <;> rfl
  | hold j y =>
    simp only [Batch.moved, map_ite, map_pure]
    refine if_congr Iff.rfl ?_ rfl
    rw [stepped_clear N key _ id, Functor.map_map, Functor.map_map]
  | commit j n =>
    simp only [Batch.moved, map_pure]
    refine congrArg pure ?_
    by_cases c : s.front.MayHold j (.attempt n) ∧ s.held.desk.Waits j n ∧ (n ∈ s.held.desk.book.committed ∨ s.held.desk.book.tries < N)
    · rw [if_pos c]
      refine (if_pos c).trans ?_
      by_cases d : j ∈ members n
      · rw [if_pos d, if_pos d]; rfl
      · rw [if_neg d, if_neg d]; rfl
    · rw [if_neg c]; exact if_neg c
  | audit | sums | single => simp only [Batch.moved, map_ite, _root_.map_bind, map_pure, Functor.map_map] <;> rfl
  | late y =>
    simp only [Batch.moved]
    rw [stepped_clear N key y hx, Functor.map_map, Functor.map_map]; rfl
  | _ => rfl
theorem turn_clear (x : Batch.Turn Y E) (hx : ∀ y, x = .move y → ¬ Ledger.Gone y) (hd : ¬ Dropped x) (s : Home Y) :
    turn X N false W key υ x (clear s) = (fun r => (r.1, clear r.2)) <$> turn X N false W key υ x s := by
  cases x with
  | hash z => simp only [Batch.turn, Functor.map_map]
  | key named =>
    simp only [Batch.turn, map_pure]
    refine congrArg pure ?_
    by_cases c : s.held.desk.book.keyed
    · rw [if_pos c]; exact if_pos c
    · rw [if_neg c]; exact if_neg c
  | fix k m b => simp only [Batch.turn, map_ite, map_pure, Functor.map_map]; rfl
  | read => rfl
  | draw j =>
    simp only [Batch.turn, map_ite, map_pure, Functor.map_map]
    refine if_congr Iff.rfl rfl (congrArg (· <$> _) (funext fun g => ?_))
    split <;> rfl
  | start j t =>
    simp only [Batch.turn, map_ite, map_pure, Functor.map_map]
    refine if_congr Iff.rfl (congrArg (· <$> _) (funext fun g => ?_)) rfl
    split <;> rfl
  | post j n z =>
    simp only [Batch.turn, _root_.map_bind]
    refine bind_congr fun g => ?_
    rw [show (clear s).runs j n = s.runs j n from rfl]
    rcases s.runs j n with _ | ⟨rid, o⟩
    · cases g <;> rfl
    cases g with
    | locked y =>
      simp only [map_ite, map_pure, rooted, Bool.false_eq_true, if_false, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc]
      rfl
    | _ => rfl
  | collect j n =>
    simp only [Batch.turn]
    show (s.runs j n).elim _ _ = _
    rcases s.runs j n with _ | ⟨rid, o⟩
    · rfl
    simp only [Option.elim_some, map_ite, map_pure, _root_.map_bind]
    refine if_congr Iff.rfl (bind_congr fun g => ?_) rfl
    split <;> rfl
  | cover n => exact (hd trivial).elim
  | move y =>
    simp only [Batch.turn, map_ite, map_pure]
    exact if_congr Iff.rfl (moved_clear N key y (hx y rfl) (by rintro j b K rfl; exact hd trivial) s) rfl
end Code
variable (Z : Setup E J) (a : Under E J)
/-- A move that is passed on commutes with the loss of this record. -/
theorem acted_wiped (x : Chain.Act E J.R) (hx : Passed x) (s : Inside E J.toJoint) : acted Z a x (wiped s) = (acted Z a x s).map fun r => (r.1, wiped r.2) := by
  rcases x with x | x | ⟨j, c⟩
  · by_cases d : Dropped x
    · cases x with
      | cover n => rw [acted_cover, acted_cover, PMF.pure_map]
      | move y =>
        cases y with
        | pass j b K => rw [acted_pass, acted_pass, PMF.pure_map]
        | _ => exact d.elim
      | _ => exact d.elim
    rw [acted_batch Z a d, acted_batch Z a d, turned, turned, show (wiped s).1.1.home = clear s.1.1.home from rfl,
      turn_clear _ _ _ _ _ x (by rintro y rfl; exact hx) d, lawWith_map, PMF.map_comp, PMF.map_comp]
    rfl
  · have e : ran Z a x (wiped s) = ran Z a x s := by cases x <;> rfl
    rw [acted_run, acted_run, e, PMF.map_comp]
    refine congrArg₂ PMF.map (funext ?_) rfl
    rintro ⟨⟨r, T, _ | y⟩, u⟩ <;> rfl
  · exact hx.elim
end Blinding

end RobustTables.Whole.Knit.Hop
