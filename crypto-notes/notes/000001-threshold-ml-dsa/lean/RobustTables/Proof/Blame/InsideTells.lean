import RobustTables.Proof.Blame.Tools

/-! # The calls of the cheaters fit -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Telling
/-- Moves that are passed on. -/
theorem safely_passed {ok : Bytes ⊕ Y.Deed C → Prop} {α : Type} {c : X.Player α}
    (h : Safely (fun | .inl z => ok (.inl z) | .inr x => ok (.inr (.move x))) (fun _ => True) c) : Safely ok (fun _ => True) (passed (Y := Y) (C := C) c) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | inl z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr x => exact ⟨h.1, fun r => by cases r; exacts [trivial, ih _ (h.2 _)]⟩
theorem guarded {Z α : Type} {V : Z → Type} {ok : Z → Prop} {q : Prop} {_ : Decidable q} {c : Prog Z V α} {a : α} (h : q → Safely ok (fun _ => True) c) :
    Safely ok (fun _ => True) (if q then c else pure a) := by
  split; exacts [h ‹_›, trivial]
variable {M : Set Item} {s : X.State} {F : X.Front} {told : p.Party → Prop}
theorem safely_peep (x : X.Peep) (T : X.Asked) :
    Safely (fun | .inl z => Fitting (Y := Y) (C := C) M s F told (.inl z) | .inr x => Fitting (Y := Y) (C := C) M s F told (.inr (.move x))) (fun _ => True)
      (Firm.peep M (.inr x) T) := by
  cases x with
  | keys a => exact Safely.map (P := fun _ => True) (guarded fun h => ⟨h, fun _ => trivial⟩) fun _ _ => trivial
  | late z =>
    cases z with
    | tag v i j k => exact Safely.map (P := fun _ => True) (guarded fun h => ⟨h, fun _ => trivial⟩) fun _ _ => trivial
    | weights d => exact Safely.map (P := fun _ => True) (guarded fun h => ⟨h, fun _ => trivial⟩) fun _ _ => trivial
    | _ => exact ⟨trivial, fun _ => trivial⟩
  | plus κ l i => exact ⟨⟨⟨κ, l, i, rfl⟩, rfl⟩, fun _ => trivial⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
theorem safely_call (x : Bytes ⊕ Y.Peep C) (T : X.Asked) : Safely (Fitting M s F told) (fun _ => True) (Ledger.peep (F, M) x T) := by
  rcases x with z | x
  · exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | peep x => exact Safely.map (safely_passed (safely_peep x T)) fun _ _ => trivial
  | ask z =>
    cases z with
    | name j c => exact Safely.map (P := fun _ => True) (guarded fun h => ⟨h, fun _ => trivial⟩) fun _ _ => trivial
    | _ => exact ⟨trivial, fun _ => trivial⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
end Telling
open Telling

theorem tells : Tells := fun _ _ _ _ Z w N _ _ =>
  Safely.map (Safely.serve (I := fun _ => True) (fun x T _ => safely_call x T) (Z.act w N.own) trivial) fun r _ => ⟨r.1.2, r.2, rfl⟩

end RobustTables.Blame
