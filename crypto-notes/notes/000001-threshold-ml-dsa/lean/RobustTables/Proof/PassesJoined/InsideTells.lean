import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Blame.InsideTells

/-! # The calls of the cheaters fit -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
namespace Telling
open RobustTables.Blame.Telling (guarded)
/-- Moves that are passed on. -/
theorem safely_passed {ok : Bytes ⊕ J.Deed C → Prop} {α : Type} {c : X.Player α}
    (h : Safely (fun | .inl z => ok (.inl z) | .inr x => ok (.inr (.move (.inl x)))) (fun _ => True) c) : Safely ok (fun _ => True) (passed (J := J) (C := C) c) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | inl z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr x => exact ⟨h.1, fun r => by cases r; exacts [trivial, ih _ (h.2 _)]⟩
variable {M : Set Item} {O : Set Name} {s : X.State} {F : X.Front} {told : p.Party → Prop}
theorem safely_peep (x : X.Peep) (T : X.Asked) :
    Safely (fun | .inl z => (fun y : Bytes ⊕ J.Deed C => Fitting M O s F told y ∧ Peeping y) (.inl z)
                | .inr x => (fun y : Bytes ⊕ J.Deed C => Fitting M O s F told y ∧ Peeping y) (.inr (.move (.inl x)))) (fun _ => True) (Firm.peep M (.inr x) T) := by
  cases x with
  | keys a => exact Blame.Safely.map (P := fun _ => True) (guarded fun h => ⟨⟨h, trivial⟩, fun _ => trivial⟩) fun _ _ => trivial
  | late z =>
    cases z with
    | tag v i j k => exact Blame.Safely.map (P := fun _ => True) (guarded fun h => ⟨⟨h, trivial⟩, fun _ => trivial⟩) fun _ _ => trivial
    | weights d => exact Blame.Safely.map (P := fun _ => True) (guarded fun h => ⟨⟨h, trivial⟩, fun _ => trivial⟩) fun _ _ => trivial
    | _ => exact ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  | plus κ l i => exact ⟨⟨⟨⟨κ, l, i, rfl⟩, rfl⟩, trivial⟩, fun _ => trivial⟩
  | _ => exact ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
theorem safely_call {σ : Type} (N : J.Net σ) (x : Bytes ⊕ J.Peep C) (T : X.Asked) :
    Safely (fun y => Fitting N.fixed N.begun s N.front told y ∧ Peeping y) (fun _ => True) (Knit.peep N x T) := by
  rcases x with z | x
  · exact ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  cases x with
  | peep x => exact Blame.Safely.map (safely_passed (safely_peep x T)) fun _ _ => trivial
  | ask z =>
    cases z with
    | name j c => exact Blame.Safely.map (P := fun _ => True) (guarded fun h => ⟨⟨h, trivial⟩, fun _ => trivial⟩) fun _ _ => trivial
    | _ => exact ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  | _ => exact ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
end Telling
open Telling

theorem tells : Tells := fun _ _ _ _ _ _ _ Z x N _ _ =>
  Blame.Safely.map (Blame.Safely.serve (I := fun _ => True) (fun y T _ => safely_call N y T) (Z.act x N.own) trivial) fun r _ => ⟨r.1.2, r.2, rfl⟩

end RobustTables.Passes.Onward
