import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Sworn.Truth

/-! # The record after the message reads the points of marked items alone -/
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
open RobustTables.After (Lates Holds About)
open MoulinTables.Wire.Ends (Names)
namespace Rearing
section Desks
variable {X : Firm p} {B : Finset p.Party} {key : Key} {γ : After.Wires X} {α : Lates X} {D D' : Desk X.R} {V : Vault p} {j : p.Party}
/-- A statement reads the names and the key of a desk alone. -/
theorem holds_desk (n : D'.named = D.named) (k : D'.book.key = D.book.key) (c : X.Aft) : Holds B key γ α D' V j c = Holds B key γ α D V j c := by
  have e (chals) : D'.setting chals = D.setting chals := by simp only [Desk.setting, Desk.at', n, k]
  cases c with
  | lanes v i c s y => simp only [Holds, placesAt, Desk.at', n]
  | row d mine ψ => simp only [Holds, terms, e]
/-- A statement on marked items reads the points of these items and of the key alone. -/
theorem holds_congr {c : X.Aft} (h : About D j c) (e : ∀ y, D.book.mark j y ≠ none → D'.at' (some y) = D.at' (some y) ∧ D'.at' none = D.at' none) :
    Holds B key γ α D' V j c = Holds B key γ α D V j c := by
  cases c with
  | lanes v i c s y => simp only [Holds, placesAt, (e _ h).1, (e _ h).2]
  | row d mine ψ =>
    have named {y} (m : Names d.view.list y) := (e y (h.marked y m)).1
    have c₀ : Names d.view.list (.coin d.view.list.coin) := .inl rfl
    have first := (e _ (h.marked _ c₀)).2
    suffices terms B D' (values key V) (After.secs γ d.view) d.view d.chals j = terms B D (values key V) (After.secs γ d.view) d.view d.chals j by
      simp only [Holds, this]
    refine After.gathered_congr j d.view fun l hl => ?_
    rcases After.mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
    · simp only [Label.gather, term, named c₀, Desk.setting]
    · have le := After.upTo_total d.view n
      have at_ {i} (hi : i < (upTo d.view n).total) := Ends.Real.names_at (v := d.view) (i := i) (hi.trans_le (le.trans h.total))
      refine Sworn.Bridge.gather_step (le.trans (h.total.trans h.short)) (named c₀) rfl rfl (fun i hi => named (at_ hi).2) (fun i hi => ?_) (fun _ _ => rfl)
        fun _ _ => rfl
      have pos : position (upTo d.view n) i = position d.view i := rfl
      simp only [Setting.masked, Setting.attempt, Setting.kit, Desk.setting, pos, first, named (at_ hi).1, named (at_ hi).2]
/-- A statement reads a marked item. -/
theorem about_marked {c : X.Aft} (h : About D j c) : ∃ y, D.book.mark j y ≠ none := by
  cases c with
  | lanes => exact ⟨_, h⟩
  | row => exact ⟨_, h.marked _ (.inl rfl)⟩
end Desks
end Rearing
open Rearing

theorem rearStays : RearStays := fun p F Y C C' E J _ _ Z ε _ a W m m' h => by
  refine ⟨fun e => ⟨h.marks, h.lists, h.seen, h.answered, fun j c hc => ⟨(h.told j c hc).1, ?_⟩, h.rows⟩, fun none' k => ?_⟩
  · have a : About (X := Y.firm) (deskOf W (m j)) j c := by
      have := (h.told j c hc).1
      cases c with
      | lanes => exact this
      | row => exact ⟨this.signs, this.marked, this.total, this.short⟩
    exact (holds_congr (X := Y.firm) (D := deskOf W (m j)) (D' := deskOf W (m' j)) a fun y hy => e j y hy).mpr (h.told j c hc).2
  · have no (j y) : W.desk.book.mark j y = none := by_contra fun c => h.marks j y c none'
    exact ⟨fun j y c => (c (no j y)).elim, h.lists, fun j n o e => ((h.seen j n o e).2.1.marked _ (.inl rfl) (no ..)).elim, h.answered,
      fun j c hc => let ⟨y, hy⟩ := about_marked (h.told j c hc).1; (hy (no j y)).elim, h.rows⟩

end RobustTables.Whole.Knit.Hop
