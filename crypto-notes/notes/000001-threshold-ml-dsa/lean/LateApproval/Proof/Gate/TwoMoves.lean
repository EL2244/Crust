import LateApproval.Statement.Two
import LateApproval.Proof.Gate
import MoulinTables.Proof.Two.Use.Views
import MoulinTables.Proof.Two.Use.Run

/-! # Two rounds: what one call does to views, lists and records -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Toss Item Mark)
open MoulinTables.Two MoulinTables.Two.Book
open MoulinCores (Chal)
variable {p : Profile} {α β : Type}

/-- The reply answers a List, a request for Answer or a question for a verdict. -/
def Answered : (x : Call p) → x.Reply → Prop
  | .list .., some _ | .step .., some _ | .ask _, some _ => True
  | _, _ => False
/-- The views, the records and the signed messages stay, and lists may be forgotten. -/
structure Still (B B' : Book p) : Prop where
  (called : B'.called = B.called) (records : B'.records = B.records) (signed : B'.signed = B.signed)
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o
/-- The tests of List. -/
structure Lists (B : Book p) (j : p.Party) (l : Listing p) : Prop where
  (formed : Formed l) (signs : j ∈ l.signers) (coin : B.mark j (.coin l.coin) = some .free)
  free : ∀ x ∈ l.positions, B.mark j (.attempt x.attempt) = some .free
/-- The book after a party has answered a request. -/
abbrev stepped (B : Book p) (j : p.Party) (n : Name) (o : Open p) (toss : Toss) (more : ℕ) : Book p := B.send j n ⟨next o toss more, o.sent + more⟩

/-- The ends of one call. -/
inductive Moved (C : Finset p.Party) (B : Book p) : (x : Call p) → x.Reply → Book p → Prop
  | still {x r B'} (no : ¬ Answered x r) (h : Still B B') : Moved C B x r B'
  | listed {j l} (t : Lists B j l) (no : ¬ (B.listing j l).Agreed C { list := l }) : Moved C B (.list j l) (some none) (B.listing j l)
  | complete {j l} (t : Lists B j l) (yes : (B.listing j l).Agreed C { list := l }) (κ) :
      Moved C B (.list j l) (some (some κ)) { (B.listing j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed }
  | sent {j n toss more o} (ho : B.lists j n = some o) (hm : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more)
      (no : ∀ r, B.records n = some r → ¬ ((stepped B j n o toss more).Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss)) :
      Moved C B (.step j n toss more) (some ()) (stepped B j n o toss more)
  | ready {j n toss more o r c} (ho : B.lists j n = some o) (hm : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more)
      (hr : B.records n = some r) (yes : (stepped B j n o toss more).Agreed C (next o toss more)) (ht : (next o toss more).toss = r.toss)
      (hc : List.length c = more) : Moved C B (.step j n toss more) (some ()) ((stepped B j n o toss more).note n { r with ready := r.ready ++ c })
  | asked {n r c S} (z : Fm p.seeds × Option (Vec 5 Fq)) (hr : B.records n = some r) (hc : r.ready[r.asked]? = some c) (hp : ¬ r.passed) :
      Moved C B (.ask n) (some z) { B.note n { r with asked := r.asked + 1, passed := z.2.isSome } with passed := S }

theorem Still.refl (B : Book p) : Still B B := ⟨rfl, rfl, rfl, fun _ _ _ => id⟩
theorem Still.leave (B : Book p) (j n keep) : Still B (B.leave j n keep) := ⟨rfl, rfl, rfl, fun _ _ _ => leave_lists B⟩
theorem refuse_unanswered (x : Call p) : ¬ Answered x x.refuse := by cases x <;> exact id
theorem leaves_length {Q : Type} {R : Q → Type} (f : α → Prog Q R β) (l : List α) : Leaves (fun v => v.length = l.length) (l.mapM f) := by
  induction l with
  | nil => exact rfl
  | cons a l ih => rw [List.mapM_cons]; exact Ends.seq _ fun _ => Ends.after ih fun _ e => congrArg (· + 1) e
theorem length_picks {picks : List (Option Chal)} (h : none ∉ picks) : (picks.filterMap id).length = picks.length := by
  induction picks with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp at h
    | some a => simpa using ih (by simpa using h)

variable (C F : Finset p.Party) (Q : ℕ) (B : Book p)
theorem act_moved (k : Public) (x : Call p) : Leaves (fun r => Moved C B x r.1 r.2) (B.act C F Q k x) := by
  have same {x r} (h : ¬ Answered x r) : Moved C B x r B := .still h (.refl B)
  cases x <;> simp only [Book.act]
  case key => exact same id
  case attempt a known => split_ifs; exacts [same id, fun _ => .still id ⟨rfl, rfl, rfl, fun _ _ _ => id⟩]
  case coin n => split_ifs; exacts [same id, fun _ => .still id ⟨rfl, rfl, rfl, fun _ _ _ => id⟩]
  case commit a split => split_ifs; exacts [fun _ => .still id ⟨rfl, rfl, rfl, fun _ _ _ => id⟩, same id]
  case plus => exact fun _ => same id
  case hold j y => refine .still id ?_; split_ifs; exacts [⟨rfl, rfl, rfl, fun _ _ _ => id⟩, .refl B]
  case take j a w => refine .still id ?_; split_ifs; exacts [⟨rfl, rfl, rfl, fun _ _ _ => id⟩, .refl B]
  case list j l =>
    generalize hB : Book.send _ j l.coin _ = B'
    obtain rfl : B' = B.listing j l := by rw [← hB]; unfold Book.listing; congr!
    split_ifs with e all; rotate_left 2; · exact same id
    all_goals
      obtain ⟨e₁, e₂, e₃, -, e₅, e₆, e₇, e₈⟩ := e
      have t : Lists B j l := ⟨⟨e₁, e₂, by simpa using e₅, e₆, fun x z => (e₈ x z).1⟩, e₃, e₇, fun x z => (e₈ x z).2.1⟩
    exacts [fun κ => .complete t all κ, .listed t all]
  case step j n toss more =>
    cases ho : B.lists j n with | none => exact same id | some o => ?_
    simp only [Option.elim_some]
    by_cases e : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more; swap; · rw [if_neg e]; exact same id
    rw [if_pos e]
    refine Ends.after (leaves_length _ _) fun picks len => ?_
    by_cases np : none ∈ picks; · rw [if_pos np]; exact .still id (.leave ..)
    rw [if_neg np]
    show Moved C B _ _ ((B.records n).elim _ _)
    cases hr : B.records n with
    | none => exact .sent ho e (by simp [hr])
    | some r =>
      rw [Option.elim_some]
      by_cases ag : (stepped B j n o toss more).Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss
      · erw [if_pos ag]
        exact .ready ho e hr ag.1 ag.2 (by rw [length_picks np, len, List.length_range'])
      · erw [if_neg ag]
        exact .sent ho e fun t z => Option.some.inj (hr.symm.trans z) ▸ ag
  case ask n =>
    cases hr : B.records n with | none => exact same id | some r => ?_
    simp only [Option.elim]; split; swap; · exact same id
    next x c hx hc =>
    split_ifs with e; · exact same id
    exact fun z => .asked z hr hc e
  case reclaim j n i =>
    refine .still id ?_; split; swap; · exact .refl B
    split_ifs; exacts [.leave .., .refl B]
  case close j n => exact .still id (.leave ..)
  case spend j y =>
    refine .still id ?_; split
    exacts [.leave .., ⟨rfl, rfl, rfl, fun _ _ _ => id⟩, .refl B]
  case restart j =>
    refine .still id ⟨rfl, rfl, rfl, fun l n o e => ?_⟩
    by_cases x : l = j <;> simp_all [Book.setMarks]
/-- Each end of a call is one of these, whoever may reclaim. -/
theorem step_moved (x : Call p) : Leaves (fun r => Moved C B x r.1 r.2) (Book.step C F Q x B) := by
  unfold Book.step; split
  · exact act_moved ..
  · split
    · split_ifs; exacts [.still id (.refl B), fun _ => .still id ⟨rfl, rfl, rfl, fun _ _ _ => id⟩]
    · exact .still (refuse_unanswered _) (.refl B)

variable {C B} {B' : Book p} {x : Call p} {r : x.Reply}
theorem listing_called (j l k v) : v ∈ (B.listing j l).called k ↔ v ∈ B.called k ∨ k = j ∧ v = { list := l } := send_called ..
theorem listing_lists (j l k n) : (B.listing j l).lists k n = if k = j ∧ n = l.coin then some { view := { list := l } } else B.lists k n := send_lists ..
/-- Views stay, and so do signed messages. -/
theorem Moved.called (h : Moved C B x r B') {j v} (e : v ∈ B.called j) : v ∈ B'.called j := by
  cases h with
  | still _ h => exact h.called ▸ e
  | listed | complete => exact (listing_called ..).2 (.inl e)
  | sent => exact (send_called ..).2 (.inl e)
  | @ready _ n => exact (send_called _ _ n ..).2 (.inl e)
  | asked => exact e
theorem Moved.signed (h : Moved C B x r B') {m} (e : m ∈ B.signed) : m ∈ B'.signed := by
  cases h with
  | still _ h => exact h.signed ▸ e
  | complete => exact List.mem_cons_of_mem _ e
  | _ => exact e

end LateApproval.Two
