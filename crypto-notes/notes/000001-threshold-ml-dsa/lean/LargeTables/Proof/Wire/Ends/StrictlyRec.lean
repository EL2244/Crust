import LargeTables.Proof.Wire.Ends.Kept

/-! # The strict facts on the record alone, and what a message changes -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares Plus)
open MoulinCores (Chal)
open LargeTables.Signer.Using (baseOf tossed Valid Bound)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {key : Key}

variable (C) in
/-- The sums of position i have shown on the view v, and it passed. -/
def Passed (B : Rec R) (v : View p) (i : ℕ) : Prop :=
  Done C B (.release v) ∧ Released v i ∧ ∃ y ∈ B.jobs (.release v), B.Live y.1 y.2 v i ∧ y.1.Passes v i
variable (C) in
/-- Tight, as the jobs of the record give it. -/
structure Firm (B : Rec R) : Prop where
  opened : ∀ v, v ∈ B.opened ↔ Done C B (.number v) ∧ ∃ y ∈ B.jobs (.number v), v.toss = some y.1.coin
  cleared : ∀ j v, (j, v) ∈ B.cleared → numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2
  covers : ∀ κ ∈ B.covers, ∃ v ∈ B.opened, ∃ x ∈ v.list.positions, x.kit = κ
  blinds : ∀ a ∈ B.blinds, (∃ v, Done C B (.number v) ∧ v ∉ B.opened ∧ a = (position v 0).attempt) ∨ ∃ v i, Shown C B v i ∧ a = (position v i).attempt
  passed : ∀ l i, (l, i) ∈ B.passed ↔ ∃ v, v.list = l ∧ Passed C B v i

variable {s : State R} {B : Rec R}
theorem job_number (f : Follows g key s B) {v y} (h : y ∈ B.jobs (.number v)) : y.1 = s.listJob key v.list := ((f.jobs (.number v)).2 y h).1
theorem job_release (f : Follows g key s B) {v y} (h : y ∈ B.jobs (.release v)) : y.1 = s.listJob key v.list := ((f.jobs (.release v)).2 y h).1
theorem Done.job (f : Follows g key s B) {l} (h : Done C B l) : ∃ y, y ∈ B.jobs l :=
  Option.ne_none_iff_exists'.1 fun e => h.2 ((f.jobs l).1.1 e)
theorem passed_iff (f : Follows g key s B) {v i} : Passed C B v i ↔ Shown C B v i ∧ (s.listJob key v.list).Passes v i :=
  ⟨fun ⟨a, b, y, c, d, e⟩ => ⟨⟨a, b, y, c, d⟩, job_release f c ▸ e⟩, fun ⟨⟨a, b, y, c, d⟩, e⟩ => ⟨a, b, y, c, d, (job_release f c).symm ▸ e⟩⟩
theorem opened_iff (f : Follows g key s B) {v} : (Done C B (.number v) ∧ ∃ y ∈ B.jobs (.number v), v.toss = some y.1.coin) ↔
    Done C B (.number v) ∧ v.toss = some (s.vault.coins v.list.coin) :=
  and_congr_right fun d => ⟨fun ⟨y, a, b⟩ => by rw [b, job_number f a]; rfl, fun e => (d.job f).imp fun y a => ⟨a, by rw [e, job_number f a]; rfl⟩⟩
theorem Tight.firm (t : Tight C key s B) (f : Follows g key s B) : Firm C B :=
  ⟨fun v => (t.opened v).trans (opened_iff f).symm, t.cleared, t.covers, t.blinds, fun l i => (t.passed l i).trans
    (exists_congr fun v => and_congr_right fun e => e ▸ (passed_iff f).symm)⟩
theorem Firm.tight (t : Firm C B) (f : Follows g key s B) (l : Loc C (Dead B) s.desk.book) : Tight C key s B :=
  ⟨l, fun v => (t.opened v).trans (opened_iff f), t.cleared, t.covers, t.blinds, fun l i => (t.passed l i).trans
    (exists_congr fun v => and_congr_right fun e => e ▸ passed_iff f)⟩

/-- A change that leaves the labels of steps 2 and 3 and the strict fields alone. -/
theorem Firm.same (t : Firm C B) {B' : Rec R} (w : ∀ v, B'.who (.number v) = B.who (.number v) ∧ B'.who (.release v) = B.who (.release v))
    (j : ∀ v, B'.jobs (.number v) = B.jobs (.number v) ∧ B'.jobs (.release v) = B.jobs (.release v)) (o : B'.opened = B.opened)
    (c : ∀ y ∈ B'.cleared, y ∈ B.cleared ∨ numbered y.2 ∈ B.opened ∧ ∃ z ∈ B.jobs (.number (numbered y.2)), y.2.numbers = z.1.numbers z.2)
    (k : B'.covers = B.covers) (b : B'.blinds = B.blinds) (q : B'.passed = B.passed) : Firm C B' := by
  have dn (v) : Done C B' (.number v) ↔ Done C B (.number v) := by simp only [Done, (w v).1]
  have dr (v) : Done C B' (.release v) ↔ Done C B (.release v) := by simp only [Done, (w v).2]
  have lv (J ch v i) : B'.Live J ch v i ↔ B.Live J ch v i := by simp only [Rec.Live, o]
  refine ⟨fun v => ?_, fun i v h => ?_, ?_, ?_, fun l i => ?_⟩
  · rw [o, dn, (j v).1]; exact t.opened v
  · rw [o, (j _).1]; exact (c _ h).elim (t.cleared i v) id
  · rw [k, o]; exact t.covers
  · simpa only [b, o, dn, Shown, dr, lv, (j _).2] using t.blinds
  · simpa only [q, Passed, dr, lv, (j _).2] using t.passed l i
theorem Firm.commit (t : Firm C B) (j a J ch) : Firm C (B.sent C j (.commit a) J ch) :=
  t.same (fun _ => by simp [Rec.sent]) (fun _ => by simp [Rec.sent]) rfl (fun _ h => .inl h) rfl rfl rfl
theorem Firm.list (t : Firm C B) (j l J ch) : Firm C (B.sent C j (.list l) J ch) :=
  t.same (fun _ => by simp [Rec.sent]) (fun _ => by simp [Rec.sent]) rfl (fun _ h => .inl h) rfl rfl rfl
theorem Firm.test (t : Firm C B) {j v π r} (h : B.Strict (.test j v π) r) : Firm C (B.after C (.test j v π) r) :=
  t.same (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl (fun y e => e.imp id fun ⟨a, b⟩ => by rw [b]; exact h a) rfl rfl rfl

/-- The label is done after the message of an honest signer exactly if this message is the last one. -/
theorem done_insert {l : Label p} {j} {B' : Rec R} (w : B'.who l = insert j (B.who l)) : Done C B' l ↔ B.Last C l l.signers j := by
  simp only [Done, Rec.Last, w]
  refine ⟨fun h x hx => (mem_insert.1 (h.1 (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx), fun h => ⟨fun x hx => ?_, insert_ne_empty _ _⟩⟩
  by_cases e : x = j
  · exact e ▸ mem_insert_self _ _
  · exact mem_insert_of_mem (h (mem_erase.2 ⟨e, hx⟩))
theorem not_done {l : Label p} {j} (a : j ∈ l.signers) (b : j ∉ C) (c : j ∉ B.who l) : ¬ Done C B l := fun h => c (h.1 (mem_sdiff.2 ⟨a, b⟩))

theorem Firm.number (t : Firm C B) {j v J ch} (al : B.Allows C (.send j (.number v) J ch)) (hj : j ∈ v.list.signers)
    (early : ∀ u, numbered u = v → ¬ Done C B (.release u)) : Firm C (B.sent C j (.number v) J ch) := by
  set B' := B.sent C j (.number v) J ch
  have nd := not_done (l := .number v) hj al.1 al.2.1
  have no : v ∉ B.opened := fun h => nd ((t.opened v).1 h).1
  have wn (u) (e : u ≠ v) : B'.who (.number u) = B.who (.number u) := by simp [B', Rec.sent, e]
  have jn (u) (e : u ≠ v) : B'.jobs (.number u) = B.jobs (.number u) := by simp [B', Rec.sent, e]
  have wv : B'.who (.number v) = insert j (B.who (.number v)) := by simp [B', Rec.sent]
  have jv : B'.jobs (.number v) = some (J, ch) := by simp [B', Rec.sent]
  have wr (u) : B'.who (.release u) = B.who (.release u) := by simp [B', Rec.sent]
  have jr (u) : B'.jobs (.release u) = B.jobs (.release u) := by simp [B', Rec.sent]
  have op (u) : u ∈ B'.opened ↔ u ∈ B.opened ∨ u = v ∧ B.Last C (.number v) v.list.signers j ∧ v.toss = some J.coin := Iff.rfl
  have dv : Done C B' (.number v) ↔ B.Last C (.number v) v.list.signers j := done_insert wv
  have dn (u) (e : u ≠ v) : Done C B' (.number u) ↔ Done C B (.number u) := by simp only [Done, wn u e]
  have dr (u) : Done C B' (.release u) ↔ Done C B (.release u) := by simp only [Done, wr]
  have lv {J' ch' u i} (d : Done C B (.release u)) : B'.Live J' ch' u i ↔ B.Live J' ch' u i :=
    and_congr_left fun _ => (op _).trans ⟨fun h => h.resolve_right fun e => early u e.1 d, .inl⟩
  have sh (u i) : Shown C B' u i ↔ Shown C B u i := by
    simp only [Shown, dr, jr]; exact and_congr_right fun d => by simp only [lv d]
  refine ⟨fun u => ?_, fun i u h => ?_, fun κ h => ?_, fun a h => ?_, fun l i => ?_⟩
  · by_cases e : u = v
    · subst e; simp only [op, no, false_or, true_and, dv, jv, Option.mem_def, Option.some.injEq, exists_eq_left']
    · simp only [op, e, false_and, or_false, dn u e, jn u e]; exact t.opened u
  · obtain ⟨a, y, b, c⟩ := t.cleared i u h
    exact ⟨.inl a, y, by rw [jn _ fun e => no (e ▸ a)]; exact b, c⟩
  · rcases h with h | ⟨a, b, c⟩
    · obtain ⟨u, a, b⟩ := t.covers κ h; exact ⟨u, .inl a, b⟩
    · exact ⟨v, .inr ⟨rfl, a, b⟩, c⟩
  · rcases h with h | ⟨b, c, d⟩
    · rcases t.blinds a h with ⟨u, b, c, d⟩ | ⟨u, i, b, c⟩
      · have e : u ≠ v := fun e => nd (e ▸ b)
        exact .inl ⟨u, (dn u e).2 b, fun h => h.elim c fun x => e x.1, d⟩
      · exact .inr ⟨u, i, (sh u i).2 b, c⟩
    · exact .inl ⟨v, dv.2 b, fun h => h.elim no fun x => c x.2.2, d⟩
  · refine (t.passed l i).trans (exists_congr fun u => and_congr_right fun _ => ?_)
    simp only [Passed, dr, jr]; exact and_congr_right fun d => by simp only [lv d]

theorem Firm.release (t : Firm C B) {j v J ch} (al : B.Allows C (.send j (.release v) J ch)) (hj : j ∈ v.list.signers) :
    Firm C (B.sent C j (.release v) J ch) := by
  set B' := B.sent C j (.release v) J ch
  have nd := not_done (l := .release v) hj al.1 al.2.1
  have wn (u) : B'.who (.number u) = B.who (.number u) := by simp [B', Rec.sent]
  have jn (u) : B'.jobs (.number u) = B.jobs (.number u) := by simp [B', Rec.sent]
  have wr (u) (e : u ≠ v) : B'.who (.release u) = B.who (.release u) := by simp [B', Rec.sent, e]
  have jr (u) (e : u ≠ v) : B'.jobs (.release u) = B.jobs (.release u) := by simp [B', Rec.sent, e]
  have wv : B'.who (.release v) = insert j (B.who (.release v)) := by simp [B', Rec.sent]
  have jv : B'.jobs (.release v) = some (J, ch) := by simp [B', Rec.sent]
  have dv : Done C B' (.release v) ↔ B.Last C (.release v) v.list.signers j := done_insert wv
  have dn (u) : Done C B' (.number u) ↔ Done C B (.number u) := by simp only [Done, wn]
  have dr (u) (e : u ≠ v) : Done C B' (.release u) ↔ Done C B (.release u) := by simp only [Done, wr u e]
  have lv (J' ch' u i) : B'.Live J' ch' u i ↔ B.Live J' ch' u i := Iff.rfl
  refine ⟨fun u => ?_, fun i u h => ?_, t.covers, fun a h => ?_, fun l i => ?_⟩
  · rw [dn, jn]; exact t.opened u
  · rw [jn]; exact t.cleared i u h
  · rcases h with h | ⟨i, b, c⟩
    · rcases t.blinds a h with ⟨u, b, c, d⟩ | ⟨u, i, b, c⟩
      · exact .inl ⟨u, (dn u).2 b, c, d⟩
      · have e : u ≠ v := fun e => nd (e ▸ b.1)
        exact .inr ⟨u, i, ⟨(dr u e).2 b.1, b.2.1, by rw [jr u e]; exact b.2.2⟩, c⟩
    · exact .inr ⟨v, i, ⟨dv.2 b.2.1, b.1, _, jv, b.2.2⟩, c⟩
  · refine ⟨fun h => h.elim (fun h => ?_) fun ⟨k, a, b, c⟩ => ?_, fun ⟨u, a, b, c, y, d, e⟩ => ?_⟩
    · obtain ⟨u, a, b⟩ := (t.passed l i).1 h
      have e : u ≠ v := fun e => nd (e ▸ b.1)
      exact ⟨u, a, (dr u e).2 b.1, b.2.1, by rw [jr u e]; exact b.2.2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      exact ⟨v, rfl, dv.2 a.2.1, a.1, _, jv, a.2.2, b⟩
    · by_cases x : u = v
      · subst x a
        obtain rfl : y = (J, ch) := Option.some.inj (d.symm.trans jv)
        exact .inr ⟨i, ⟨c, dv.1 b, e.1⟩, e.2, rfl⟩
      · exact .inl ((t.passed l i).2 ⟨u, a, (dr u x).1 b, c, y, by rw [← jr u x]; exact d, e⟩)

end LargeTables.Wire.Ends
