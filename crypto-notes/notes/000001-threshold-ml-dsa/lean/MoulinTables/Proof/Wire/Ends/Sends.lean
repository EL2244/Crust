import MoulinTables.Proof.Wire.Ends.Kept

/-! # A message on a view -/
noncomputable section
namespace MoulinTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (C : Finset p.Party) (g : Bytes → Out) (key : Key)

/-- Party `j` sends on the view `v`, and the book becomes `B'`. -/
structure Sends (s : State R) (B' : Book p) (V' : Vault p) (j : p.Party) (v : View p) (chals : List Chal) : Prop where
  loc : B'.Local C univ
  (key' : B'.key = s.desk.book.key) (made : B'.made = s.desk.book.made) (committed : B'.committed = s.desk.book.committed)
  grown : Grown s.vault V'
  called : ∀ k w, w ∈ B'.called k ↔ (k = j ∧ w = v) ∨ w ∈ s.desk.book.called k
  lists : ∀ k m, B'.lists k m = if k = j ∧ m = v.list.coin then some ⟨v, chals, done v⟩ else s.desk.book.lists k m
  marks : ∀ k y, B'.mark k y ≠ none ↔ s.desk.book.mark k y ≠ none
  names : ∀ y, Names v.list y → s.desk.book.mark j y ≠ none
  picked : Picked g key V' v chals
  toss : v.steps = [] → v.toss = 0
  replies : (v.steps.flatMap (·.1)).length = done v
  earlier : ∀ w ∈ s.desk.book.called j, w.list.coin = v.list.coin →
    w.steps.length < v.steps.length ∧ w.steps <+: v.steps ∧ (w.steps ≠ [] → w.toss = v.toss)
  body : ∀ i < done v, Released v i ∨ ∃ w ∈ s.body j v.list.coin i, w ∈ s.desk.book.called j ∧ w.list = v.list ∧ w.steps ≠ [] ∧ Released w i
/-- The state after the message. -/
abbrev after (s : State R) (B' : Book p) (V' : Vault p) (j : p.Party) (l : Label p) : State R :=
  { s with desk := { s.desk with book := B' }, vault := V', body := bodies s.body j l }

variable {C g key} {s : State R} {B' : Book p} {V' : Vault p} {j : p.Party} {v : View p} {chals : List Chal} {B : Board R}
namespace Sends
variable (h : Sends C g key s B' V' j v chals)
include h
theorem stable (l) : Stable s (after s B' V' j l) :=
  ⟨fun _ => h.key', fun _ _ => rfl, fun _ _ => by rw [show (after s B' V' j l).vault = V' from rfl, h.grown.1],
    fun _ _ => by rw [show (after s B' V' j l).vault = V' from rfl, h.grown.1], fun _ _ => by rw [show (after s B' V' j l).vault = V' from rfl, h.grown.1],
    h.grown.2, fun _ _ => rfl, h.made.ge, fun k y => (h.marks k y).2⟩
theorem fresh : v ∉ s.desk.book.called j := fun e => (h.earlier v e rfl).1.false
theorem kept (k : Kept C g key s) : Kept C g key (after s B' V' j (labelOf v)) := by
  have up {i w} (e : w ∈ s.desk.book.called i) : w ∈ B'.called i := (h.called i w).2 (.inr e)
  refine .of (h.key' ▸ k.keyed) h.loc (fun i y e => ?_) ⟨fun i a e => ?_, h.committed ▸ k.committed.2⟩ (fun i w e => ?_)
    (fun i w w' e e' a n => ?_) fun i n o e => ?_
  · have := k.marks i y ((h.marks i y).1 e)
    exact ⟨this.1, h.made ▸ this.2.1, this.2.2.1, this.2.2.2.1, h.key' ▸ this.2.2.2.2⟩
  · exact ⟨h.committed ▸ (k.committed.1 i a e).1, (h.marks ..).2 (k.committed.1 i a e).2⟩
  · rcases (h.called i w).1 e with ⟨rfl, rfl⟩ | e
    · exact ⟨fun y z => (h.marks ..).2 (h.names y z), h.toss, h.replies, _, h.picked⟩
    · obtain ⟨-, -, -, -, -, a, -, b, -, -, c, d, x⟩ := k.called i w e
      exact ⟨fun y z => (h.marks ..).2 (a y z), b, c, d, x.grown h.grown.2⟩
  · rcases (h.called i w).1 e with ⟨rfl, rfl⟩ | u <;> rcases (h.called i w').1 e' with ⟨x, rfl⟩ | u'
    · exact ⟨List.prefix_rfl, fun _ => rfl⟩
    · exact absurd (h.earlier w' u' a.symm).1 (by omega)
    · exact (h.earlier w (x ▸ u) a).2
    · exact (k.chain i w w' u u' a).2 n
  · replace e : B'.lists i n = some o := e
    rw [h.lists] at e
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      refine ⟨fun w e a => ?_, h.picked, rfl, fun t ht => ?_⟩
      · rcases (h.called i w).1 e with ⟨-, rfl⟩ | e
        exacts [le_rfl, (h.earlier w e a).1.le]
      · have ne : v.steps ≠ [] := fun z => by simp [done, z] at ht
        by_cases r : Released v t
        · exact ⟨v, by simp [labelOf, ne, bodies, r], (h.called ..).2 (.inl ⟨rfl, rfl⟩), rfl, ne, r⟩
        · obtain ⟨w, a, b, c⟩ := (h.body t ht).resolve_left r
          exact ⟨w, by simpa [labelOf, ne, bodies, r] using a, up b, c⟩
    · obtain ⟨x, -, b, c, d, -, y⟩ := k.lists i n o e
      refine ⟨fun w e z => ?_, c.grown h.grown.2, d, fun t ht => ?_⟩
      · rcases (h.called i w).1 e with ⟨rfl, rfl⟩ | e
        exacts [(a ⟨rfl, z.symm⟩).elim, b w e z]
      · obtain ⟨w, w₁, w₂, w₃⟩ := y t ht
        refine ⟨w, ?_, up w₂, w₃⟩
        unfold labelOf; split
        · exact w₁
        · simpa only [bodies, Option.mem_def, if_neg fun z : i = j ∧ n = v.list.coin ∧ Released v t => a ⟨z.1, z.2.1⟩] using w₁

/-- The record of the board after the message. -/
theorem follows (i : Inv C g key s B) {M : Notes R} (hM : Joins B M j (labelOf v)) {B₁ : Board R} (who : B₁.who = M.who)
    (jobs : B₁.jobs = update B.jobs (labelOf v) (some (listJob key { s.desk with book := B' } V' v.list chals)))
    (bases : B₁.bases = if v.steps = [] then update B.bases v.list (some (listJob key { s.desk with book := B' } V' v.list [])) else B.bases)
    (last : B₁.last = update B.last j (update (B.last j) v.list.coin (some v)))
    (masked : ∀ k, ∀ κ ∈ B₁.masked k, κ ∈ B.masked k ∨ k = j ∧ ∃ i, Masked v i ∧ (position v i).kit = κ) :
    Follows g key (after s B' V' j (labelOf v)) B₁ := by
  obtain ⟨k, f⟩ := i
  have jb := (h.stable (labelOf v)).jobs k f
  have up {i w} (e : w ∈ s.desk.book.called i) : w ∈ B'.called i := (h.called i w).2 (.inr e)
  have now : v ∈ B'.called j := (h.called ..).2 (.inl ⟨rfl, rfl⟩)
  have wh (i l) : i ∈ B₁.who l ↔ (i = j ∧ l = labelOf v) ∨ i ∈ B.who l := by
    rw [who, hM]; by_cases e : l = labelOf v
    · subst e; simp
    · simp [e]
  have ne : B₁.who (labelOf v) ≠ ∅ := ne_empty_of_mem ((wh ..).2 (.inl ⟨rfl, rfl⟩))
  have same {l} (e : l ≠ labelOf v) : B₁.who l = B.who l := by rw [who, hM, update_of_ne e]
  refine ⟨fun i a => ?_, fun i l => ?_, fun i w => ?_, fun i n => ⟨fun w e => ?_, fun o e => ?_⟩, fun i κ e => ?_, fun l => ?_, fun l => ?_⟩
  · rw [wh, ← f.commits]; unfold labelOf; split <;> simp
  · rw [wh, f.lists]; refine (or_congr_left (and_congr_right fun _ => ?_)).trans (h.called ..).symm
    obtain ⟨a, b, c⟩ := v
    unfold labelOf; split
    · next e => obtain rfl : c = [] := e; obtain rfl : b = 0 := h.toss rfl; simp
    · next e => simpa using fun _ _ => e
  · rw [wh, f.steps, show (after s B' V' j (labelOf v)).desk.book = B' from rfl, h.called]
    unfold labelOf; split
    · next e => simp only [reduceCtorEq, and_false, false_or]; exact and_congr_right fun z => ⟨.inr, fun x => x.resolve_left fun y => z (y.2 ▸ e)⟩
    · next e =>
      simp only [Label.step.injEq]
      exact ⟨fun x => x.elim (fun y => ⟨y.2 ▸ e, .inl y⟩) fun y => ⟨y.1, .inr y.2⟩, fun x => x.2.imp id fun y => ⟨x.1, y⟩⟩
  · rw [last] at e
    by_cases a : i = j ∧ n = v.list.coin
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl : v = w := by simpa using e
      exact ⟨now, rfl⟩
    · have : w ∈ B.last i n := by
        by_cases b : i = j
        · subst b; simpa [update_of_ne fun z => a ⟨rfl, z⟩] using e
        · simpa [update_of_ne b] using e
      exact ((f.last i n).1 w this).imp up id
  · replace e : B'.lists i n = some o := e
    rw [h.lists] at e; rw [last]
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      simp
    · rw [← (f.last i n).2 o e]
      by_cases b : i = j
      · subst b; simp [update_of_ne fun z => a ⟨rfl, z⟩]
      · simp [update_of_ne b]
  · rcases masked i κ e with a | ⟨rfl, a⟩
    · obtain ⟨w, b, c⟩ := f.masked i κ a; exact ⟨w, up b, c⟩
    · exact ⟨v, now, a⟩
  · by_cases e : l = labelOf v
    · subst e
      refine ⟨by simp [jobs, ne], fun J e => ?_⟩
      obtain rfl : listJob key { s.desk with book := B' } V' v.list chals = J := by simpa [jobs] using e
      unfold labelOf; split
      · next z => exact ⟨rfl, List.eq_nil_of_length_eq_zero (l := chals) (by simpa [z] using h.picked.1)⟩
      · exact ⟨rfl, h.picked⟩
    · rw [jobs, update_of_ne e, same e]; exact ⟨(f.jobs l).1, jb.1 l⟩
  · rw [bases]
    split_ifs with z
    · by_cases e : l = v.list
      · subst e
        refine ⟨by simpa [labelOf, z] using ne, fun J e => ?_⟩
        exact (by simpa using e : _ = J).symm
      · rw [update_of_ne e, same (by simpa [labelOf, z] using e)]; exact ⟨(f.bases l).1, jb.2 l⟩
    · rw [same (by simp [labelOf, z])]; exact ⟨(f.bases l).1, jb.2 l⟩
/-- A job that stands under the label is this job. -/
theorem job (i : Inv C g key s B) :
    B.jobs (labelOf v) = none ∨ B.jobs (labelOf v) = some (listJob key { s.desk with book := B' } V' v.list chals) := by
  cases e : B.jobs (labelOf v) with
  | none => exact .inl rfl
  | some J =>
    obtain ⟨a, b⟩ := ((h.stable (labelOf v)).jobs i.1 i.2).1 _ J e
    refine .inr (congrArg _ ?_)
    unfold labelOf at a b; split at a
    · next z =>
      rw [if_pos z] at b
      rw [a, b, List.eq_nil_of_length_eq_zero (l := chals) (by simpa [z] using h.picked.1)]; rfl
    · next z => rw [if_neg z] at b; rw [a, h.picked.unique b]; rfl
theorem unsent (i : Inv C g key s B) : j ∉ C ∧ j ∉ B.who (labelOf v) := by
  refine ⟨(mem_sdiff.1 (i.1.marks j _ (h.names _ (.inl rfl))).1).2, fun e => h.fresh ?_⟩
  unfold labelOf at e; split at e
  · next z =>
    have := (i.2.lists j _).1 e
    obtain ⟨a, b, c⟩ := v
    obtain rfl : c = [] := z
    obtain rfl : b = 0 := h.toss rfl
    exact this
  · exact ((i.2.steps j v).1 e).2
end Sends

/-! ## List -/
theorem sends_list (k : Kept C g key s) {l : Listing p} (t : s.desk.book.Lists j l) (hm : B'.mark = (s.desk.book.listed j l).mark)
    (hc : B'.called = (s.desk.book.listed j l).called) (hl : B'.lists = (s.desk.book.listed j l).lists) (h₁ : B'.made = s.desk.book.made)
    (h₂ : B'.committed = s.desk.book.committed) (h₃ : B'.key = s.desk.book.key) : Sends C g key s B' s.vault j l.base [] := by
  refine ⟨local_congr (k.loc.list t) hm hc hl h₁ h₂, h₃, h₁, h₂, .refl _, fun i w => hc ▸ listed_called .., fun i m => hl ▸ send_lists ..,
    fun i y => ?_, fun y e => ?_, ⟨rfl, nofun⟩, fun _ => rfl, rfl, fun w e a => (k.loc.fresh t e a).elim, nofun⟩
  · have := t.coin; have := t.items y; rw [hm, listed_mark]; grind
  · rcases e with rfl | e
    exacts [by simp [t.coin], by simp [t.items y e]]
theorem list_allowed (i : Inv C g key s B) {l : Listing p} (t : s.desk.book.Lists j l) (h : Sends C g key s B' s.vault j l.base []) :
    let J := listJob key { s.desk with book := B' } s.vault l []
    B.Allows C (.send j (.list l) J) ∧ ∀ M, Joins B M j (.list l) → Inv C g key (after s B' s.vault j (.list l)) (B.note M j (.list l) J) := by
  refine ⟨⟨(h.unsent i).1, (h.unsent i).2, h.job i, t.signs, t.valid.2.1, t.valid.2.2.2.1, t.valid.2.2.2.2, ?_, rfl, ⟨if_pos rfl, fun κ b => ?_⟩, ?_⟩,
    fun M hM => ⟨h.kept i.1, h.follows i hM rfl rfl rfl rfl fun _ _ e => .inl e⟩⟩
  · cases e : B.last j l.coin with
    | none => rfl
    | some w => exact (i.1.loc.fresh t ((i.2.last j _).1 w e).1 ((i.2.last j _).1 w e).2).elim
  · simp only [listJob, values]; split_ifs <;> simp
    exact em' _
  · cases e : B.bases l with
    | none => exact .inl rfl
    | some J => exact .inr (congrArg _ (((h.stable (.list l)).jobs i.1 i.2).2 l J e))

/-! ## A later request -/
section
variable {n o toss reply more} {new' : List Chal}
theorem sends_step (k : Kept C g key s) (ho : s.desk.book.lists j n = some o) (st : Steps o reply more) (gr : Grown s.vault V') (hc : new'.length = more)
    (pk : ∀ i c, new'[i]? = some c → PickAt g key V' o.view.list (next o toss reply more).toss (o.chals.length + i) (some c))
    (hm : B'.mark = (s.desk.book.stepped j n o toss reply more new').mark) (hd : B'.called = (s.desk.book.stepped j n o toss reply more new').called)
    (hl : B'.lists = (s.desk.book.stepped j n o toss reply more new').lists) (h₁ : B'.made = s.desk.book.made)
    (h₂ : B'.committed = s.desk.book.committed) (h₃ : B'.key = s.desk.book.key) :
    Sends C g key s B' V' j (next o toss reply more) (o.chals ++ new') := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := k.lists j n o ho
  obtain ⟨-, -, -, -, -, b₁, -, b₂, -, -, b₃, -⟩ := k.called j _ a₂
  have len : o.chals.length = o.view.total := a₄.1
  have tz : o.view.steps ≠ [] → (next o toss reply more).toss = o.view.toss := fun e => if_neg e
  refine ⟨local_congr (k.loc.step ho st.2.1 hc) hm hd hl h₁ h₂, h₃, h₁, h₂, gr, fun i w => hd ▸ stepped_called .., fun i m => ?_,
    fun i y => ?_, b₁, ⟨?_, fun i hi => ?_⟩, by simp, ?_, fun w e a => ?_, fun i hi => ?_⟩
  · rw [hl, done_next, ← len, a₁]; exact send_lists ..
  · rw [hm, stepped_mark]
    split_ifs with e
    · obtain ⟨rfl, x, e, rfl⟩ := e
      obtain ⟨t, -, -, e⟩ := mem_new.1 e
      simpa using b₁ _ (.inr (Listing.mem_items.2 ⟨t, Listing.at_kit e⟩))
    · rfl
  · exact (List.length_append.trans (by rw [len, hc])).trans (total_next o toss reply more).symm
  · rcases lt_or_ge i o.chals.length with lo | lo
    · obtain ⟨y, y₁, y₂⟩ := a₄.2 i lo
      have ne : o.view.steps ≠ [] := fun z => by simp [len, View.total, z] at lo
      exact ⟨y, by rw [tz ne]; exact gr.2 _ _ y₁, by rw [List.getElem_append_left lo]; exact y₂⟩
    · have hi' : i < o.chals.length + more := by simpa [hc] using hi
      have := pk (i - o.chals.length) _ (List.getElem?_eq_getElem (by omega)) (position o.view i)
        (by rw [Nat.add_sub_cancel' lo]; exact position_at (hi'.trans_le st.2.1))
      rw [Nat.add_sub_cancel' lo] at this
      rw [List.getElem_append_right lo]; exact this
  · have := done_le o.view; have := st.1
    rw [done_next]; simp only [List.flatMap_append, List.length_append, b₃, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  · have n₁ := a₃ w e (a.trans a₁)
    obtain ⟨c₁, c₂⟩ := (k.chain j w _ e a₂ a).2 n₁
    refine ⟨by simp; omega, c₁.trans (List.prefix_append ..), fun z => (c₂ z).trans (tz fun u => z ?_).symm⟩
    exact List.eq_nil_of_length_eq_zero (by simpa [u] using n₁)
  · by_cases lo : i < o.sent
    · exact .inr (a₁ ▸ a₇ i lo)
    · exact .inl ⟨by rw [sent_next]; omega, hi⟩
theorem step_allowed (i : Inv C g key s B) (ho : s.desk.book.lists j n = some o) (st : Steps o reply more)
    (h : Sends C g key s B' V' j (next o toss reply more) chals) :
    let v := next o toss reply more; let J := listJob key { s.desk with book := B' } V' v.list chals
    B.Allows C (.send j (.step v) J) ∧ ∀ M, Joins B M j (.step v) → Inv C g key (after s B' V' j (.step v)) (B.note M j (.step v) J) := by
  intro v J
  obtain ⟨a₁, a₂, -, a₄, a₅, a₆, -⟩ := i.1.lists j n o ho
  obtain ⟨-, -, -, -, -, -, -, b₂, -⟩ := i.1.called j _ a₂
  have ne : v.steps ≠ [] := by simp [v]
  have lab : labelOf v = .step v := if_neg ne
  have bf : before v = o.view := before_next b₂ ..
  have len : o.chals.length = o.view.total := a₄.1
  have dn : done v = o.view.total := done_next ..
  have tot : v.total = o.view.total + more := total_next ..
  have jb := (h.stable (.step v)).jobs i.1 i.2
  refine ⟨⟨(h.unsent i).1, lab ▸ (h.unsent i).2, lab ▸ h.job i, ne, ?_, by rw [bf]; simp [v], ?_, tot.trans_le (len ▸ st.2.1), h.picked.1,
    fun J' e => ?_, h.replies, ?_, fun t m e => ?_⟩, fun M hM => ⟨lab ▸ h.kept i.1, ?_⟩⟩
  · rw [bf]; exact (i.2.last j _).2 o (a₁ ▸ ho)
  · cases e : B.bases v.list with
    | none => exact absurd ((i.2.bases _).1.1 e) (ne_empty_of_mem ((i.2.lists j _).2 (i.1.loc.called j _ a₂).2.2.2.1))
    | some J' => exact congrArg _ (jb.2 _ J' e)
  · rw [bf] at e
    have := (jb.1 _ J' e).2
    by_cases z : o.view.steps = []
    · rw [labelOf, if_pos z] at this
      rw [show J'.setting.chals = [] from this, dn]; simp [View.total, z]
    · rw [labelOf, if_neg z] at this
      have l₁ : J'.setting.chals.length = done v := this.1.trans dn.symm
      rw [← l₁]
      exact h.picked.take this rfl (fun _ => (if_neg z).symm) (by rw [l₁, h.picked.1]; exact done_le v)
  · have := st.1; have := st.2.2; have : sent v = done o.view := sent_next ..
    show _ ∨ done v < v.total
    omega
  · obtain ⟨w, w₁, u, w₂, w₃⟩ := i.2.masked j _ e
    obtain ⟨x, x₁, x₂⟩ := i.1.masked j w u w₁ w₂
    have := a₆ t (by have := m.1; omega) (by have : t < v.total := m.2; have := st.2.1; omega)
    rw [w₃, show position v t = position o.view t from rfl, Option.mem_def, this] at x₁
    rcases x₂ with rfl | rfl <;> cases x₁
  · have := h.follows (B₁ := B.note M j (.step v) J) (M := M) i (by rwa [lab]) rfl (by rw [lab]; rfl) (if_neg ne).symm rfl ?_
    · rwa [lab] at this
    intro k κ e
    by_cases z : k = j
    · subst z
      simp only [Board.note, update_self] at e
      exact e.imp id fun e => ⟨rfl, e⟩
    · simp only [Board.note, update_of_ne z] at e; exact .inl e
end

end MoulinTables.Wire.Ends
