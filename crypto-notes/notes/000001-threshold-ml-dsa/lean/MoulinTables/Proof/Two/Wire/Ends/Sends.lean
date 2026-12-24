import MoulinTables.Proof.Two.Wire.Ends.Kept

/-! # A message on a view, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (C : Finset p.Party) (g : Bytes → Out) (key : Key)

/-- Party `j` sends on the view `v`, and the book becomes `B'`. -/
structure Sends (s : State R) (B' : Book p) (V' : Vault p) (j : p.Party) (v : View p) (chals : List Chal) : Prop where
  (key' : B'.key = s.desk.book.key) (made : B'.made = s.desk.book.made) (committed : B'.committed = s.desk.book.committed)
  grown : Grown s.vault V'
  called : ∀ k w, w ∈ B'.called k ↔ w ∈ s.desk.book.called k ∨ k = j ∧ w = v
  lists : ∀ k m, B'.lists k m = if k = j ∧ m = v.list.coin then some ⟨v, v.steps.sum⟩ else s.desk.book.lists k m
  marks : ∀ k y, B'.mark k y ≠ none ↔ s.desk.book.mark k y ≠ none
  spent : ∀ k y, s.desk.book.mark k y = some .spent → B'.mark k y = some .spent
  names : ∀ y, Names v.list y → s.desk.book.mark j y ≠ none
  picked : Picked g key V' v chals
  toss : v.steps = [] → v.toss = 0
  own : j ∈ v.list.signers ∧ Formed v.list ∧ B'.mark j (.coin v.list.coin) = some .spent ∧ before v ∈ B'.called j ∧
    v.steps.sum ≤ v.list.positions.length ∧ ∀ n ∈ v.steps, 0 < n
  earlier : ∀ w ∈ s.desk.book.called j, w.list.coin = v.list.coin →
    w.list = v.list ∧ w.steps.length < v.steps.length ∧ w.steps <+: v.steps ∧ (w.steps ≠ [] → w.toss = v.toss)
/-- The state after the message. -/
abbrev after (s : State R) (B' : Book p) (V' : Vault p) : State R := { s with desk := { s.desk with book := B' }, vault := V' }

variable {C g key} {s : State R} {B' : Book p} {V' : Vault p} {j : p.Party} {v : View p} {chals : List Chal} {B : Board R}
theorem reads_label {a} : (labelOf v).Reads a ↔ Names v.list (.attempt a) := by
  unfold labelOf; split <;> simp [Label.Reads, Names, eq_comm]
theorem list_fixes {W : Desk R} {V : Vault p} {l : Listing p} {a} (h : Names l (.attempt a)) (c y) :
    (listJob key W V l c).fixes a = (commitJob key W V y a).fixes a := by
  simp [Job.fixes, listJob, commitJob, only, h]
theorem only_bits {T} {V : Vault p} (a t) : (only T (values (R := R) key V)).bit a t = 0 ∨ (only T (values (R := R) key V)).bit a t = 1 := by
  simp only [only, values]; split_ifs <;> simp
  exact em' _
namespace Sends
variable (h : Sends g key s B' V' j v chals)
include h
theorem stable : Stable s (after s B' V') :=
  ⟨fun _ => h.key', fun _ _ => rfl, fun _ _ => by rw [show (after s B' V').vault = V' from rfl, h.grown.1],
    fun _ _ => by rw [show (after s B' V').vault = V' from rfl, h.grown.1], h.grown.2, fun _ _ => rfl, h.made.ge, fun k y => (h.marks k y).2⟩
theorem fresh : v ∉ s.desk.book.called j := fun e => (h.earlier v e rfl).2.1.false
theorem kept (k : Kept C g key s) : Kept C g key (after s B' V') := by
  have up {i w} (e : w ∈ s.desk.book.called i) : w ∈ B'.called i := (h.called i w).2 (.inl e)
  refine ⟨h.key' ▸ k.keyed, fun i y e => ?_, ⟨fun i a e => ?_, h.committed ▸ k.committed.2⟩, fun i w e => ?_, fun i w w' e e' a => ?_,
    fun i n o e => ?_⟩
  · have := k.marks i y ((h.marks i y).1 e)
    exact ⟨this.1, h.made ▸ this.2.1, this.2.2.1, this.2.2.2.1, h.key' ▸ this.2.2.2.2⟩
  · exact ⟨h.committed ▸ (k.committed.1 i a e).1, (h.marks ..).2 (k.committed.1 i a e).2⟩
  · rcases (h.called i w).1 e with e | ⟨rfl, rfl⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, d, x⟩ := k.called i w e
      exact ⟨a₁, a₂, fun y z => (h.marks ..).2 (a₃ y z), h.spent _ _ a₄, a₅, up a₆, a₇, a₈, d, x.grown h.grown.2⟩
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.own
      exact ⟨a₁, a₂, fun y z => (h.marks ..).2 (h.names y z), a₃, h.toss, a₄, a₅, a₆, _, h.picked⟩
  · rcases (h.called i w).1 e with u | ⟨rfl, rfl⟩ <;> rcases (h.called i w').1 e' with u' | ⟨x, rfl⟩
    · exact k.chain i w w' u u' a
    · exact ⟨(h.earlier w (x ▸ u) a).1, fun _ => (h.earlier w (x ▸ u) a).2.2⟩
    · exact ⟨(h.earlier w' u' a.symm).1.symm, fun n => absurd (h.earlier w' u' a.symm).2.1 (by omega)⟩
    · exact ⟨rfl, fun _ => ⟨List.prefix_rfl, fun _ => rfl⟩⟩
  · replace e : B'.lists i n = some o := e
    rw [h.lists] at e
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      refine ⟨rfl, (h.called ..).2 (.inr ⟨rfl, rfl⟩), fun w e a => ?_, rfl⟩
      rcases (h.called i w).1 e with e | ⟨-, rfl⟩
      exacts [(h.earlier w e a).2.1.le, le_rfl]
    · obtain ⟨x, y, b, c⟩ := k.lists i n o e
      refine ⟨x, up y, fun w e z => ?_, c⟩
      rcases (h.called i w).1 e with e | ⟨rfl, rfl⟩
      exacts [b w e z, (a ⟨rfl, z.symm⟩).elim]

/-- The record of the board after the message. -/
theorem follows (i : Inv C g key s B) {M : Notes R} (hM : Joins B M j (labelOf v)) {B₁ : Board R} (who : B₁.who = M.who)
    (jobs : B₁.jobs = update B.jobs (labelOf v) (some (listJob key { s.desk with book := B' } V' v.list chals)))
    (bases : B₁.bases = if v.steps = [] then update B.bases v.list (some (listJob key { s.desk with book := B' } V' v.list [])) else B.bases)
    (last : B₁.last = update B.last j (update (B.last j) v.list.coin (some v))) (broken : B₁.broken = B.broken)
    (fixed : B₁.fixed = fun a => if (labelOf v).Reads a then some ((listJob key { s.desk with book := B' } V' v.list chals).fixes a) else B.fixed a)
    (coins : ∀ n, ∀ F ∈ B₁.coins n, F ∈ B.coins n ∨ n = v.list.coin ∧ F = (s.desk.at' (some (.coin n)), V'.coins n)) :
    Follows g key (after s B' V') B₁ := by
  obtain ⟨k, f⟩ := i
  have jb := h.stable.jobs k f
  have up {i w} (e : w ∈ s.desk.book.called i) : w ∈ B'.called i := (h.called i w).2 (.inl e)
  have now : v ∈ B'.called j := (h.called ..).2 (.inr ⟨rfl, rfl⟩)
  have wh (i l) : i ∈ B₁.who l ↔ i ∈ B.who l ∨ (i = j ∧ l = labelOf v) := by
    rw [who, hM]; by_cases e : l = labelOf v
    · subst e; simp [or_comm]
    · simp [e]
  have ne : B₁.who (labelOf v) ≠ ∅ := ne_empty_of_mem ((wh ..).2 (.inr ⟨rfl, rfl⟩))
  have same {l} (e : l ≠ labelOf v) : B₁.who l = B.who l := by rw [who, hM, update_of_ne e]
  refine ⟨broken ▸ f.whole, fun i a => ?_, fun i l => ?_, fun i w => ?_, fun i n => ⟨fun w e => ?_, fun o e => ?_⟩, fun l => ?_, fun l => ?_,
    fun a => ⟨fun F e => ?_, fun i w e z => ?_⟩, fun n F e => ?_⟩
  · rw [wh, ← f.commits]; unfold labelOf; split <;> simp
  · rw [wh, f.lists]; refine (or_congr_right (and_congr_right fun _ => ?_)).trans (h.called ..).symm
    obtain ⟨a, b, c⟩ := v
    unfold labelOf; split
    · next e => obtain rfl : c = [] := e; obtain rfl : b = 0 := h.toss rfl; simp
    · next e => simpa using fun _ _ => e
  · rw [wh, f.steps, show (after s B' V').desk.book = B' from rfl, h.called]
    unfold labelOf; split
    · next e => simp only [reduceCtorEq, and_false, or_false]; exact and_congr_right fun z => ⟨.inl, fun x => x.resolve_right fun y => z (y.2 ▸ e)⟩
    · next e =>
      simp only [Label.step.injEq]
      exact ⟨fun x => x.elim (fun y => ⟨y.1, .inl y.2⟩) fun y => ⟨y.2 ▸ e, .inr y⟩, fun x => x.2.imp (fun y => ⟨x.1, y⟩) id⟩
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
      · rw [update_of_ne e, same (by simpa [labelOf, z] using e)]; exact ⟨(f.bases l).1, jb.2.1 l⟩
    · rw [same (by simp [labelOf, z])]; exact ⟨(f.bases l).1, jb.2.1 l⟩
  · simp only [fixed, reads_label] at e
    split_ifs at e with z
    · exact ⟨(Option.some.inj e).symm.trans (list_fixes z ..), j, (h.marks ..).2 (h.names _ z)⟩
    · exact jb.2.2.1 a F e
  · simp only [fixed, reads_label]
    split_ifs with u
    · simp
    · exact (f.fixed a).2 i w (((h.called i w).1 e).resolve_right fun x => u (x.2 ▸ z)) z
  · rcases coins n F e with e | ⟨rfl, e⟩
    exacts [jb.2.2.2 n F e, ⟨e, j, (h.marks ..).2 (h.names _ (.inl rfl))⟩]
/-- A job that stands under the label is this job. -/
theorem job (i : Inv C g key s B) :
    B.jobs (labelOf v) = none ∨ B.jobs (labelOf v) = some (listJob key { s.desk with book := B' } V' v.list chals) := by
  cases e : B.jobs (labelOf v) with
  | none => exact .inl rfl
  | some J =>
    obtain ⟨a, b⟩ := (h.stable.jobs i.1 i.2).1 _ J e
    refine .inr (congrArg _ ?_)
    unfold labelOf at a b; split at a
    · next z =>
      rw [if_pos z] at b
      rw [a, b, List.eq_nil_of_length_eq_zero (l := chals) (by simpa [z] using h.picked.1)]; rfl
    · next z => rw [if_neg z] at b; rw [a, h.picked.unique b]; rfl
theorem fixes (i : Inv C g key s B) (a) (e : (labelOf v).Reads a) :
    B.fixed a = none ∨ B.fixed a = some ((listJob key { s.desk with book := B' } V' v.list chals).fixes a) := by
  cases z : B.fixed a with
  | none => exact .inl rfl
  | some F => exact .inr (congrArg _ (((h.stable.jobs i.1 i.2).2.2.1 a F z).1.trans (list_fixes (reads_label.1 e) ..).symm))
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
theorem listing_mark (B : Book p) (j l k y) : (B.listing j l).mark k y = if k = j then (if y = .coin l.coin then some .spent else
    if ∃ a ∈ l.positions.map (·.attempt), y = .attempt a then some (.listed l.coin) else B.mark j y) else B.mark k y := by
  show (B.setMarks j _).mark k y = _
  rw [setMarks_mark]; split_ifs <;> simp_all
theorem Lists.names {B : Book p} {l} (t : Lists B j l) (y) (e : Names l y) : B.mark j y = some .free := by
  rcases e with rfl | ⟨x, e, rfl⟩
  exacts [t.2.2.2.1, (t.2.2.2.2 x e).1]
theorem Kept.fresh (k : Kept C g key s) {l} (t : Lists s.desk.book j l) {w} (e : w ∈ s.desk.book.called j) : w.list.coin ≠ l.coin := fun a => by
  have := (k.called j w e).2.2.2.1
  rw [a, t.2.2.2.1] at this; cases this
theorem sends_list (k : Kept C g key s) {l : Listing p} (t : Lists s.desk.book j l) (hm : B'.mark = (s.desk.book.listing j l).mark)
    (hc : B'.called = (s.desk.book.listing j l).called) (hl : B'.lists = (s.desk.book.listing j l).lists) (h₁ : B'.made = s.desk.book.made)
    (h₂ : B'.committed = s.desk.book.committed) (h₃ : B'.key = s.desk.book.key) : Sends g key s B' s.vault j { list := l } [] := by
  have nm (y) (e : y = .coin l.coin ∨ ∃ a ∈ l.positions.map (·.attempt), y = .attempt a) : s.desk.book.mark j y = some .free :=
    t.names y (e.imp id fun ⟨a, u, z⟩ => let ⟨x, w, b⟩ := List.mem_map.1 u; ⟨x, w, b ▸ z⟩)
  refine ⟨h₃, h₁, h₂, .refl _, fun i w => hc ▸ send_called .., fun i m => hl ▸ send_lists .., fun i y => ?_, fun i y e => ?_,
    fun y e => by simp [t.names y e], ⟨rfl, nofun⟩, fun _ => rfl, ⟨t.2.1, t.1, by rw [hm, listing_mark]; simp, ?_, Nat.zero_le _, nofun⟩,
    fun w e a => (k.fresh t e a).elim⟩
  · rw [hm, listing_mark]
    split_ifs with a b c
    exacts [by simp [a, nm y (.inl b)], by simp [a, nm y (.inr c)], by rw [a], .rfl]
  · rw [hm, listing_mark]
    split_ifs with a b c
    exacts [rfl, by simp [a, nm y (.inr c)] at e, a ▸ e, e]
  · rw [hc]; exact (send_called ..).2 (.inr ⟨rfl, rfl⟩)
theorem list_allowed (i : Inv C g key s B) {l : Listing p} (t : Lists s.desk.book j l) (h : Sends g key s B' s.vault j { list := l } []) :
    let J := listJob key { s.desk with book := B' } s.vault l []
    B.Allows C (.send j (.list l) J) ∧ ∀ M, Joins B M j (.list l) → Inv C g key (after s B' s.vault) (B.note C M j (.list l) J) := by
  have nm : (listJob key { s.desk with book := B' } s.vault l []).setting.named (.coin l.coin) = s.desk.at' (some (.coin l.coin)) := if_pos (.inl rfl)
  refine ⟨⟨(h.unsent i).1, (h.unsent i).2, h.job i, only_bits, h.fixes i, t.2.1, t.1.within, t.1.size, t.1.short, t.1.apart, ?_, rfl,
    if_pos (.inl rfl), ?_, ?_⟩, fun M hM => ⟨h.kept i.1, h.follows i hM rfl rfl rfl rfl rfl rfl fun n F e => ?_⟩⟩
  · cases e : B.last j l.coin with
    | none => rfl
    | some w => exact (i.1.fresh t ((i.2.last j _).1 w e).1 ((i.2.last j _).1 w e).2).elim
  · cases e : B.bases l with
    | none => exact .inl rfl
    | some J => exact .inr (congrArg _ ((h.stable.jobs i.1 i.2).2.1 l J e))
  · cases e : B.coins l.coin with
    | none => exact .inl rfl
    | some F => exact .inr (congrArg _ (by rw [nm]; exact (i.2.coins _ F e).1))
  · by_cases z : n = l.coin
    · subst z
      simp only [Board.note, update_self, nm] at e
      exact .inr ⟨rfl, (Option.some.inj e).symm⟩
    · simp only [Board.note, update_of_ne z] at e; exact .inl e

/-! ## A later request -/
section
variable {n o toss more} {new' : List Chal}
theorem sends_step (k : Kept C g key s) (ho : s.desk.book.lists j n = some o) (st : Steps o more) (gr : Grown s.vault V') (hc : new'.length = more)
    (pk : ∀ i c, new'[i]? = some c → PickAt g key V' o.view.list (next o toss more).toss (o.sent + i) (some c))
    (hm : B'.mark = s.desk.book.mark) (hd : B'.called = (answered s.desk.book j n o toss more).called)
    (hl : B'.lists = (answered s.desk.book j n o toss more).lists) (h₁ : B'.made = s.desk.book.made)
    (h₂ : B'.committed = s.desk.book.committed) (h₃ : B'.key = s.desk.book.key) : ∃ c, Sends g key s B' V' j (next o toss more) c := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := k.lists j n o ho
  obtain ⟨b₁, b₂, b₃, b₄, b₅, -, -, b₆, old, b₇⟩ := k.called j _ a₂
  have len : old.length = o.sent := b₇.1.trans a₄.symm
  have tz : o.view.steps ≠ [] → (next o toss more).toss = o.view.toss := fun e => if_neg e
  refine ⟨old ++ new', h₃, h₁, h₂, gr, fun i w => hd ▸ send_called .., fun i m => ?_, fun i y => by rw [hm], fun i y e => hm ▸ e, b₃,
    ⟨?_, fun i hi => ?_⟩, by simp [next], ⟨b₁, b₂, hm ▸ b₄, ?_, ?_, fun m e => ?_⟩, fun w e a => ?_⟩
  · rw [hl, total_next, ← a₄, ← a₁]; exact send_lists ..
  · rw [total_next, List.length_append, len, hc, a₄]
  · rcases lt_or_ge i old.length with lo | lo
    · obtain ⟨x, x₁, y, y₁, y₂⟩ := b₇.2 i lo
      have ne : o.view.steps ≠ [] := fun z => by simp [b₇.1, z] at lo
      exact ⟨x, x₁, y, by rw [tz ne]; exact gr.2 _ _ y₁, by rw [List.getElem_append_left lo]; exact y₂⟩
    · have hi' : i < old.length + more := by simpa [hc] using hi
      have lt : i < o.view.list.positions.length := by have := st.1; omega
      have e : o.sent + (i - old.length) = i := by omega
      have := pk (i - old.length) _ (List.getElem?_eq_getElem (by omega)) o.view.list.positions[i] (by rw [e]; exact List.getElem?_eq_getElem lt)
      rw [e] at this
      rw [List.getElem_append_right lo]; exact ⟨_, List.getElem?_eq_getElem lt, this⟩
  · rw [before_next b₅, hd]; exact (send_called ..).2 (.inl a₂)
  · rw [total_next, ← a₄]; exact st.1
  · rcases List.mem_append.1 e with e | e
    exacts [b₆ m e, List.mem_singleton.1 e ▸ st.2]
  · have n₁ := a₃ w e (a.trans a₁)
    obtain ⟨c₀, c⟩ := k.chain j w _ e a₂ a
    obtain ⟨c₁, c₂⟩ := c n₁
    refine ⟨c₀, by simp [next]; omega, c₁.trans (List.prefix_append ..), fun z => (c₂ z).trans (tz fun u => z ?_).symm⟩
    exact List.eq_nil_of_length_eq_zero (by simpa [u] using n₁)
theorem Kept.base (k : Kept C g key s) : ∀ m, ∀ w ∈ s.desk.book.called j, w.steps.length ≤ m → ({ list := w.list } : View p) ∈ s.desk.book.called j := by
  intro m
  induction m with
  | zero => intro w e l; have := (k.called j w e).2.2.2.2.2.1; rwa [before, if_pos (by omega)] at this
  | succ m ih =>
    intro w e l
    have := (k.called j w e).2.2.2.2.2.1
    unfold before at this; split at this
    exacts [this, ih ⟨w.list, w.toss, w.steps.dropLast⟩ this (by simp; omega)]
theorem step_allowed (i : Inv C g key s B) (ho : s.desk.book.lists j n = some o) (st : Steps o more)
    (h : Sends g key s B' V' j (next o toss more) chals) :
    let v := next o toss more; let J := listJob key { s.desk with book := B' } V' v.list chals
    (Fresh C B j J (.step v) → B.Allows C (.send j (.step v) J)) ∧
      ∀ M, Joins B M j (.step v) → Inv C g key (after s B' V') (B.note C M j (.step v) J) := by
  intro v J
  obtain ⟨a₁, a₂, -, a₄⟩ := i.1.lists j n o ho
  obtain ⟨-, -, -, -, b₂, -⟩ := i.1.called j _ a₂
  have ne : v.steps ≠ [] := by simp [v, next]
  have lab : labelOf v = .step v := if_neg ne
  have bf : before v = o.view := before_next b₂ ..
  have dn : sent v = o.view.steps.sum := sent_next ..
  have tot : v.steps.sum = o.view.steps.sum + more := total_next ..
  have jb := h.stable.jobs i.1 i.2
  refine ⟨fun fr => ⟨(h.unsent i).1, lab ▸ (h.unsent i).2, lab ▸ h.job i, only_bits, lab ▸ h.fixes i, ne, ?_, by rw [bf]; simp [v, next], ?_,
    h.own.2.2.2.2.1, by have := st.2; omega, h.picked.1, fun J' e => ?_, fr⟩, fun M hM => ⟨h.kept i.1, ?_⟩⟩
  · rw [bf]; exact (i.2.last j _).2 o (a₁ ▸ ho)
  · cases e : B.bases v.list with
    | none => exact absurd ((i.2.bases _).1.1 e) (ne_empty_of_mem ((i.2.lists j _).2 (i.1.base _ o.view a₂ le_rfl)))
    | some J' => exact congrArg _ (jb.2.1 _ J' e)
  · rw [bf] at e
    have := (jb.1 _ J' e).2
    by_cases z : o.view.steps = []
    · rw [labelOf, if_pos z] at this
      rw [show J'.setting.chals = [] from this, dn]; simp [z]
    · rw [labelOf, if_neg z] at this
      have l₁ : J'.setting.chals.length = sent v := this.1.trans dn.symm
      rw [← l₁]
      exact h.picked.take this rfl (fun _ => (if_neg z).symm) (by rw [l₁, h.picked.1]; show _ ≤ v.steps.sum; omega)
  · exact h.follows (B₁ := B.note C M j (.step v) J) (M := M) i (by rwa [lab]) rfl (by rw [lab]; rfl) (if_neg ne).symm rfl rfl (by rw [lab]; rfl)
      fun _ _ e => .inl e
end

end MoulinTables.Two.Wire.Ends
