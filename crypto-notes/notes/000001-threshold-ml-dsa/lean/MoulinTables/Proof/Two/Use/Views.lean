import MoulinTables.Proof.Two.Use.Sound

/-! # Frazil in two rounds: views, and the positions that may be asked for -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {C C' : Finset p.Party}
namespace Book

/-- The view after one more request. -/
def next (o : Open p) (toss : Toss) (more : ℕ) : View p := ⟨o.view.list, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [more]⟩

structure Views (C : Finset p.Party) (B : Book p) : Prop where
  made : ∀ j y, B.mark j y ≠ none → y ∈ B.made
  called : ∀ j, ∀ v ∈ B.called j, j ∈ v.list.signers ∧ B.Joined j v.list ∧ (v.steps = [] → v = { list := v.list })
  before : ∀ j, ∀ v ∈ B.called j, ∀ s m, v.steps = s ++ [m] → s ≠ [] → ⟨v.list, v.toss, s⟩ ∈ B.called j
  opened : ∀ j n o, B.lists j n = some o → o.view ∈ B.called j ∧ o.sent = o.view.steps.sum ∧
    ∀ v ∈ B.called j, v.list.coin = n → v.steps.sum ≤ o.sent
  upper : ∀ n r, B.records n = some r → ∃ w, B.Agreed C w ∧ w.list = r.list ∧ r.ready.length = w.steps.sum
  lower : ∀ n r v, B.records n = some r → B.Agreed C v → v.list = r.list → v.toss = r.toss → v.steps.sum ≤ r.ready.length
  complete : ∀ l, Formed l → B.Agreed C { list := l } → ∃ r, B.records l.coin = some r ∧ r.list = l

variable {B : Book p}
theorem Views.first (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) : Views C ({} : Book p) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, fun l f a => ?_⟩
  obtain ⟨j, x, -, y⟩ := common ok hC f f
  exact (a j (mem_sdiff.2 ⟨x, fun z => y (hs z)⟩)).elim

/-- A change that keeps the views, and the lists and open positions of the records. -/
theorem Views.change (h : Views C B) (B' : Book p) (hc : B'.called = B.called) (hl : ∀ j n o, B'.lists j n = some o → B.lists j n = some o)
    (hm : ∀ j y, B'.mark j y ≠ none → y ∈ B'.made)
    (hr : ∀ n, (B'.records n).map (fun r => (r.list, r.toss, r.ready)) = (B.records n).map fun r => (r.list, r.toss, r.ready)) : Views C B' := by
  have A : B'.Agreed C = B.Agreed C := by funext v; simp [Agreed, hc]
  have down {n r} (e : B'.records n = some r) : ∃ t, B.records n = some t ∧ t.list = r.list ∧ t.toss = r.toss ∧ t.ready = r.ready := by
    simpa [e] using (hr n).symm
  refine ⟨hm, by simpa [Joined, hc] using h.called, hc ▸ h.before, fun j n o e => hc ▸ h.opened j n o (hl j n o e), fun n r e => ?_,
    fun n r v e => ?_, fun l f a => ?_⟩
  · obtain ⟨t, x, y, -, z⟩ := down e; rw [A, ← y, ← z]; exact h.upper n t x
  · obtain ⟨t, x, y, w, z⟩ := down e; rw [A, ← y, ← z, ← w]; exact h.lower n t v x
  · obtain ⟨t, x, y⟩ := h.complete l f (A ▸ a)
    obtain ⟨r, z, w, -⟩ : ∃ r, B'.records l.coin = some r ∧ r.list = t.list ∧ r.toss = t.toss ∧ r.ready = t.ready := by simpa [x] using hr l.coin
    exact ⟨r, z, w.trans y⟩
theorem Views.leave (h : Views C B) (j n keep) : Views C (B.leave j n keep) :=
  h.change _ rfl (fun _ _ _ => leave_lists B) (fun l y e => h.made l y fun z => by
    rw [leave_mark, if_neg (fun w => by simp [← w.1, z] at w)] at e; exact e z) fun _ => rfl

theorem send_called (B : Book p) (j n o l v) : v ∈ (B.send j n o).called l ↔ v ∈ B.called l ∨ l = j ∧ v = o.view := by
  by_cases e : l = j <;> simp [send, e, or_comm]
theorem agreed_send {j n o v} (hv : v ≠ o.view) : (B.send j n o).Agreed C v ↔ B.Agreed C v := by simp [Agreed, send_called, hv]
theorem Agreed.send {j n o v} (h : B.Agreed C v) : (B.send j n o).Agreed C v := fun l e => (send_called ..).2 (.inl (h l e))

/-- The facts on one party's views after it sends. -/
theorem Views.send (h : Views C B) {j n o} (h1 : j ∈ o.view.list.signers ∧ (B.send j n o).Joined j o.view.list ∧
      (o.view.steps = [] → o.view = { list := o.view.list }))
    (h2 : ∀ s m, o.view.steps = s ++ [m] → s ≠ [] → ⟨o.view.list, o.view.toss, s⟩ ∈ B.called j) (h3 : o.view.list.coin = n)
    (h4 : o.sent = o.view.steps.sum) (h5 : ∀ v ∈ B.called j, v.list.coin = n → v.steps.sum ≤ o.sent) {B' : Book p}
    (hm : B'.mark = B.mark) (hd : B'.made = B.made) (hc : B'.called = (B.send j n o).called) (hl : B'.lists = (B.send j n o).lists)
    (up : ∀ n r, B'.records n = some r → ∃ w, (B.send j n o).Agreed C w ∧ w.list = r.list ∧ r.ready.length = w.steps.sum)
    (lo : ∀ m r v, B'.records m = some r → (B.send j n o).Agreed C v → v.list = r.list → v.toss = r.toss → v.steps.sum ≤ r.ready.length)
    (co : ∀ l, Formed l → (B.send j n o).Agreed C { list := l } → ∃ r, B'.records l.coin = some r ∧ r.list = l) : Views C B' := by
  have A : B'.Agreed C = (B.send j n o).Agreed C := by funext v; simp [Agreed, hc]
  refine ⟨by rw [hm, hd]; exact h.made, fun l v e => ?_, fun l v e s m x y => ?_, fun l m t e => ?_, A ▸ up, A ▸ lo, A ▸ co⟩
  · rw [Joined, hc]; rw [hc, send_called] at e
    rcases e with e | ⟨rfl, rfl⟩
    exacts [⟨(h.called l v e).1, (send_called ..).2 (.inl (h.called l v e).2.1), (h.called l v e).2.2⟩, h1]
  · rw [hc, send_called] at e ⊢
    rcases e with e | ⟨rfl, rfl⟩
    exacts [.inl (h.before l v e s m x y), .inl (h2 s m x y)]
  · rw [hl, send_lists] at e; simp only [hc, send_called]
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z; obtain rfl := Option.some.inj e
      exact ⟨.inr ⟨rfl, rfl⟩, h4, fun v x y => x.elim (h5 v · y) fun w => by rw [w.2, h4]⟩
    · obtain ⟨a, b, c⟩ := h.opened l m t e
      exact ⟨.inl a, b, fun v x y => x.elim (c v · y) fun w => (z ⟨w.1, by rw [← y, w.2, h3]⟩).elim⟩

section
variable (h : Views C B) (s : B.Sound C C') {j : p.Party} {l : Listing p} (hj : j ∈ l.signers) (hc : B.mark j (.coin l.coin) = some .free)
  (ha : ∀ x ∈ l.positions, B.mark j (.attempt x.attempt) = some .free)
include h s hj hc ha
theorem Views.listed {B' : Book p} (hm : B'.mark = (B.listing j l).mark) (hd : B'.made = B.made) (hk : B'.called = (B.listing j l).called)
    (hl : B'.lists = (B.listing j l).lists)
    (hr : ¬ (B.listing j l).Agreed C { list := l } ∧ B'.records = B.records ∨ (B.listing j l).Agreed C { list := l } ∧ B.records l.coin = none ∧
      ∃ κ, B'.records = (B.note l.coin { list := l, toss := κ }).records) : Views C B' := by
  have old (v) (e : v ∈ B.called j) : v.list.coin ≠ l.coin := fun z => by simpa [z, hc] using (s.joined j _ (h.called j v e).2.1).1
  have hj' : j ∈ l.signers \ C := mem_sdiff.2 ⟨hj, s.honest j _ (hc ▸ Option.some_ne_none _)⟩
  unfold listing at *
  generalize hB : B.setMarks j _ = B₁ at *
  have h₁ : Views C B₁ := hB ▸ h.change _ rfl (fun _ _ _ => id) (fun k y e => by
    rw [setMarks_mark] at e; split_ifs at e with z; swap; · exact h.made k y e
    dsimp only at e; split_ifs at e with u w
    · exact h.made j y (by simp [u, hc])
    · obtain ⟨a, w, rfl⟩ := w; obtain ⟨x, w', rfl⟩ := List.mem_map.1 w; exact h.made j _ (by simp [ha x w'])
    · exact h.made j y e) fun _ => rfl
  have c₁ : B₁.called = B.called := hB ▸ rfl
  have r₁ : B₁.records = B.records := hB ▸ rfl
  refine h₁.send ⟨hj, (send_called ..).2 (.inr ⟨rfl, rfl⟩), fun _ => rfl⟩ (by simp) rfl rfl (fun v e z => (old v (c₁ ▸ e) z).elim) hm
    (hd.trans (hB ▸ rfl)) hk hl (fun n r e => ?_) (fun n r v e a x y => ?_) fun L f a => ?_
  all_goals rcases hr with ⟨no, hr⟩ | ⟨yes, no, κ, hr⟩ <;> first | rw [hr] at e | rw [hr]
  · obtain ⟨w, a, b⟩ := h₁.upper n r (r₁ ▸ e); exact ⟨w, a.send, b⟩
  · rw [note_records] at e; split_ifs at e
    · obtain rfl := Option.some.inj e; exact ⟨_, yes, rfl, rfl⟩
    · obtain ⟨w, a, b⟩ := h₁.upper n r (r₁ ▸ e); exact ⟨w, a.send, b⟩
  · exact h₁.lower n r v (r₁ ▸ e) ((agreed_send fun z : v = { list := l } => no (z ▸ a)).1 a) x y
  · by_cases z : v = { list := l }
    · simp [z]
    · rw [note_records] at e; split_ifs at e
      · obtain rfl := Option.some.inj e
        exact (old v (c₁ ▸ (agreed_send z).1 a j (x ▸ hj')) (congrArg _ x)).elim
      · exact h₁.lower n r v (r₁ ▸ e) ((agreed_send z).1 a) x y
  · exact r₁ ▸ h₁.complete L f ((agreed_send fun z : ({ list := L } : View p) = { list := l } => no (z ▸ a)).1 a)
  · by_cases z : L = l
    · exact ⟨_, (note_records ..).trans (if_pos (congrArg _ z)), z.symm⟩
    · obtain ⟨r, x, y⟩ := h₁.complete L f ((agreed_send fun w => z (congrArg View.list w)).1 a)
      exact ⟨r, (note_records ..).trans ((if_neg fun w => by simp [r₁, w, no] at x).trans (r₁ ▸ x)), y⟩
end

section
variable (h : Views C B) (s : B.Sound C C') {j n o} (ho : B.lists j n = some o) (toss : Toss) (more : ℕ)
include h s ho
/-- At a step that completes on the true coin, the record is that of the list and holds the positions sent before. -/
theorem Views.aligned {r} (hr : B.records n = some r) (ha : (B.send j n ⟨next o toss more, o.sent + more⟩).Agreed C (next o toss more))
    (ht : (next o toss more).toss = r.toss) : r.list = o.view.list ∧ r.ready.length = o.sent := by
  obtain ⟨oc, os, om⟩ := h.opened j n o ho
  obtain ⟨oi, oj⟩ := s.lists j n o ho
  have ag : B.Agreed C o.view := fun k e => by
    rcases (send_called ..).1 (ha k e) with x | ⟨rfl, -⟩; swap; · exact oc
    by_cases z : o.view.steps = []
    · rw [(h.called j _ oc).2.2 z]; exact (h.called k _ x).2.1
    · simpa [next, z] using h.before k _ x _ _ rfl z
  obtain ⟨t, x, y⟩ := h.complete _ (s.joined j _ oj).2 fun k e => (h.called k _ (ag k e)).2.1
  obtain rfl := Option.some.inj (hr.symm.trans (oi ▸ x))
  obtain ⟨w, a, b, c⟩ := h.upper n r hr
  refine ⟨y, le_antisymm (c ▸ om w (a j (mem_sdiff.2 ⟨by rw [b, y]; exact (h.called j _ oc).1,
    s.honest j _ ((s.joined j _ oj).1 ▸ Option.some_ne_none _)⟩)) (by rw [b, y, oi])) ?_⟩
  by_cases z : o.view.steps = []
  · simp [os, z]
  · exact os ▸ h.lower n r _ hr ag y.symm (by simpa [next, z] using ht)

theorem Views.step {B' : Book p} (hm : B'.mark = B.mark) (hd : B'.made = B.made)
    (hk : B'.called = (B.send j n ⟨next o toss more, o.sent + more⟩).called) (hl : B'.lists = (B.send j n ⟨next o toss more, o.sent + more⟩).lists)
    (hr : (∀ r, B.records n = some r → ¬ ((B.send j n ⟨next o toss more, o.sent + more⟩).Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss)) ∧
        B'.records = B.records ∨
      ∃ r c, B.records n = some r ∧ (B.send j n ⟨next o toss more, o.sent + more⟩).Agreed C (next o toss more) ∧ (next o toss more).toss = r.toss ∧
        c.length = more ∧ B'.records = (B.note n { r with ready := r.ready ++ c }).records) : Views C B' := by
  obtain ⟨oc, os, om⟩ := h.opened j n o ho
  obtain ⟨oi, oj⟩ := s.lists j n o ho
  have hj : j ∈ o.view.list.signers \ C := mem_sdiff.2 ⟨(h.called j _ oc).1, s.honest j _ ((s.joined j _ oj).1 ▸ Option.some_ne_none _)⟩
  have other {m r} (e : B.records m = some r) (x : (next o toss more).list = r.list) : m = n := by rw [← (s.records m r e).1, ← x]; exact oi
  refine h.send (o := ⟨next o toss more, o.sent + more⟩) ⟨(h.called j o.view oc).1, (send_called ..).2 (.inl oj), by simp [next]⟩ (fun t m e z => ?_) oi (by simp [next, os])
    (fun v e z => (om v e z).trans (Nat.le_add_right ..)) hm hd hk hl (fun m t e => ?_) (fun m t v e a x y => ?_) fun L f a => ?_
  · obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    simpa [next, z] using oc
  all_goals rcases hr with ⟨no, hr⟩ | ⟨r, c, r₁, r₂, r₃, r₄, hr⟩ <;> first | rw [hr] at e | rw [hr]
  · obtain ⟨w, a, b⟩ := h.upper m t e; exact ⟨w, a.send, b⟩
  · rw [note_records] at e; split_ifs at e
    · obtain rfl := Option.some.inj e
      obtain ⟨x, y⟩ := h.aligned s ho toss more r₁ r₂ r₃
      exact ⟨_, r₂, x.symm, by simp [next, y, r₄, os]⟩
    · obtain ⟨w, a, b⟩ := h.upper m t e; exact ⟨w, a.send, b⟩
  · by_cases z : v = next o toss more
    · subst z; exact (no t (other e x ▸ e) ⟨a, y⟩).elim
    · exact h.lower m t v e ((agreed_send z).1 a) x y
  · rw [note_records] at e; split_ifs at e with u
    · obtain rfl := Option.some.inj e
      obtain ⟨x', y'⟩ := h.aligned s ho toss more r₁ r₂ r₃
      rw [List.length_append, y', r₄]
      rcases (send_called ..).1 (a j (by rw [x, x']; exact hj)) with w | ⟨-, rfl⟩
      exacts [(om v w (by rw [x, x', oi])).trans (Nat.le_add_right ..), by simp [next, os]]
    · exact h.lower m t v e ((agreed_send fun z : v = next o toss more => u (other e (z ▸ x))).1 a) x y
  · exact h.complete L f ((agreed_send fun z => by simpa [next] using congrArg View.steps z).1 a)
  · obtain ⟨t, x, y⟩ := h.complete L f ((agreed_send fun z => by simpa [next] using congrArg View.steps z).1 a)
    rw [note_records]; split_ifs with u
    · obtain rfl := Option.some.inj (r₁.symm.trans (u ▸ x)); exact ⟨_, rfl, y⟩
    · exact ⟨t, x, y⟩
end
end Book

end MoulinTables.Two
