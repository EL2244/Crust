import OutsideTables.Proof.Use.Moves

/-! # What holds of the signers' memory under every gate and on all replies -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile}
namespace Book
variable (Cs : Finset p.Holder) (B : Book p)

/-- The salt of `j` in the request of `b` is used up, so `j` does not join this name again. -/
def Past (j : p.Holder) (b : Name) : Prop :=
  ∃ x, B.orders b = some x ∧ x.Fits ∧ j ∈ x.signers ∧ j ∉ Cs ∧ x.salt j ≤ B.salts j ∧ B.newest j ≠ some (x.salt j)
/-- The item is one of its batch, which `j` does not take again. -/
def Held (j : p.Holder) (y : Item) : Prop := B.Past Cs j (batch y) ∧ batch y ∉ B.live j ∧ ∃ x, B.orders (batch y) = some x ∧ x.Has (batch y) y
/-- A list on which `j` has called. -/
structure Called (j : p.Holder) (l : Listing p) : Prop where
  (valid : l.Valid) (coin : B.Held Cs j (.coin l.coin)) (set : B.setOf (.coin l.coin) = some l.signers) (spent : B.mark j (.coin l.coin) = .spent)
  (items : ∀ y ∈ l.items, B.Held Cs j y ∧ B.setOf y = some l.signers) (sealed : l.sealed = (B.kept j (batch (.coin l.coin))).2 l.coin.unpair.2)
/-- The record of an open list. -/
structure Opened (j : p.Holder) (n : Name) (o : Open p) : Prop where
  (coin : o.list.coin = n) (called : .list o.list ∈ B.called j) (length : o.picks.length ≤ o.list.positions.length)
  masks : ∀ i π, .mask o.list i π ∈ B.called j ↔ o.picks[i]? = some π
  told : ∀ i, o.told i ≠ none → i < o.picks.length
  answers : ∀ i π v, .answer o.list i π v ∈ B.called j ↔ i ∈ o.answered ∧ o.picks[i]? = some π ∧ o.told i = some v
  answered : ∀ i ∈ o.answered, o.told i ≠ none ∧ (i = 0 ∨ i - 1 ∈ o.refused)
  refused : ∀ i ∈ o.refused, i ∈ o.answered
  marks : ∀ i < o.list.positions.length, B.mark j (.attempt (o.list.at i).attempt) = (if i ∈ o.answered then .spent else .listed n) ∧
    B.mark j (.kit (o.list.at i).kit) = if i ∈ o.answered then .spent else if i < o.picks.length then .masked n else .listed n
structure Local : Prop where
  newest : ∀ j s, B.newest j = some s → s ≤ B.salts j ∧ j ∉ Cs
  live : ∀ j, ∀ b ∈ B.live j, B.Past Cs j b
  marks : ∀ j y, B.mark j y ≠ .spent → B.Held Cs j y
  holds : ∀ j n y, B.In j n y → ∃ o, B.lists j n = some o ∧ y ∈ o.list.items
  listed : ∀ j l, .list l ∈ B.called j → B.Called Cs j l
  once : ∀ j l l', .list l ∈ B.called j → .list l' ∈ B.called j → l.coin = l'.coin → l = l'
  opened : ∀ j n o, B.lists j n = some o → B.Opened j n o
  masked : ∀ j l i π, .mask l i π ∈ B.called j → .list l ∈ B.called j ∧ i < l.positions.length ∧
    (B.mark j (.kit (l.at i).kit) = .masked l.coin ∨ B.mark j (.kit (l.at i).kit) = .spent)
  answered : ∀ j l i π v, .answer l i π v ∈ B.called j → .mask l i π ∈ B.called j ∧ B.mark j (.attempt (l.at i).attempt) = .spent ∧
    B.mark j (.kit (l.at i).kit) = .spent
  oneMask : ∀ j l i π l' i' π', .mask l i π ∈ B.called j → .mask l' i' π' ∈ B.called j → (l.at i).kit = (l'.at i').kit → View.mask l i π = .mask l' i' π'
  oneAnswer : ∀ j l i π v l' i' π' v', .answer l i π v ∈ B.called j → .answer l' i' π' v' ∈ B.called j → (l.at i).attempt = (l'.at i').attempt →
    View.answer l i π v = .answer l' i' π' v'

/-- What no move undoes. -/
structure Stays (B' : Book p) : Prop where
  orders : ∀ b x, B.orders b = some x → B'.orders b = some x
  past : ∀ j b, B.Past Cs j b → B'.Past Cs j b
  gone : ∀ j b, B.Past Cs j b → b ∉ B.live j → b ∉ B'.live j ∧ B'.kept j b = B.kept j b ∧ ∀ a, a.unpair.1 = b → B'.took j a = B.took j a
  spent : ∀ j y, B.Held Cs j y → B.mark j y = .spent → B'.mark j y = .spent
  called : ∀ j v, v ∈ B.called j → v ∈ B'.called j
variable {Cs B} {B' : Book p} {j k : p.Holder} {n m : Name} {o : Open p} {y : Item} {l : Listing p}
theorem Stays.held (h : B.Stays Cs B') (a : B.Held Cs j y) : B'.Held Cs j y :=
  ⟨h.past _ _ a.1, (h.gone _ _ a.1 a.2.1).1, a.2.2.imp fun _ e => ⟨h.orders _ _ e.1, e.2⟩⟩
theorem Stays.setOf (h : B.Stays Cs B') {S} (a : B.setOf y = some S) : B'.setOf y = some S := by
  obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 a
  simp [Book.setOf, h.orders _ _ e]
theorem Stays.call (h : B.Stays Cs B') (a : B.Called Cs j l) : B'.Called Cs j l :=
  ⟨a.valid, h.held a.coin, h.setOf a.set, h.spent _ _ a.coin a.spent, fun y e => ⟨h.held (a.items y e).1, h.setOf (a.items y e).2⟩,
    by rw [(h.gone _ _ a.coin.1 a.coin.2.1).2.1, a.sealed]⟩
theorem Stays.agreed (h : B.Stays Cs B') {v} (a : B.Agreed Cs l v) : B'.Agreed Cs l v := fun j e => h.called j v (a j e)
/-- The set of a held item has `T` members, and `j` is an honest one. -/
theorem Held.signs (a : B.Held Cs j y) {S} (e : B.setOf y = some S) : j ∈ S \ Cs ∧ #S = p.T := by
  obtain ⟨x, e₁, f, s, c, -⟩ := a.1
  obtain rfl : x.signers = S := by simpa [Book.setOf, e₁] using e
  exact ⟨mem_sdiff.2 ⟨s, c⟩, f.1⟩
theorem Called.signs (a : B.Called Cs j l) : j ∈ l.signers \ Cs ∧ #l.signers = p.T := a.coin.signs a.set

/-! ## Fields after the basic changes -/
@[simp] theorem setMarks_mark (f) : (B.setMarks j f).mark k y = if k = j then f y else B.mark k y := by by_cases e : k = j <;> simp [setMarks, e]
@[simp] theorem put_lists : (B.put j n o).lists k m = if k = j ∧ m = n then some o else B.lists k m := by
  by_cases e : k = j <;> simp [put, e, update_apply]
@[simp] theorem calls_called {v u} : u ∈ (B.calls j v).called k ↔ (k = j ∧ u = v) ∨ u ∈ B.called k := by by_cases e : k = j <;> simp [calls, e]
theorem leave_mark (keep) : (B.leave j n keep).mark k y = if k = j ∧ B.In j n y then (if keep y then .free else .spent) else B.mark k y := by
  show (B.setMarks j _).mark k y = _; rw [setMarks_mark]; by_cases e : k = j <;> simp [e]
theorem leave_lists (keep) : (B.leave j n keep).lists k m = if k = j ∧ m = n then none else B.lists k m := by
  by_cases e : k = j <;> simp [leave, e, update_apply]
theorem note_records {r} : (B.note n r).records m = if m = n then some r else B.records m := by simp [note, update_apply]

/-- A move that keeps requests, salts and what was taken. -/
theorem Stays.of_marks (a : B'.orders = B.orders) (b : B'.salts = B.salts) (c : B'.newest = B.newest) (d : B'.live = B.live) (e : B'.kept = B.kept)
    (f : B'.took = B.took) (g : ∀ j y, B.mark j y = .spent → B'.mark j y = .spent) (h : ∀ j v, v ∈ B.called j → v ∈ B'.called j) : B.Stays Cs B' :=
  ⟨a ▸ fun _ _ => id, fun _ _ => by simp only [Past, a, b, c]; exact id, fun _ _ _ => by simp only [d, e, f]; exact fun x => ⟨x, trivial, fun _ _ => trivial⟩,
    fun j y _ => g j y, h⟩
/-- A move that keeps marks, lists and views. -/
theorem Local.of_stays (h : B.Local Cs) (s : B.Stays Cs B') (a : B'.mark = B.mark) (b : B'.lists = B.lists) (c : B'.called = B.called)
    (d : ∀ j s, B'.newest j = some s → s ≤ B'.salts j ∧ j ∉ Cs) (e : ∀ j, ∀ b ∈ B'.live j, B'.Past Cs j b) : B'.Local Cs := by
  refine ⟨d, e, fun j y z => s.held (h.marks j y (a ▸ z)), by simpa only [In, a, b] using h.holds, fun j l z => s.call (h.listed j l (c ▸ z)),
    c ▸ h.once, fun j n o z => ?_, by simpa only [a, c] using h.masked, by simpa only [a, c] using h.answered, c ▸ h.oneMask, c ▸ h.oneAnswer⟩
  have := h.opened j n o (b ▸ z)
  exact ⟨this.coin, c ▸ this.called, this.length, c ▸ this.masks, this.told, c ▸ this.answers, this.answered, this.refused, a ▸ this.marks⟩
/-- Each item of an open list is held by it or spent. -/
theorem Opened.bound (h : B.Opened j n o) (a : y ∈ o.list.items) : B.In j n y ∨ B.mark j y = .spent := by
  obtain ⟨i, hi, rfl | rfl⟩ := Listing.mem_items.1 a <;> have := h.marks i hi <;> grind [In]
/-- A move of `j` on marks alone, which touches no item of an open list but those of `n`, no spent item and no masked kit but to spend it. -/
theorem Local.remark (h : B.Local Cs) (s : B.Stays Cs B') (a : ∀ k, k ≠ j → B'.mark k = B.mark k) (c : B'.called = B.called)
    (d : ∀ j s, B'.newest j = some s → s ≤ B'.salts j ∧ j ∉ Cs) (e : ∀ j, ∀ b ∈ B'.live j, B'.Past Cs j b)
    (b : ∀ k m o, B'.lists k m = some o → B.lists k m = some o ∧ ∀ y ∈ o.list.items, B'.mark k y = B.mark k y)
    (f : ∀ y, B'.mark j y ≠ .spent → B'.Held Cs j y) (g : ∀ m y, B'.In j m y → B.In j m y ∧ B'.lists j m = B.lists j m)
    (g' : ∀ k, k ≠ j → B'.lists k = B.lists k) (u : ∀ m y, B.mark j y = .masked m → B'.mark j y = .masked m ∨ B'.mark j y = .spent) : B'.Local Cs := by
  have sp {k l i y} (z : .list l ∈ B.called k) (x : l.At i y) (w : B.mark k y = .spent) : B'.mark k y = .spent :=
    s.spent _ _ ((h.listed k l z).items y x.mem).1 w
  refine ⟨d, e, fun k y z => ?_, fun k m y z => ?_, fun j l z => s.call (h.listed j l (c ▸ z)), c ▸ h.once, fun k m o z => ?_, fun k l i π z => ?_,
    fun k l i π v z => ?_, c ▸ h.oneMask, c ▸ h.oneAnswer⟩
  · by_cases x : k = j
    exacts [x ▸ f y (x ▸ z), s.held (h.marks k y (a k x ▸ z))]
  · by_cases x : k = j
    · subst x; rw [(g m y z).2]; exact h.holds _ _ _ (g m y z).1
    · rw [g' k x]; exact h.holds k m y (by simpa only [In, a k x] using z)
  · have := h.opened k m o (b k m o z).1
    refine ⟨this.coin, c ▸ this.called, this.length, c ▸ this.masks, this.told, c ▸ this.answers, this.answered, this.refused, fun i hi => ?_⟩
    rw [(b k m o z).2 _ (Listing.at_attempt hi).mem, (b k m o z).2 _ (Listing.at_kit hi).mem]; exact this.marks i hi
  · rw [c] at z ⊢
    obtain ⟨x, w, t⟩ := h.masked k l i π z
    refine ⟨x, w, t.elim (fun t => ?_) fun t => .inr (sp x (Listing.at_kit w) t)⟩
    by_cases q : k = j
    exacts [q ▸ u _ _ (q ▸ t), .inl (a k q ▸ t)]
  · rw [c] at z ⊢
    obtain ⟨x, w, t⟩ := h.answered k l i π v z
    obtain ⟨x', w', -⟩ := h.masked k l i π x
    exact ⟨x, sp x' (Listing.at_attempt w') w, sp x' (Listing.at_kit w') t⟩

theorem stays_leave (keep) : B.Stays Cs (B.leave j n keep) := .of_marks rfl rfl rfl rfl rfl rfl (fun k y e => by rw [leave_mark]; grind [In]) fun _ _ => id
theorem Local.leave (h : B.Local Cs) {keep : Item → Prop} (hk : ∀ y, keep y → B.mark j y = .listed n) : (B.leave j n keep).Local Cs := by
  refine h.remark (j := j) (stays_leave keep) (fun k e => funext fun y => by simp [leave_mark, e]) rfl h.newest h.live (fun k m o z => ?_) (fun y z => ?_)
    (fun m y z => ?_) (fun k e => funext fun m => by simp [leave_lists, e]) fun m y z => ?_
  · rw [leave_lists] at z
    split_ifs at z with x
    refine ⟨z, fun y hy => ?_⟩
    have := (h.opened k m o z).bound hy
    rw [leave_mark]; grind [In]
  · exact (stays_leave keep).held (h.marks j y (by rw [leave_mark] at z; grind [In]))
  · simp only [In, leave_mark, leave_lists] at z ⊢; grind [In]
  · have := hk y; rw [leave_mark]; grind [In]
theorem stays_taken (h : B.Local Cs) {b w s} (hb : b ∈ B.live j) : B.Stays Cs (B.taken j b w s) := by
  refine ⟨fun _ _ => id, fun _ _ => id, fun k c _ e => ?_, fun k y a e => ?_, fun _ _ => id⟩
  · by_cases x : k = j
    · subst x
      have : c ≠ b := fun z => e (z ▸ hb)
      simp only [taken, dropped, setMarks, update_self, update_of_ne this, true_and]
      exact ⟨fun z => e z.1, fun a z => if_neg (z ▸ this)⟩
    · simp [taken, dropped, setMarks, x, e]
  · show ((B.dropped j b).setMarks j _).mark k y = _
    rw [setMarks_mark]
    split_ifs with x z
    · obtain ⟨_, -, z, -⟩ := z
      exact (a.2.1 (x ▸ z ▸ hb)).elim
    exacts [x ▸ e, e]
theorem Local.taken (h : B.Local Cs) {b w s} (hb : b ∈ B.live j) : (B.taken j b w s).Local Cs := by
  have st := stays_taken h (w := w) (s := s) hb
  have mk (k y) : (B.taken j b w s).mark k y = if k = j then (if ∃ x ∈ B.orders b, x.Has b y then .free else B.mark j y) else B.mark k y :=
    setMarks_mark (B := B.dropped j b) _
  have old {y} (a : B.Held Cs j y) : (B.taken j b w s).mark j y = B.mark j y := by
    rw [mk, if_pos rfl, if_neg]; rintro ⟨_, -, z, -⟩; exact a.2.1 (z ▸ hb)
  refine h.remark (j := j) st (fun k e => funext fun y => by simp [mk, e]) rfl h.newest (fun k c e => h.live k c ?_) (fun k m o z => ⟨z, fun y hy => ?_⟩)
    (fun y z => ?_) (fun m y z => ⟨?_, rfl⟩) (fun _ _ => rfl) fun m y z => .inl (old (h.marks j y (by simp [z])) ▸ z)
  · by_cases x : k = j
    · subst x; simp only [Book.taken, dropped, setMarks, update_self] at e; exact e.1
    · simpa [Book.taken, dropped, setMarks, x] using e
  · by_cases x : k = j
    exacts [x ▸ old ((h.listed j _ (h.opened j m o (x ▸ z)).called).items y hy).1, by simp [mk, x]]
  · by_cases x : ∃ x ∈ B.orders b, x.Has b y
    · obtain ⟨x, a, c⟩ := x
      have e : batch y = b := c.1
      exact ⟨e ▸ h.live j b hb, by simp [Book.taken, dropped, setMarks, e], x, e ▸ a, e ▸ c⟩
    · exact st.held (h.marks j y (by rwa [mk, if_pos rfl, if_neg x] at z))
  · by_cases x : ∃ x ∈ B.orders b, x.Has b y
    · simp only [In, mk, if_pos x, if_true] at z; simp at z
    · simpa only [In, mk, if_neg x, if_true] using z

/-- A change of an open record that leaves marks and views. -/
theorem Local.put (h : B.Local Cs) (ho : B.lists j n = some o) {o' : Open p} (e : o'.list = o.list) (a : B.Opened j n o') : (B.put j n o').Local Cs := by
  refine ⟨h.newest, h.live, h.marks, fun k m y z => ?_, fun k l z => ?_, h.once, fun k m u z => ?_, h.masked, h.answered, h.oneMask, h.oneAnswer⟩
  · obtain ⟨u, x, w⟩ := h.holds k m y z
    rw [put_lists]; split_ifs with t
    · obtain ⟨rfl, rfl⟩ := t
      exact ⟨o', rfl, by rwa [e, Option.some.inj (ho.symm.trans x)]⟩
    · exact ⟨u, x, w⟩
  · exact { h.listed k l z with }
  · rw [put_lists] at z; split_ifs at z with t
    · obtain ⟨rfl, rfl⟩ := t; cases z; exact { a with }
    · exact { h.opened k m u z with }

section Listed
theorem listed_mark : (B.listed j l).mark k y =
    if k = j then (if y = .coin l.coin then .spent else if y ∈ l.items then .listed l.coin else B.mark j y) else B.mark k y := setMarks_mark _
theorem listed_lists : (B.listed j l).lists k m = if k = j ∧ m = l.coin then some { list := l } else B.lists k m := put_lists
theorem listed_called {v} : v ∈ (B.listed j l).called k ↔ (k = j ∧ v = .list l) ∨ v ∈ B.called k := calls_called
theorem stays_listed (t : B.Lists j l) : B.Stays Cs (B.listed j l) :=
  .of_marks rfl rfl rfl rfl rfl rfl (fun k y e => by have := t.items y; rw [listed_mark]; grind) fun _ _ e => listed_called.2 (.inr e)
/-- A signer has not called on a list with the coin of a list that it may join. -/
theorem Local.fresh (h : B.Local Cs) (t : B.Lists j l) {l'} (e : .list l' ∈ B.called j) : l'.coin ≠ l.coin := fun a => by
  have := (h.listed j l' e).spent; rw [a, t.coin] at this; cases this
theorem Local.joins (h : B.Local Cs) (t : B.Lists j l) : B.setOf (.coin l.coin) = some l.signers := by
  obtain ⟨⟨x, e, -⟩, -⟩ := h.marks j (.coin l.coin) (by simp [t.coin])
  rw [t.signers]; simp [Book.setOf, e]
theorem Local.list (h : B.Local Cs) (t : B.Lists j l) : (B.listed j l).Local Cs := by
  have st := stays_listed (Cs := Cs) t
  have keep (k y) (e : B.mark k y ≠ .free) : (B.listed j l).mark k y = B.mark k y := by
    have := t.coin; have := t.items y; rw [listed_mark]; grind
  have none : B.lists j l.coin = none := by
    by_contra e; obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
    exact h.fresh t (h.opened _ _ o e).called (h.opened _ _ o e).coin
  have mine (y) (a : y ∈ l.items) : (B.listed j l).mark j y = .listed l.coin := by
    rw [listed_mark, if_pos rfl, if_neg (fun e => Listing.not_coin (e ▸ a)), if_pos a]
  have nm {i π} : .mask l i π ∉ B.called j := fun e => h.fresh t (h.masked _ _ _ _ e).1 rfl
  refine ⟨h.newest, h.live, fun k y z => st.held (h.marks k y fun x => z (keep k y (by simp [x]) ▸ x)), fun k m y z => ?_, fun k l' z => ?_,
    fun k l₁ l₂ a b c => ?_, fun k m u z => ?_, fun k l' i π z => ?_, fun k l' i π v z => ?_, by simpa [listed_called] using h.oneMask,
    by simpa [listed_called] using h.oneAnswer⟩
  · rw [listed_lists]
    by_cases x : B.mark k y = .free
    · have : (k = j ∧ m = l.coin) ∧ y ∈ l.items := by simp only [In, listed_mark] at z; grind
      exact ⟨_, if_pos this.1, this.2⟩
    · obtain ⟨u, a, b⟩ := h.holds k m y (by simpa only [In, keep k y x] using z)
      exact ⟨u, (if_neg (by rintro ⟨rfl, rfl⟩; rw [none] at a; cases a)).trans a, b⟩
  · rcases listed_called.1 z with ⟨rfl, ⟨⟩⟩ | z
    · exact ⟨t.valid, st.held (h.marks _ _ (by simp [t.coin])), h.joins t, by simp [listed_mark], fun y e =>
        ⟨st.held (h.marks _ _ (by simp [(t.items y e).1])), (t.items y e).2.trans (h.joins t)⟩, t.sealed⟩
    · exact st.call (h.listed k l' z)
  · rcases listed_called.1 a with ⟨w, a⟩ | a <;> rcases listed_called.1 b with ⟨x, b⟩ | b
    · cases a; cases b; rfl
    · cases a; exact (h.fresh t (w ▸ b) c.symm).elim
    · cases b; exact (h.fresh t (x ▸ a) c).elim
    · exact h.once k _ _ a b c
  · rw [listed_lists] at z; split_ifs at z with x
    · obtain ⟨rfl, rfl⟩ := x; cases z
      refine ⟨rfl, listed_called.2 (.inl ⟨rfl, rfl⟩), Nat.zero_le _, fun i π => ?_, by simp, fun i π v => ?_, by simp, by simp, fun i hi => ?_⟩
      · simp [listed_called, nm]
      · simpa [listed_called] using fun e => nm (h.answered _ _ _ _ _ e).1
      · simp [mine _ (Listing.at_attempt hi).mem, mine _ (Listing.at_kit hi).mem]
    · have a := h.opened k m u z
      refine ⟨a.coin, st.called _ _ a.called, a.length, by simpa [listed_called] using a.masks, a.told, by simpa [listed_called] using a.answers,
        a.answered, a.refused, fun i hi => ?_⟩
      have := a.marks i hi
      rw [keep, keep]; exact this
      all_goals grind
  · obtain ⟨a, b, c⟩ := h.masked k l' i π (by simpa [listed_called] using z)
    exact ⟨st.called _ _ a, b, by rw [keep]; exact c; grind⟩
  · obtain ⟨a, b, c⟩ := h.answered k l' i π v (by simpa [listed_called] using z)
    exact ⟨st.called _ _ a, by rw [keep, b]; simp [b], by rw [keep, c]; simp [c]⟩
end Listed

section Masked
variable {π : Pick}
theorem masked_mark : (B.masked j n o π).mark k y = if k = j ∧ y = .kit (o.list.at o.picks.length).kit then .masked n else B.mark k y := by
  show (B.setMarks j _).mark k y = _; rw [setMarks_mark, update_apply]; grind
theorem masked_lists : (B.masked j n o π).lists k m = if k = j ∧ m = n then some { o with picks := o.picks ++ [π] } else B.lists k m := put_lists
theorem masked_called {v} : v ∈ (B.masked j n o π).called k ↔ (k = j ∧ v = .mask o.list o.picks.length π) ∨ v ∈ B.called k := calls_called
/-- The kit that is masked next is still listed. -/
theorem Opened.next (a : B.Opened j n o) (lt : o.picks.length < o.list.positions.length) : B.mark j (.kit (o.list.at o.picks.length).kit) = .listed n := by
  have := (a.marks _ lt).2; have := a.answered o.picks.length; have := a.told o.picks.length; grind
theorem stays_masked (a : B.Opened j n o) (lt : o.picks.length < o.list.positions.length) : B.Stays Cs (B.masked j n o π) :=
  .of_marks rfl rfl rfl rfl rfl rfl (fun k y e => by have := a.next lt; rw [masked_mark]; grind) fun _ _ e => masked_called.2 (.inr e)
theorem Local.mask (h : B.Local Cs) (ho : B.lists j n = some o) (lt : o.picks.length < o.list.positions.length) : (B.masked j n o π).Local Cs := by
  have a := h.opened j n o ho
  have st := stays_masked (Cs := Cs) (π := π) a lt
  have nx := a.next lt
  have keep (k y) (e : ¬ (k = j ∧ B.mark k y = .listed n)) : (B.masked j n o π).mark k y = B.mark k y := by rw [masked_mark]; grind
  have old {l : Listing p} {i π'} (e : .mask l i π' ∈ B.called j) : (l.at i).kit ≠ (o.list.at o.picks.length).kit := fun x => by
    have := (h.masked _ _ _ _ e).2.2; grind
  have nd := (h.listed _ _ a.called).valid.2.2
  refine ⟨h.newest, h.live, fun k y z => st.held (h.marks k y fun x => z (keep k y (by simp [x]) ▸ x)), fun k m y z => ?_,
    fun k l z => st.call (h.listed k l (by simpa [masked_called] using z)), by simpa [masked_called] using h.once, fun k m u z => ?_,
    fun k l i π' z => ?_, fun k l i π' v z => ?_, fun k l i π₁ l' i' π₂ x y z => ?_, by simpa [masked_called] using h.oneAnswer⟩
  · obtain ⟨u, b, c⟩ := h.holds k m y (by simp only [In, masked_mark] at z ⊢; grind)
    rw [masked_lists]; split_ifs with x
    · obtain ⟨rfl, rfl⟩ := x; exact ⟨_, rfl, by rwa [← Option.some.inj (ho.symm.trans b)] at c⟩
    · exact ⟨u, b, c⟩
  · rw [masked_lists] at z; split_ifs at z with x
    · obtain ⟨rfl, rfl⟩ := x; cases z
      refine ⟨a.coin, st.called _ _ a.called, by simp; omega, fun i π' => ?_, fun i e => by have := a.told i e; simp; omega, fun i π' v => ?_,
        a.answered, a.refused, fun i hi => ?_⟩
      · simp only [masked_called, a.masks, List.getElem?_append]; grind
      · have := a.told i
        simp only [masked_called, a.answers, List.getElem?_append]; grind
      · have := a.marks i hi; have := a.told i; have := a.answered i
        have u : (o.list.at i).kit = (o.list.at o.picks.length).kit → i = o.picks.length := fun e =>
          (Listing.at_kit hi).unique nd (e ▸ Listing.at_kit lt)
        simp only [masked_mark, List.length_append, List.length_singleton]; grind
    · have b := h.opened k m u z
      have ne : k = j → u.list ≠ o.list := fun e e' => x ⟨e, by rw [← b.coin, e', a.coin]⟩
      refine ⟨b.coin, st.called _ _ b.called, b.length, fun i π' => ?_, b.told, by simpa [masked_called] using b.answers, b.answered, b.refused,
        fun i hi => ?_⟩
      · simp only [masked_called, ← b.masks]; grind
      · have := b.marks i hi
        rw [keep, keep]; exact this
        all_goals grind
  · rcases masked_called.1 z with ⟨rfl, ⟨⟩⟩ | z
    · exact ⟨st.called _ _ a.called, lt, .inl (by simp [masked_mark, a.coin])⟩
    · obtain ⟨b, c, d⟩ := h.masked k l i π' z
      exact ⟨st.called _ _ b, c, by rw [keep]; exact d; grind⟩
  · obtain ⟨b, c, d⟩ := h.answered k l i π' v (by simpa [masked_called] using z)
    exact ⟨st.called _ _ b, by rw [keep, c]; simp [c], by rw [keep, d]; simp [d]⟩
  · rcases masked_called.1 x with ⟨w', x⟩ | x <;> rcases masked_called.1 y with ⟨w, y⟩ | y
    · rw [x, y]
    · cases x; exact (old (w' ▸ y) z.symm).elim
    · cases y; exact (old (w ▸ x) z).elim
    · exact h.oneMask k _ _ _ _ _ _ x y z
end Masked

section Answered
variable {i : ℕ} {π : Pick} {v : Fp}
theorem answered_mark : (B.answered j n o i π v).mark k y =
    if k = j ∧ (y = .attempt (o.list.at i).attempt ∨ y = .kit (o.list.at i).kit) then .spent else B.mark k y := by
  show (B.setMarks j _).mark k y = _; rw [setMarks_mark]; grind
theorem answered_lists : (B.answered j n o i π v).lists k m = if k = j ∧ m = n then some { o with answered := insert i o.answered } else B.lists k m :=
  put_lists
theorem answered_called {u} : u ∈ (B.answered j n o i π v).called k ↔ (k = j ∧ u = .answer o.list i π v) ∨ u ∈ B.called k := calls_called
theorem stays_answered : B.Stays Cs (B.answered j n o i π v) :=
  .of_marks rfl rfl rfl rfl rfl rfl (fun k y e => by rw [answered_mark]; grind) fun _ _ e => answered_called.2 (.inr e)
theorem Local.answer (h : B.Local Cs) (ho : B.lists j n = some o) (hπ : o.picks[i]? = some π) (hv : o.told i = some v) (hi : i ∉ o.answered)
    (hr : i = 0 ∨ i - 1 ∈ o.refused) : (B.answered j n o i π v).Local Cs := by
  have a := h.opened j n o ho
  have st := stays_answered (Cs := Cs) (B := B) (j := j) (n := n) (o := o) (i := i) (π := π) (v := v)
  have lp : i < o.picks.length := (List.getElem?_eq_some_iff.1 hπ).1
  have lt := lp.trans_le a.length
  have mk := a.marks i lt
  rw [if_neg hi, if_neg hi, if_pos lp] at mk
  have old {l : Listing p} {i' π' v'} (e : .answer l i' π' v' ∈ B.called j) : (l.at i').attempt ≠ (o.list.at i).attempt := fun x => by
    have := (h.answered _ _ _ _ _ e).2.1; grind
  have nd := (h.listed _ _ a.called).valid.2.2
  refine ⟨h.newest, h.live, fun k y z => st.held (h.marks k y (by rw [answered_mark] at z; grind)), fun k m y z => ?_,
    fun k l z => st.call (h.listed k l (by simpa [answered_called] using z)), by simpa [answered_called] using h.once, fun k m u z => ?_,
    fun k l i' π' z => ?_, fun k l i' π' v' z => ?_, by simpa [answered_called] using h.oneMask, fun k l i₁ π₁ v₁ l' i₂ π₂ v₂ x y z => ?_⟩
  · obtain ⟨u, b, c⟩ := h.holds k m y (by simp only [In, answered_mark] at z ⊢; grind)
    rw [answered_lists]; split_ifs with x
    · obtain ⟨rfl, rfl⟩ := x; exact ⟨_, rfl, by rwa [← Option.some.inj (ho.symm.trans b)] at c⟩
    · exact ⟨u, b, c⟩
  · rw [answered_lists] at z; split_ifs at z with x
    · obtain ⟨rfl, rfl⟩ := x; cases z
      refine ⟨a.coin, st.called _ _ a.called, a.length, by simpa [answered_called] using a.masks, a.told, fun i' π' v' => ?_, fun i' e => ?_,
        fun i' e => .inr (a.refused i' e), fun i' hi' => ?_⟩
      · simp only [answered_called, a.answers, Set.mem_insert_iff]; grind
      · rcases e with rfl | e
        exacts [⟨by simp [hv], hr⟩, a.answered i' e]
      · have := a.marks i' hi'
        have u : (o.list.at i').kit = (o.list.at i).kit → i' = i := fun e => (Listing.at_kit hi').unique nd (e ▸ Listing.at_kit lt)
        have u' : (o.list.at i').attempt = (o.list.at i).attempt → i' = i := fun e => (Listing.at_attempt hi').unique nd (e ▸ Listing.at_attempt lt)
        simp only [answered_mark, Set.mem_insert_iff]; grind
    · have b := h.opened k m u z
      have ne : k = j → u.list ≠ o.list := fun e e' => x ⟨e, by rw [← b.coin, e', a.coin]⟩
      refine ⟨b.coin, st.called _ _ b.called, b.length, by simpa [answered_called] using b.masks, b.told, fun i' π' v' => ?_, b.answered, b.refused,
        fun i' hi' => ?_⟩
      · simp only [answered_called, ← b.answers]; grind
      · have := b.marks i' hi'
        simp only [answered_mark]; grind
  · obtain ⟨b, c, d⟩ := h.masked k l i' π' (by simpa [answered_called] using z)
    exact ⟨st.called _ _ b, c, by rw [answered_mark]; grind⟩
  · rcases answered_called.1 z with ⟨rfl, ⟨⟩⟩ | z
    · exact ⟨st.called _ _ ((a.masks _ _).2 hπ), by simp [answered_mark], by simp [answered_mark]⟩
    · obtain ⟨b, c, d⟩ := h.answered k l i' π' v' z
      exact ⟨st.called _ _ b, by rw [answered_mark]; grind, by rw [answered_mark]; grind⟩
  · rcases answered_called.1 x with ⟨w', x⟩ | x <;> rcases answered_called.1 y with ⟨w, y⟩ | y
    · rw [x, y]
    · cases x; exact (old (w' ▸ y) z.symm).elim
    · cases y; exact (old (w ▸ x) z).elim
    · exact h.oneAnswer k _ _ _ _ _ _ _ _ x y z
end Answered

/-! ## All moves -/
variable {G : Call p → Prop} {Q : ℕ}
theorem Quiet.stays (h : B.Local Cs) (q : Quiet Cs G B B') : B.Stays Cs B' := by
  cases q with
  | same => exact .of_marks rfl rfl rfl rfl rfl rfl (fun _ _ => id) fun _ _ => id
  | @order b x e =>
    have o (c z) (a : B.orders c = some z) : update B.orders b (some x) c = some z := by rw [update_of_ne, a]; rintro rfl; rw [e] at a; cases a
    exact ⟨o, fun _ _ ⟨z, a, r⟩ => ⟨z, o _ _ a, r⟩, fun _ _ _ a => ⟨a, rfl, fun _ _ => rfl⟩, fun _ _ _ => id, fun _ _ => id⟩
  | @draw j e =>
    refine ⟨fun _ _ => id, fun k _ ⟨z, a, b, c, d, f, g⟩ => ⟨z, a, b, c, d, ?_⟩, fun _ _ _ a => ⟨a, rfl, fun _ _ => rfl⟩, fun _ _ _ => id, fun _ _ => id⟩
    simp only [drawn, update_apply]; grind
  | @join j b x a _ _ e =>
    refine ⟨fun _ _ => id, fun k _ ⟨z, a, b, c, d, f, g⟩ => ⟨z, a, b, c, d, f, ?_⟩, fun k c ⟨z, u, _, _, _, _, g⟩ w => ⟨?_, rfl, fun _ _ => rfl⟩,
      fun _ _ _ => id, fun _ _ => id⟩
    · simp only [joined, update_apply]; grind
    · simp only [joined, update_apply]; grind
  | @drop j b =>
    refine ⟨fun _ _ => id, fun _ _ => id, fun k c _ w => ⟨?_, rfl, fun _ _ => rfl⟩, fun _ _ _ => id, fun _ _ => id⟩
    simp only [dropped, update_apply]; grind
  | take a => exact stays_taken h a
  | list t => exact stays_listed t
  | seeds | told | refuse => exact .of_marks rfl rfl rfl rfl rfl rfl (fun _ _ => id) fun _ _ => id
  | close | free => exact stays_leave _
  | answer => exact stays_answered
  | spend => exact .of_marks rfl rfl rfl rfl rfl rfl (fun _ _ e => by simp only [setMarks_mark, update_apply]; grind) fun _ _ => id
  | @restart j =>
    refine ⟨fun _ _ => id, fun k _ ⟨z, a, b, c, d, f, g⟩ => ⟨z, a, b, c, d, f, ?_⟩, fun k c _ w => ⟨?_, rfl, fun _ _ => rfl⟩, fun k y _ e => ?_, fun _ _ => id⟩
    · simp only [restarted, update_apply]; grind
    · simp only [restarted, update_apply]; grind
    · show (B.setMarks j _).mark k y = _; rw [setMarks_mark]; grind
theorem Local.quiet (h : B.Local Cs) (q : Quiet Cs G B B') : B'.Local Cs := by
  have st := q.stays h
  cases q with
  | same => exact h
  | order => exact h.of_stays st rfl rfl rfl h.newest fun k b e => st.past _ _ (h.live k b e)
  | @draw j e =>
    refine h.of_stays st rfl rfl rfl (fun k s => ?_) fun k b e => st.past _ _ (h.live k b e)
    have := h.newest k s; simp only [drawn, update_apply]; grind
  | @join j b x a f s e =>
    refine h.of_stays st rfl rfl rfl (fun k s => ?_) fun k c z => ?_
    · have := h.newest k s; simp only [joined, update_apply]; grind
    · by_cases w : k = j ∧ c = b
      · obtain ⟨rfl, rfl⟩ := w
        exact ⟨x, a, f, s, (h.newest _ _ e).2, (h.newest _ _ e).1, by simp [joined]⟩
      · exact st.past _ _ (h.live k c (by simp only [joined, update_apply] at z; grind))
  | @drop j b => exact h.of_stays st rfl rfl rfl h.newest fun k c z => h.live k c (by simp only [dropped, update_apply] at z; grind)
  | take a => exact h.taken a
  | list t => exact h.list t
  | seeds ho => exact h.put ho rfl { h.opened _ _ _ ho with }
  | close => exact h.leave fun _ => False.elim
  | @told j n o i v ho lt e =>
    have a := h.opened _ _ _ ho
    refine h.put ho rfl { a with told := fun i' => ?_, answers := fun i' π v' => ?_, answered := fun i' z => ⟨?_, (a.answered i' z).2⟩ }
    · have := a.told i'; simp only [update_apply]; grind
    · have := a.answered i'; simp only [a.answers, update_apply]; grind
    · have := a.answered i' z; simp only [update_apply]; grind
  | answer ho a b c d => exact h.answer ho a b c d
  | @refuse j n o i ho e =>
    have a := h.opened _ _ _ ho
    exact h.put ho rfl { a with
      answered := fun i' z => ⟨(a.answered i' z).1, (a.answered i' z).2.imp id .inr⟩, refused := fun i' z => z.elim (· ▸ e) (a.refused i') }
  | free => exact h.leave fun _ => And.left
  | @spend j y e =>
    refine h.remark (j := j) st (fun k x => funext fun _ => by simp [x]) rfl h.newest h.live (fun k m o z => ⟨z, fun u hu => ?_⟩)
      (fun u z => st.held (h.marks j u ?_)) (fun m u z => ⟨?_, rfl⟩) (fun _ _ => rfl) fun m u z => ?_
    · have := (h.opened k m o z).bound hu; have := e m; simp only [setMarks_mark, update_apply]; grind
    · simp only [setMarks_mark, update_apply] at z; grind
    · simp only [In, setMarks_mark, update_apply] at z ⊢; grind
    · simp only [setMarks_mark, update_apply]; grind
  | @restart j =>
    have mk (k y) : (B.restarted j).mark k y = if k = j then .spent else B.mark k y := setMarks_mark (B := B) _
    refine h.remark (j := j) st (fun k x => funext fun _ => by simp [mk, x]) rfl (fun k s => ?_) (fun k c z => st.past _ _ (h.live k c ?_))
      (fun k m o z => ?_) (fun u z => by simp [mk] at z) (fun m u z => by simp [In, mk] at z) (fun k x => by simp [restarted, x]) fun m u z => .inr (by simp [mk])
    · have := h.newest k s; simp only [restarted, setMarks, update_apply]; grind
    · simp only [restarted, update_apply] at z; grind
    · by_cases x : k = j
      · simp [restarted, x] at z
      · exact ⟨by simpa [restarted, setMarks, x] using z, fun _ _ => by simp [mk, x]⟩
/-- A change outside the signers' memory. -/
theorem Local.aside (h : B.Local Cs) (a : B'.orders = B.orders) (b : B'.salts = B.salts) (c : B'.newest = B.newest) (d : B'.live = B.live)
    (e : B'.kept = B.kept) (f : B'.took = B.took) (g : B'.mark = B.mark) (u : B'.lists = B.lists) (v : B'.called = B.called) :
    B.Stays Cs B' ∧ B'.Local Cs :=
  have st : B.Stays Cs B' := .of_marks a b c d e f (g ▸ fun _ _ => id) (v ▸ fun _ _ => id)
  ⟨st, h.of_stays st g u v (by rw [b, c]; exact h.newest) fun k x z => st.past _ _ (h.live k x (d ▸ z))⟩
theorem Stays.trans {B'' : Book p} (a : B.Stays Cs B') (b : B'.Stays Cs B'') : B.Stays Cs B'' :=
  ⟨fun _ _ e => b.orders _ _ (a.orders _ _ e), fun _ _ e => b.past _ _ (a.past _ _ e), fun j c x y =>
    let ⟨u, v, w⟩ := a.gone j c x y; let ⟨u', v', w'⟩ := b.gone j c (a.past _ _ x) u
    ⟨u', v'.trans v, fun n e => (w' n e).trans (w n e)⟩, fun _ _ x e => b.spent _ _ (a.held x) (a.spent _ _ x e), fun _ _ e => b.called _ _ (a.called _ _ e)⟩
/-- **Each move keeps the invariant.** -/
theorem Local.next (h : B.Local Cs) (q : Next Cs Q G B B') : B.Stays Cs B' ∧ B'.Local Cs := by
  cases q with
  | quiet q => exact ⟨q.stays h, h.quiet q⟩
  | key | made | commit | ask => exact h.aside rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | complete t => refine And.imp (stays_listed t).trans id (Local.aside (h.list t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl
  | mask ho _ lt => exact ⟨stays_masked (h.opened _ _ _ ho) lt, h.mask ho lt⟩
  | @masks _ _ _ π _ _ ho _ lt =>
    refine And.imp (stays_masked (π := π) (h.opened _ _ _ ho) lt).trans id (Local.aside (h.mask ho lt) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> rfl
theorem Local.first : Local Cs ({} : Book p) := by constructor <;> simp [In]
/-- An honest signer that holds an item of a list belongs to the set of this list. -/
theorem Called.common (a : B.Called Cs k l) (b : B.Held Cs j y) (e : y ∈ l.items ∨ y = .coin l.coin) : j ∈ l.signers \ Cs :=
  (b.signs (e.elim (fun e => (a.items y e).2) (· ▸ a.set))).1
/-- A signer answers with a kit on one view. -/
theorem Local.oneKit (h : B.Local Cs) {l i π v l' i' π' v'} (a : .answer l i π v ∈ B.called j) (b : .answer l' i' π' v' ∈ B.called j)
    (e : (l.at i).kit = (l'.at i').kit) : View.answer l i π v = .answer l' i' π' v' := by
  have := h.oneMask j _ _ _ _ _ _ (h.answered _ _ _ _ _ a).1 (h.answered _ _ _ _ _ b).1 e
  cases this; exact h.oneAnswer j _ _ _ _ _ _ _ _ a b rfl
end Book

end OutsideTables
