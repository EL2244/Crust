import LargeTables.Proof.Signer.Use.Sound

/-! # List and the later steps keep the invariant -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinTables.Listing (mem_items at_attempt at_kit)
variable {p : Profile} {C : Finset p.Party} {B B' : Book p}

theorem send_called (j n o l v) : v ∈ (B.send j n o).called l ↔ (l = j ∧ v = o.view) ∨ v ∈ B.called l := by
  by_cases e : l = j <;> simp [send, e]
theorem send_lists (j n o l m) : (B.send j n o).lists l m = if l = j ∧ m = n then some o else B.lists l m := by
  by_cases e : l = j <;> simp [send, e, update_apply]
theorem note_records (n r m) : (B.note n r).records m = if m = n then some r else B.records m := by simp [note, update_apply]

/-- The book after party j has sent List. -/
def listed (B : Book p) (j : p.Party) (l : Listing p) : Book p :=
  (B.setMarks j fun y => if y ∈ l.all then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }
/-- The tests of List. -/
structure Lists (B : Book p) (j : p.Party) (l : Listing p) : Prop where
  (valid : Valid l) (signs : j ∈ l.signers) (items : ∀ y ∈ l.all, B.mark j y = some .free)
theorem Lists.coin {j l} (t : Lists B j l) : B.mark j (.coin l.coin) = some .free := t.items _ (mem_all.2 (.inl rfl))
theorem Lists.at {j l i y} (t : Lists B j l) (a : l.At i y) : B.mark j y = some .free := t.items _ (mem_all.2 (.inr ⟨i, a⟩))
theorem listed_mark (j l k y) : (listed B j l).mark k y = if k = j then (if y ∈ l.all then some (.listed l.coin) else B.mark j y) else B.mark k y :=
  setMarks_mark ..
theorem listed_called (j l k v) : v ∈ (listed B j l).called k ↔ (k = j ∧ v = baseOf l) ∨ v ∈ B.called k := send_called ..
theorem Local.fresh (h : Local C B) {j l} (t : Lists B j l) {v} (e : v ∈ B.called j) : v.list.coin ≠ l.coin := fun a => by
  have := (h.called j v e).2.2.2.2.1
  simp [Bound, a, t.coin] at this
theorem Local.lists_honest (h : Local C B) {j l} (t : Lists B j l) : j ∉ C := (h.honest j (.coin l.coin) (by simp [t.coin])).1

theorem Local.list (h : Local C B) {j l} (t : Lists B j l) : Local C (listed B j l) := by
  have fresh := @h.fresh _ _ _ j l t
  have jc := h.lists_honest t
  have keep (k y m) (e : B.mark k y = some m) (hm : m ≠ .free) : (listed B j l).mark k y = some m := by
    have := t.items y; rw [listed_mark]; grind
  have bound {k n y} (b : Bound B k n y) : Bound (listed B j l) k n y := b.imp (keep _ _ _ · (by simp)) (keep _ _ _ · (by simp))
  have was (l' : Listing p) (i y) (e : baseOf l' ∈ B.called j) (a : l'.At i y) {i'} (b : l.At i' y) : Dead B l' i :=
    (h.held j l' i y e a).resolve_left (by simp [Bound, t.at b])
  have mine (y) (a : y ∈ l.all) : (listed B j l).mark j y = some (.listed l.coin) := by rw [listed_mark, if_pos rfl, if_pos a]
  refine ⟨fun k y e => ?_, fun k a e => h.free k a ?_, fun k v e => ?_, fun k v e v' e' a => ?_, fun k v e v' e' a t t' b b' => ?_, fun k n o e => ?_,
    fun k l' i κ e a => ?_, fun k l' i y e a => ?_, fun k l₁ l₂ i i' y e e' ne a a' => ?_, fun k l₁ l₂ i i' κ e e' a a' => ?_⟩
  · refine h.honest k y fun x => e ?_
    have := t.items y; rw [listed_mark]; grind
  · rw [listed_mark] at e; grind
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact ⟨t.signs, jc, t.valid, (listed_called ..).2 (.inl ⟨rfl, rfl⟩), .inl (mine _ (mem_all.2 (.inl rfl))), fun x hx =>
        h.free k _ (by obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 hx; exact t.at (at_attempt a)), nofun⟩
    · obtain ⟨a, b, c, d, g, m, u⟩ := h.called k v e
      exact ⟨a, b, c, (listed_called ..).2 (.inr d), bound g, m, fun t x => (listed_called ..).2 (.inr (u t x))⟩
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (listed_called ..).1 e' with ⟨x, rfl⟩ | e'
    exacts [rfl, (fresh e' a.symm).elim, (fresh (x ▸ e) a).elim, h.once k v e v' e' a]
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · cases b
    · rcases (listed_called ..).1 e' with ⟨x, rfl⟩ | e'
      · cases b'
      · exact h.toss k v e v' e' a t t' b b'
  · rw [listed, send_lists] at e
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      have one (v) (e : v ∈ (listed B k l).called k) (a : v.list.coin = l.coin) : v = baseOf l := by
        rcases (listed_called ..).1 e with ⟨-, rfl⟩ | e
        exacts [rfl, (fresh e a).elim]
      exact ⟨(listed_called ..).2 (.inl ⟨rfl, rfl⟩), rfl, fun _ => one, fun e => (e rfl).elim, fun v e a => by rw [one v e a], mine⟩
    · obtain ⟨b, c, d, g, m, u⟩ := h.opened k n o e
      have old (v) (e : v ∈ (listed B j l).called k) (a' : v.list.coin = n) : v ∈ B.called k := by
        rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
        exacts [(a ⟨rfl, a'.symm⟩).elim, e]
      exact ⟨(listed_called ..).2 (.inr b), c, fun z v e a' => d z v (old v e a') a', g, fun v e a' => m v (old v e a') a',
        fun y hy => keep _ _ _ (u y hy) (by simp)⟩
  · rcases (listed_called ..).1 e with ⟨rfl, z⟩ | e
    · obtain rfl : l' = l := congrArg View.list z
      exact .inl (mine _ (mem_all.2 (.inr ⟨i, a⟩)))
    · exact bound (h.kits k l' i κ e a)
  · rcases (listed_called ..).1 e with ⟨rfl, z⟩ | e
    · obtain rfl : l' = l := congrArg View.list z
      exact .inl (.inl (mine _ (mem_all.2 (.inr ⟨i, a⟩))))
    · exact (h.held k l' i y e a).imp bound id
  · rcases (listed_called ..).1 e with ⟨w, z⟩ | z <;> rcases (listed_called ..).1 e' with ⟨x, z'⟩ | z'
    · exact (ne (congrArg View.list (z.trans z'.symm))).elim
    · obtain rfl : l₁ = l := congrArg View.list z
      exact .inr (was l₂ i' y (w ▸ z') a' a)
    · obtain rfl : l₂ = l := congrArg View.list z'
      exact .inl (was l₁ i y (x ▸ z) a a')
    · exact h.pair k l₁ l₂ i i' y z z' ne a a'
  · rcases (listed_called ..).1 e with ⟨w, z⟩ | z <;> rcases (listed_called ..).1 e' with ⟨x, z'⟩ | z'
    · exact congrArg View.list (z.trans z'.symm)
    · obtain rfl : l₁ = l := congrArg View.list z
      have := h.kits j l₂ i' κ (w ▸ z') a'
      simp [Bound, t.at a] at this
    · obtain rfl : l₂ = l := congrArg View.list z'
      have := h.kits j l₁ i κ (x ▸ z) a
      simp [Bound, t.at a'] at this
    · exact h.single k l₁ l₂ i i' κ z z' a a'

/-- A later message on an open list: step 2 on the coin t, or a request of step 3. -/
structure Later (o o' : Open p) (t : p.Toss) : Prop where
  list : o'.view.list = o.view.list
  toss : o'.view.toss = some t
  was : (o.view.toss = none ∧ o'.view = tossed o.view.list t) ∨ o.view.toss = some t
  chals : o'.chals.length = o.view.list.positions.length
  sent : o.view.sent ≤ o'.view.sent

theorem Local.later (h : Local C B) {j n o o' t} (ho : B.lists j n = some o) (a : Later o o' t) : Local C (B.send j n o') := by
  obtain ⟨oc, oi, ob, ol, os, om⟩ := h.opened j n o ho
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := h.called j _ oc
  have up {k v} (e : v ∈ B.called k) : v ∈ (B.send j n o').called k := (send_called ..).2 (.inr e)
  have base {k} {l : Listing p} (e : baseOf l ∈ (B.send j n o').called k) : baseOf l ∈ B.called k :=
    ((send_called ..).1 e).resolve_left fun z => by have := a.toss; rw [← z.2] at this; cases this
  have one {v t'} (e : v ∈ B.called j) (c : v.list.coin = n) (b : v.toss = some t') : t' = t := by
    rcases a.was with ⟨z, -⟩ | z
    · rw [ob z v e c] at b; cases b
    · exact h.toss j v e _ oc (c.trans oi.symm) t' t b z
  refine ⟨h.honest, h.free, fun k v e => ?_, fun k v e v' e' c => ?_, fun k v e v' e' c s s' b b' => ?_, fun k m o₁ e => ?_,
    fun k l i κ e => h.kits k l i κ (base e), fun k l i y e => h.held k l i y (base e),
    fun k l l' i i' y e e' => h.pair k l l' i i' y (base e) (base e'), fun k l l' i i' κ e e' => h.single k l l' i i' κ (base e) (base e')⟩
  · rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e
    · rw [a.list]
      refine ⟨c₁, c₂, c₃, up c₄, c₅, c₆, fun s z => ?_⟩
      obtain rfl : t = s := Option.some.inj (a.toss.symm.trans z)
      rcases a.was with ⟨-, z⟩ | z
      exacts [(send_called ..).2 (.inl ⟨rfl, z.symm⟩), up (c₇ t z)]
    · obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := h.called k v e
      exact ⟨b₁, b₂, b₃, up b₄, b₅, b₆, fun s z => up (b₇ s z)⟩
  · rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (send_called ..).1 e' with ⟨x, rfl⟩ | e'
    · rfl
    · rw [a.list] at c ⊢; exact h.once _ _ oc _ e' c
    · rw [a.list] at c ⊢; exact h.once j v (x ▸ e) o.view oc c
    · exact h.once k v e v' e' c
  · rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (send_called ..).1 e' with ⟨x, rfl⟩ | e'
    · exact Option.some.inj (b.symm.trans b')
    · rw [a.list, oi] at c; rw [one e' c.symm b', Option.some.inj (b.symm.trans a.toss)]
    · rw [a.list, oi] at c; rw [one (x ▸ e) c b, Option.some.inj (b'.symm.trans a.toss)]
    · exact h.toss k v e v' e' c s s' b b'
  · rw [send_lists] at e
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z
      obtain rfl := Option.some.inj e
      refine ⟨(send_called ..).2 (.inl ⟨rfl, rfl⟩), a.list ▸ oi, fun z => (by rw [a.toss] at z; cases z), fun _ => a.list ▸ a.chals, fun v e c => ?_,
        a.list ▸ om⟩
      rcases (send_called ..).1 e with ⟨-, rfl⟩ | e
      exacts [le_rfl, (os v e c).trans a.sent]
    · obtain ⟨b, c, d, g, u, w⟩ := h.opened k m o₁ e
      have old (v) (e : v ∈ (B.send j n o').called k) (c' : v.list.coin = m) : v ∈ B.called k := by
        rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e
        exacts [(z ⟨rfl, by rw [← c', a.list, oi]⟩).elim, e]
      exact ⟨up b, c, fun x v e c' => d x v (old v e c') c', g, fun v e c' => u v (old v e c') c', w⟩

/-- A record changes, and what was dead stays dead. -/
theorem Local.note (h : Local C B) (hm : B'.mark = B.mark) (hc : B'.called = B.called) (hl : B'.lists = B.lists) (h₁ : B'.made = B.made)
    (h₂ : B'.committed = B.committed) (hd : ∀ l i, Dead B l i → Dead B' l i) : Local C B' := by
  refine ⟨?_, ?_, ?_, hc ▸ h.once, hc ▸ h.toss, ?_, ?_, fun j l i y e a => ?_, fun j l l' i i' y e e' ne a a' => ?_, hc ▸ h.single⟩
  · rw [hm, h₁]; exact h.honest
  · rw [hm, h₂]; exact h.free
  · simp only [Bound]; rw [hm, hc, h₂]; exact h.called
  · rw [hm, hc, hl]; exact h.opened
  · simp only [Bound]; rw [hm, hc]; exact h.kits
  · exact (h.held j l i y (hc ▸ e) a).imp (by simp [Bound, hm]) (hd _ _)
  · exact (h.pair j l l' i i' y (hc ▸ e) (hc ▸ e') ne a a').imp (hd _ _) (hd _ _)

/-- What a request of step 3 needs and gives. -/
theorem next_later (h : Local C B) {j n numbers count o'} (e : B.next j n numbers count = some o') :
    ∃ o t, B.lists j n = some o ∧ o.view.toss = some t ∧ Later o o' t := by
  obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split_ifs at e with z
  all_goals
    obtain rfl := Option.some.inj e
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 z.1
    exact ⟨o, t, ho, ht, rfl, ht, .inr ht, (h.opened j n o ho).2.2.2.1 z.1, by simp [View.sent]⟩

end LargeTables.Signer.Using
