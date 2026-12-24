import LargeTables.Proof.Wire.Ends.Kept
import LargeTables.Proof.Signer.Use.Steps

/-! # The acts of the book keep Loc, for any notion of dead positions -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinTables.Listing (mem_items at_attempt at_kit)
open LargeTables.Signer.Using (baseOf tossed Valid Bound mem_all setMarks_mark leave_mark leave_lists send_called send_lists listed Lists listed_mark
  listed_called)
variable {p : Profile} {C : Finset p.Party} {D D' : Listing p → ℕ → Prop} {B B' : Book p}

/-- A change of marks, and lists that are forgotten. -/
structure Fades (C : Finset p.Party) (D : Listing p → ℕ → Prop) (B B' : Book p) : Prop where
  called : B'.called = B.called
  committed : B.committed ⊆ B'.committed
  honest : ∀ j y, B'.mark j y ≠ none → j ∉ C ∧ y ∈ B'.made
  free : ∀ j a, B'.mark j (.attempt a) = some .free → a ∈ B'.committed
  kept : ∀ j y, B.mark j y ≠ none → B'.mark j y ≠ none
  spent : ∀ j y, B.mark j y = some .spent → B'.mark j y = some .spent
  listed : ∀ j y n, B.mark j y = some (.listed n) → B'.mark j y = some (.listed n) ∨ B'.mark j y = some .spent ∨
    (∃ a, y = .attempt a) ∧ ∀ (l : Listing p) i, baseOf l ∈ B.called j → l.coin = n → l.At i y → D l i
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o ∧ ∀ y, B.mark j y = some (.listed n) → B'.mark j y = some (.listed n)

theorem Loc.mono (h : Loc C D B) (hd : ∀ l i, D l i → D' l i) : Loc C D' B :=
  { h with
    held := fun j l i y e a => (h.held j l i y e a).imp id (hd _ _)
    pair := fun j l l' i i' y e e' ne a a' => (h.pair j l l' i i' y e e' ne a a').imp (hd _ _) (hd _ _) }
theorem Loc.fades (h : Loc C D B) (f : Fades C D B B') : Loc C D B' := by
  have bound {j n y} (b : Bound B j n y) (hy : ∀ a, y ≠ .attempt a) : Bound B' j n y := by
    rcases b with b | b
    · rcases f.listed _ _ _ b with c | c | ⟨⟨a, c⟩, -⟩
      exacts [.inl c, .inr c, (hy a c).elim]
    · exact .inr (f.spent _ _ b)
  refine ⟨f.honest, f.free, fun j v e => ?_, f.called ▸ h.once, f.called ▸ h.toss, f.called ▸ h.form, f.called ▸ h.chain, fun j n o e => ?_,
    fun j l i κ e a => bound (h.kits j l i κ (f.called ▸ e) a) nofun, fun j l i y e a => ?_, f.called ▸ h.pair, f.called ▸ h.single,
    fun j v e x hx => f.committed (h.tried j v (f.called ▸ e) x hx)⟩
  · rw [f.called] at e ⊢
    obtain ⟨a, b, c, d, g, m, t⟩ := h.called j v e
    exact ⟨a, b, c, d, bound g nofun, fun y hy => f.kept _ _ (m y hy), t⟩
  · obtain ⟨e', same⟩ := f.lists j n o e
    obtain ⟨a, b, c, k⟩ := h.opened j n o e'
    exact ⟨f.called ▸ a, b, f.called ▸ c, fun y hy => same y (k y hy)⟩
  · rw [f.called] at e
    rcases h.held j l i y e a with (b | b) | b
    · rcases f.listed _ _ _ b with c | c | c
      exacts [.inl (.inl c), .inl (.inr c), .inr (c.2 l i e rfl a)]
    · exact .inl (.inr (f.spent _ _ b))
    · exact .inr b

theorem Fades.grow (h : Loc C D B) (hc : B'.called = B.called) (hm : B'.mark = B.mark) (hl : B'.lists = B.lists)
    (h₁ : B.made ⊆ B'.made) (h₂ : B.committed ⊆ B'.committed) : Fades C D B B' :=
  ⟨hc, h₂, fun j y e => (h.honest j y (hm ▸ e)).imp id fun a => h₁ a, fun j a e => h₂ (h.free j a (hm ▸ e)), fun _ _ e => hm ▸ e, fun _ _ e => hm ▸ e,
    fun _ _ _ e => .inl (hm ▸ e), fun _ _ _ e => ⟨hl ▸ e, fun _ e => by rw [hm]; exact e⟩⟩
theorem Loc.grow (h : Loc C D B) (hc : B'.called = B.called) (hm : B'.mark = B.mark) (hl : B'.lists = B.lists)
    (h₁ : B.made ⊆ B'.made) (h₂ : B.committed ⊆ B'.committed) : Loc C D B' := h.fades (.grow h hc hm hl h₁ h₂)
/-- One mark changes, at an item that no list holds. -/
theorem Fades.one (h : Loc C D B) {j y m} (T) (hj : j ∉ C ∧ y ∈ B.made) (hy : ∀ n, B.mark j y ≠ some (.listed n))
    (hs : B.mark j y = some .spent → m = .spent) (hf : ∀ a, y = .attempt a → m = .free → a ∈ B.committed) :
    Fades C D B { B.setMarks j (update (B.mark j) y (some m)) with took := T } := by
  have mk (l z) : Book.mark { B.setMarks j (update (B.mark j) y (some m)) with took := T } l z = if l = j ∧ z = y then some m else B.mark l z := by
    show (B.setMarks j _).mark l z = _
    rw [setMarks_mark]; by_cases e : l = j <;> simp [e, update_apply]
  have := h.honest; have := h.free
  refine ⟨rfl, fun _ e => e, fun l z e => ?_, fun l a e => ?_, fun l z e => ?_, fun l z e => ?_, fun l z n e => .inl ?_,
    fun l n o e => ⟨e, fun z a => ?_⟩⟩ <;> simp only [mk] at * <;> simp only [setMarks] at * <;> grind
/-- A list is forgotten. -/
theorem Fades.leave (h : Loc C D B) {j n} {keep : Item → Prop} (hk : ∀ y, keep y → ∃ a, y = .attempt a ∧ a ∈ B.committed ∧
    ∀ (l : Listing p) i, baseOf l ∈ B.called j → l.coin = n → l.At i y → D l i) : Fades C D B (B.leave j n keep) := by
  have := h.honest; have := h.free
  refine ⟨rfl, fun _ e => e, fun l z e => ?_, fun l a e => ?_, fun l z e => ?_, fun l z e => ?_, fun l z m e => ?_, fun l m o e => ?_⟩
  · have : B.mark l z ≠ none := by rw [leave_mark] at e; grind
    exact h.honest l z this
  · show a ∈ B.committed
    rw [leave_mark] at e; grind
  · rw [leave_mark]; grind
  · rw [leave_mark]; grind
  · rw [leave_mark]
    by_cases a : l = j ∧ B.mark j z = some (.listed n)
    · obtain ⟨rfl, a⟩ := a
      obtain rfl : m = n := by grind
      by_cases k : keep z
      · obtain ⟨b, c, -, d⟩ := hk z k; exact .inr (.inr ⟨⟨b, c⟩, d⟩)
      · simp [a, k]
    · rw [if_neg a]; exact .inl e
  · rw [leave_lists] at e
    refine ⟨by grind, fun z a => ?_⟩
    rw [leave_mark]; grind
theorem Fades.close (h : Loc C D B) (j n) : Fades C D B (B.leave j n fun _ => False) := Fades.leave h fun _ e => e.elim
theorem Fades.restart (h : Loc C D B) (j) :
    Fades C D B { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none } := by
  have mk (l z) : Book.mark { B.setMarks j fun y => (B.mark j y).map fun _ => Mark.spent with lists := update B.lists j fun _ => none } l z =
      if l = j then (B.mark j z).map fun _ => .spent else B.mark l z := setMarks_mark ..
  refine ⟨rfl, fun _ e => e, fun l z e => h.honest l z ?_, fun l a e => h.free l a ?_, fun l z e => ?_, fun l z e => ?_, fun l z n e => ?_,
    fun l n o e => ?_⟩
  · rw [mk] at e; split_ifs at e with a
    · subst a; intro x; simp [x] at e
    · exact e
  · rw [mk] at e; split_ifs at e with a
    · simp at e
    · exact e
  · rw [mk]; split_ifs with a
    · subst a; simpa using e
    · exact e
  · rw [mk]; split_ifs with a
    · subst a; simp [e]
    · exact e
  · rw [mk]; split_ifs with a
    · subst a; simp [e]
    · exact .inl e
  · by_cases a : l = j
    · subst a; simp at e
    · exact ⟨by simpa [update_of_ne a] using e, fun z b => by rw [mk, if_neg a]; exact b⟩
/-- A party frees the attempts after a position, if these are dead. -/
theorem Fades.frees (h : Loc C D B) {j n i} (hd : ∀ o, B.lists j n = some o → ∀ k, i < k → D o.view.list k) : Fades C D B (B.free j n i) := by
  refine Fades.leave h fun y ⟨o, ho, x, hx, hy⟩ => ?_
  obtain ⟨a, b, -⟩ := h.opened j n o ho
  have va := (h.called j _ a).2.2.1
  refine ⟨_, hy, h.tried j _ a x (List.mem_of_mem_drop hx), fun l k c d g => ?_⟩
  obtain rfl : l = o.view.list := h.once j _ c _ a (d.trans b.symm)
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
  rw [List.getElem?_drop] at ht
  obtain rfl := g.unique va.2.2.2 ⟨x, ht, .inl hy⟩
  exact hd o ho _ (by omega)

theorem Loc.fresh (h : Loc C D B) {j l} (t : Lists B j l) {v} (e : v ∈ B.called j) : v.list.coin ≠ l.coin := fun a => by
  have := (h.called j v e).2.2.2.2.1
  simp [Bound, a, t.coin] at this
theorem Loc.lists_honest (h : Loc C D B) {j l} (t : Lists B j l) : j ∉ C := (h.honest j (.coin l.coin) (by simp [t.coin])).1

theorem Loc.list (h : Loc C D B) {j l} (t : Lists B j l) : Loc C D (listed B j l) := by
  have fresh := @h.fresh _ _ _ _ j l t
  have jc := h.lists_honest t
  have keep (k y m) (e : B.mark k y = some m) (hm : m ≠ .free) : (listed B j l).mark k y = some m := by
    have := t.items y; rw [listed_mark]; grind
  have some' (k y) (e : B.mark k y ≠ none) : (listed B j l).mark k y ≠ none := by rw [listed_mark]; grind
  have bound {k n y} (b : Bound B k n y) : Bound (listed B j l) k n y := b.imp (keep _ _ _ · (by simp)) (keep _ _ _ · (by simp))
  have was (l' : Listing p) (i y) (e : baseOf l' ∈ B.called j) (a : l'.At i y) {i'} (b : l.At i' y) : D l' i :=
    (h.held j l' i y e a).resolve_left (by simp [Bound, t.at b])
  have mine (y) (a : y ∈ l.all) : (listed B j l).mark j y = some (.listed l.coin) := by rw [listed_mark, if_pos rfl, if_pos a]
  have up {k v} (e : v ∈ B.called k) : v ∈ (listed B j l).called k := (listed_called ..).2 (.inr e)
  refine ⟨fun k y e => ?_, fun k a e => h.free k a ?_, fun k v e => ?_, fun k v e v' e' a => ?_, fun k v e v' e' a t t' b b' => ?_, fun k v e => ?_,
    fun k v e v' e' a b c => ?_, fun k n o e => ?_, fun k l' i κ e a => ?_, fun k l' i y e a => ?_, fun k l₁ l₂ i i' y e e' ne a a' => ?_,
    fun k l₁ l₂ i i' κ e e' a a' => ?_, fun k v e x hx => ?_⟩
  · refine h.honest k y fun x => e ?_
    have := t.items y; rw [listed_mark]; grind
  · rw [listed_mark] at e; grind
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact ⟨t.signs, jc, t.valid, (listed_called ..).2 (.inl ⟨rfl, rfl⟩), .inl (mine _ (mem_all.2 (.inl rfl))), fun y hy => by simp [mine y hy], nofun⟩
    · obtain ⟨a, b, c, d, g, m, u⟩ := h.called k v e
      exact ⟨a, b, c, up d, bound g, fun y hy => some' _ _ (m y hy), fun t x => up (u t x)⟩
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (listed_called ..).1 e' with ⟨x, rfl⟩ | e'
    exacts [rfl, (fresh e' a.symm).elim, (fresh (x ▸ e) a).elim, h.once k v e v' e' a]
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · cases b
    · rcases (listed_called ..).1 e' with ⟨x, rfl⟩ | e'
      · cases b'
      · exact h.toss k v e v' e' a t t' b b'
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact ⟨fun _ => rfl, fun _ => rfl, fun z => (z rfl).elim⟩
    · obtain ⟨a, b, c⟩ := h.form k v e
      exact ⟨a, b, fun z => let ⟨c₁, c₂, c₃, c₄, c₅⟩ := c z; ⟨c₁, c₂, c₃, c₄, up c₅⟩⟩
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact (b rfl).elim
    · rcases (listed_called ..).1 e' with ⟨x, rfl⟩ | e'
      · exact (fresh (x ▸ e) a).elim
      · exact h.chain k v e v' e' a b c
  · rw [listed, send_lists] at e
    split_ifs at e with a
    · obtain ⟨rfl, rfl⟩ := a
      obtain rfl := Option.some.inj e
      have one (v) (e : v ∈ (listed B k l).called k) (a : v.list.coin = l.coin) : v = baseOf l := by
        rcases (listed_called ..).1 e with ⟨-, rfl⟩ | e
        exacts [rfl, (fresh e a).elim]
      exact ⟨(listed_called ..).2 (.inl ⟨rfl, rfl⟩), rfl, fun v e a => ⟨fun _ => one v e a, by rw [one v e a]⟩, mine⟩
    · obtain ⟨b, c, d, u⟩ := h.opened k n o e
      have old (v) (e : v ∈ (listed B j l).called k) (a' : v.list.coin = n) : v ∈ B.called k := by
        rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
        exacts [(a ⟨rfl, a'.symm⟩).elim, e]
      exact ⟨up b, c, fun v e a' => d v (old v e a') a', fun y hy => keep _ _ _ (u y hy) (by simp)⟩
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
  · rcases (listed_called ..).1 e with ⟨rfl, rfl⟩ | e
    · exact h.free k _ (by obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 hx; exact t.at (at_attempt a))
    · exact h.tried k v e x hx

/-- A later message on an open list: step 2 on the coin t, or a request of step 3. -/
structure Later (B : Book p) (j : p.Party) (o o' : Open p) (t : p.Toss) : Prop where
  list : o'.view.list = o.view.list
  toss : o'.view.toss = some t
  was : (o.view.toss = none ∧ o'.view = tossed o.view.list t) ∨ o.view.toss = some t
  form : (o'.view.counts = [] → o'.view.numbers = []) ∧ (o'.view.counts ≠ [] → (∀ c ∈ o'.view.counts, 0 < c) ∧
    o'.view.sent ≤ o'.view.list.positions.length ∧ o'.view.numbers.length = o'.view.list.positions.length ∧ before o'.view = o.view)
  chain : ∀ v ∈ B.called j, v.list.coin = o.view.list.coin → v.counts.length ≤ o'.view.counts.length ∧
    (v.counts ≠ [] → v.counts <+: o'.view.counts ∧ v.numbers = o'.view.numbers) ∧ (o'.view.counts ≠ [] → v.counts.length < o'.view.counts.length)

theorem Loc.later (h : Loc C D B) {j n o o' t} (ho : B.lists j n = some o) (a : Later B j o o' t) : Loc C D (B.send j n o') := by
  obtain ⟨oc, oi, ob, om⟩ := h.opened j n o ho
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := h.called j _ oc
  have up {k v} (e : v ∈ B.called k) : v ∈ (B.send j n o').called k := (send_called ..).2 (.inr e)
  have base {k} {l : Listing p} (e : baseOf l ∈ (B.send j n o').called k) : baseOf l ∈ B.called k :=
    ((send_called ..).1 e).resolve_left fun z => by have := a.toss; rw [← z.2] at this; cases this
  have one {v t'} (e : v ∈ B.called j) (c : v.list.coin = n) (b : v.toss = some t') : t' = t := by
    rcases a.was with ⟨z, -⟩ | z
    · rw [(ob v e c).1 z, z] at b; cases b
    · exact h.toss j v e _ oc (c.trans oi.symm) t' t b z
  refine ⟨h.honest, h.free, fun k v e => ?_, fun k v e v' e' c => ?_, fun k v e v' e' c s s' b b' => ?_, fun k v e => ?_, fun k v e v' e' c b d => ?_,
    fun k m o₁ e => ?_, fun k l i κ e => h.kits k l i κ (base e), fun k l i y e => h.held k l i y (base e),
    fun k l l' i i' y e e' => h.pair k l l' i i' y (base e) (base e'), fun k l l' i i' κ e e' => h.single k l l' i i' κ (base e) (base e'),
    fun k v e => ?_⟩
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
  · rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e
    · refine ⟨fun z => (by rw [a.toss] at z; cases z), a.form.1, fun z => ?_⟩
      obtain ⟨f₁, f₂, f₃, f₄⟩ := a.form.2 z
      exact ⟨by simp [a.toss], f₁, f₂, f₃, f₄ ▸ up oc⟩
    · obtain ⟨f₁, f₂, f₃⟩ := h.form k v e
      exact ⟨f₁, f₂, fun z => let ⟨c₁, c₂, c₃, c₄, c₅⟩ := f₃ z; ⟨c₁, c₂, c₃, c₄, up c₅⟩⟩
  · rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e <;> rcases (send_called ..).1 e' with ⟨x, rfl⟩ | e'
    · exact ⟨List.prefix_rfl, rfl⟩
    · rw [a.list] at c; have := (a.chain _ e' c.symm).2.2 b; omega
    · rw [a.list] at c; exact (a.chain _ (x ▸ e) c).2.1 b
    · exact h.chain k v e v' e' c b d
  · rw [send_lists] at e
    split_ifs at e with z
    · obtain ⟨rfl, rfl⟩ := z
      obtain rfl := Option.some.inj e
      refine ⟨(send_called ..).2 (.inl ⟨rfl, rfl⟩), a.list ▸ oi, fun v e c => ⟨fun z => (by rw [a.toss] at z; cases z), ?_⟩, a.list ▸ om⟩
      rcases (send_called ..).1 e with ⟨-, rfl⟩ | e
      exacts [le_rfl, (a.chain v e (c.trans oi.symm)).1]
    · obtain ⟨b, c, d, w⟩ := h.opened k m o₁ e
      have old (v) (e : v ∈ (B.send j n o').called k) (c' : v.list.coin = m) : v ∈ B.called k := by
        rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e
        exacts [(z ⟨rfl, by rw [← c', a.list, oi]⟩).elim, e]
      exact ⟨up b, c, fun v e c' => d v (old v e c') c', w⟩
  · rcases (send_called ..).1 e with ⟨rfl, rfl⟩ | e
    · rw [a.list]; exact h.tried _ _ oc
    · exact h.tried k v e

/-- Step 2. -/
theorem Loc.number_later (h : Loc C D B) {j n o} (ho : B.lists j n = some o) (z : o.view.toss = none) (t chals) :
    Later B j o ⟨tossed o.view.list t, chals⟩ t := by
  obtain ⟨oc, oi, ob, -⟩ := h.opened j n o ho
  have e := (h.form j _ oc).1 z
  refine ⟨rfl, rfl, .inl ⟨z, rfl⟩, ⟨fun _ => rfl, fun a => (a rfl).elim⟩, fun v hv c => ?_⟩
  rw [(ob v hv (c.trans oi)).1 z, e]
  exact ⟨le_rfl, fun a => (a rfl).elim, fun a => (a rfl).elim⟩
/-- What a request of step 3 needs and gives. -/
theorem Loc.next_later (h : Loc C D B) {j n numbers count o'} (e : B.next j n numbers count = some o') :
    ∃ o t, B.lists j n = some o ∧ o.view.toss = some t ∧ Later B j o o' t ∧ o'.chals = o.chals ∧ o'.view.counts = o.view.counts ++ [count] := by
  obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨oc, oi, ob, -⟩ := h.opened j n o ho
  obtain ⟨-, f₂, f₃⟩ := h.form j _ oc
  dsimp only at e
  by_cases z : o.view.toss ≠ none ∧ (o.view.counts = [] → numbers.length = o.view.list.positions.length) ∧ 0 < count ∧
      o.view.sent + count ≤ o.view.list.positions.length
  swap
  · rw [if_neg z] at e; cases e
  rw [if_pos z] at e
  obtain rfl := Option.some.inj e
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 z.1
  refine ⟨o, t, ho, ht, ⟨rfl, ht, .inr ht, ⟨fun a => by simp at a, fun _ => ⟨fun c hc => ?_, by simpa [View.sent] using z.2.2.2, ?_, ?_⟩⟩, fun v hv c => ?_⟩,
    rfl, rfl⟩
  · rcases List.mem_append.1 hc with a | a
    · exact (f₃ (List.ne_nil_of_mem a)).2.1 c a
    · rw [List.mem_singleton.1 a]; exact z.2.2.1
  · dsimp only; split_ifs with a
    exacts [z.2.1 a, (f₃ a).2.2.2.1]
  · by_cases a : o.view.counts = []
    · have := f₂ a
      rcases o with ⟨⟨l, τ, N, c⟩, ch⟩
      simp_all [before, numbered]
    · have : ¬ (o.view.counts ++ [count]).length ≤ 1 := by
        have := List.length_pos_iff.2 a; simp; omega
      simp only [before, if_neg this, if_neg a, List.dropLast_concat]
  · have l := (ob v hv (c.trans oi)).2
    refine ⟨by simp; omega, fun a => ?_, fun _ => by simp; omega⟩
    obtain ⟨p₁, p₂⟩ := h.chain j v hv _ oc c a l
    have : o.view.counts ≠ [] := fun b => a (List.prefix_nil.1 (b ▸ p₁))
    exact ⟨p₁.trans (List.prefix_append ..), by simp only [if_neg this, p₂]⟩

theorem Loc.first : Loc C D ({} : Book p) := by constructor <;> simp

end LargeTables.Wire.Ends
