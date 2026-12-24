import MoulinTables.Statement.Signers

/-! # The invariant of the book, and the acts that change marks alone -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- The number of positions that a view has masked. -/
def View.total (v : View p) : ℕ := (v.steps.map (·.2)).sum
/-- The view of round 1. -/
abbrev Listing.base (l : Listing p) : View p := { list := l }
/-- The item stands at position `i`. -/
def Listing.At (l : Listing p) (i : ℕ) (y : Item) : Prop := ∃ x, l.positions[i]? = some x ∧ (y = .attempt x.attempt ∨ y = .kit x.kit)
/-- The tests on a list that read no mark. -/
def Listing.Valid (l : Listing p) : Prop :=
  l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup

theorem Listing.mem_items {l : Listing p} {y} : y ∈ l.items ↔ ∃ i, l.At i y := by
  simp only [Listing.items, List.mem_flatMap, Listing.At, List.mem_iff_getElem? (l := l.positions)]
  constructor
  · rintro ⟨x, ⟨i, e⟩, h⟩; exact ⟨i, x, e, by simpa using h⟩
  · rintro ⟨i, x, e, h⟩; exact ⟨x, ⟨i, e⟩, by simpa using h⟩
theorem Listing.At.unique {l : Listing p} (hn : l.items.Nodup) {i i' y} (h : l.At i y) (h' : l.At i' y) : i = i' := by
  obtain ⟨x, e, a⟩ := h; obtain ⟨x', e', a'⟩ := h'
  have d := (List.nodup_flatMap.1 hn).2
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 e; obtain ⟨b', rfl⟩ := List.getElem?_eq_some_iff.1 e'
  by_contra ne
  rcases lt_or_gt_of_ne ne with o | o
  · have := List.pairwise_iff_getElem.1 d i i' b b' o
    exact @this y (by simpa using a) (by simpa using a')
  · have := List.pairwise_iff_getElem.1 d i' i b' b o
    exact @this y (by simpa using a') (by simpa using a)
theorem Listing.at_attempt {l : Listing p} {i x} (e : l.positions[i]? = some x) : l.At i (.attempt x.attempt) := ⟨x, e, .inl rfl⟩
theorem Listing.at_kit {l : Listing p} {i x} (e : l.positions[i]? = some x) : l.At i (.kit x.kit) := ⟨x, e, .inr rfl⟩
theorem Listing.At.kit {l : Listing p} {i κ} (h : l.At i (.kit κ)) : ∃ x, l.positions[i]? = some x ∧ x.kit = κ := by
  obtain ⟨x, e, a | a⟩ := h
  · cases a
  · exact ⟨x, e, (Item.kit.inj a).symm⟩
theorem Listing.At.not_coin {l : Listing p} {i n} : ¬ l.At i (.coin n) := by rintro ⟨x, -, a | a⟩ <;> cases a

/-- Two signer sets share a party outside `C⁺`. -/
theorem exists_common (ok : p.Ok) {C' : Finset p.Party} (hC : #C' ≤ p.f) {l l' : Listing p} (h : l.Valid) (h' : l'.Valid) :
    ∃ j, j ∈ l.signers ∧ j ∈ l'.signers ∧ j ∉ C' := by
  have a := card_union_add_card_inter l.signers l'.signers
  have b := card_le_card (union_subset h.1 h'.1)
  have c := le_card_sdiff C' (l.signers ∩ l'.signers)
  have d := ok.overlap
  obtain ⟨j, e⟩ := card_pos.1 (show 0 < #((l.signers ∩ l'.signers) \ C') by rw [h.2.1, h'.2.1] at a; omega)
  exact ⟨j, (mem_inter.1 (mem_sdiff.1 e).1).1, (mem_inter.1 (mem_sdiff.1 e).1).2, (mem_sdiff.1 e).2⟩

namespace Book
variable (C C' : Finset p.Party) (B : Book p)
/-- An earlier position of this complete list has passed. -/
def Dead (l : Listing p) (i : ℕ) : Prop := ∃ r, B.records l.coin = some r ∧ r.list = l ∧ ∃ k < i, r.passed = some k
/-- The list holds the item at this party, or the item is spent. -/
def Bound (j : p.Party) (n : Name) (y : Item) : Prop := B.In j n y ∨ B.mark j y = some .spent

/-- What holds at each party. -/
structure Local : Prop where
  honest : ∀ j y, B.mark j y ≠ none → j ∉ C ∧ y ∈ B.made
  free : ∀ j a, B.mark j (.attempt a) = some .free → a ∈ B.committed
  called : ∀ j, ∀ v ∈ B.called j, j ∈ v.list.signers ∧ j ∉ C ∧ v.list.Valid ∧ v.list.base ∈ B.called j ∧
    B.mark j (.coin v.list.coin) = some .spent ∧ v.total ≤ v.list.positions.length ∧ ∀ x ∈ v.list.positions, x.attempt ∈ B.committed
  once : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → v.list = v'.list
  before : ∀ j, ∀ v ∈ B.called j, ∀ s x, v.steps = s ++ [x] → (⟨v.list, if s = [] then 0 else v.toss, s⟩ : View p) ∈ B.called j
  opened : ∀ j n o, B.lists j n = some o → o.view ∈ B.called j ∧ o.view.list.coin = n ∧ o.chals.length = o.view.total ∧
    (o.view.steps = [] → o.view.toss = 0) ∧ (∀ v ∈ B.called j, v.list.coin = n → v.total ≤ o.view.total) ∧
    ∀ i x, o.view.list.positions[i]? = some x → B.mark j (.attempt x.attempt) = some (.listed n) ∧
      B.mark j (.kit x.kit) = some (if i < o.view.total then .masked n else .listed n)
  held : ∀ j ∉ C', ∀ (l : Listing p) i y, l.base ∈ B.called j → l.At i y → B.Bound j l.coin y ∨ B.Dead l i
  masked : ∀ j, ∀ v ∈ B.called j, ∀ i < v.total, ∀ κ, v.list.At i (.kit κ) →
    B.mark j (.kit κ) = some (.masked v.list.coin) ∨ B.mark j (.kit κ) = some .spent
  pair : ∀ j ∉ C', ∀ (l l' : Listing p) i i' y, l.base ∈ B.called j → l'.base ∈ B.called j → l ≠ l' → l.At i y → l'.At i' y →
    B.Dead l i ∨ B.Dead l' i'
  after : ∀ j ∉ C', ∀ v ∈ B.called j, ∀ (l : Listing p) i i' κ, l.base ∈ B.called j → l ≠ v.list → i < v.total → v.list.At i (.kit κ) →
    l.At i' (.kit κ) → B.Dead l i'
  single : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, ∀ i < v.total, ∀ i' < v'.total, ∀ κ, v.list.At i (.kit κ) → v'.list.At i' (.kit κ) →
    v.list = v'.list

/-- What holds of the records. -/
structure Recorded : Prop where
  records : ∀ n r, B.records n = some r → r.list.coin = n ∧ r.list.Valid ∧ B.Agreed C r.list.base ∧
    (∃ w, B.Agreed C w ∧ w.list = r.list ∧ w.total = r.masks.length) ∧ (∀ v, B.Agreed C v → v.list = r.list → v.total ≤ r.masks.length) ∧
    r.asked ≤ r.ready ∧ r.ready ≤ r.masks.length ∧ ∀ k, r.passed = some k → r.asked = k + 1
  complete : ∀ l : Listing p, l.Valid → B.Agreed C l.base → ∃ r, B.records l.coin = some r ∧ r.list = l

structure Sound : Prop extends B.Local C C', B.Recorded C

variable {C C' B} {B' : Book p}
/-- A change of marks, and lists that are forgotten. -/
structure Fades (C C' : Finset p.Party) (B B' : Book p) : Prop where
  called : B'.called = B.called
  records : B'.records = B.records
  committed : B.committed ⊆ B'.committed
  honest : ∀ j y, B'.mark j y ≠ none → j ∉ C ∧ y ∈ B'.made
  free : ∀ j a, B'.mark j (.attempt a) = some .free → a ∈ B'.committed
  spent : ∀ j y, B.mark j y = some .spent → B'.mark j y = some .spent
  masked : ∀ j y n, B.mark j y = some (.masked n) → B'.mark j y = some (.masked n) ∨ B'.mark j y = some .spent
  listed : ∀ j y n, B.mark j y = some (.listed n) → B'.mark j y = some (.listed n) ∨ B'.mark j y = some .spent ∨ j ∈ C' ∨
    ∀ (l : Listing p) i, l.base ∈ B.called j → l.coin = n → l.At i y → B.Dead l i
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o ∧ ∀ y, B.In j n y → B'.mark j y = B.mark j y

theorem Local.fades (h : B.Local C C') (f : Fades C C' B B') : B'.Local C C' := by
  have dead (l i) : B'.Dead l i ↔ B.Dead l i := by simp only [Dead, f.records]
  refine ⟨f.honest, f.free, fun j v e => ?_, f.called ▸ h.once, f.called ▸ h.before, fun j n o e => ?_, fun j hj l i y e a => ?_,
    fun j v e i hi κ a => ?_, ?_, ?_, f.called ▸ h.single⟩
  · rw [f.called] at e ⊢
    obtain ⟨a, b, c, d, g, k, m⟩ := h.called j v e
    exact ⟨a, b, c, d, f.spent _ _ g, k, fun x hx => f.committed (m x hx)⟩
  · obtain ⟨e', same⟩ := f.lists j n o e
    obtain ⟨a, b, c, d, g, k⟩ := h.opened j n o e'
    refine ⟨f.called ▸ a, b, c, d, f.called ▸ g, fun i x hx => ?_⟩
    obtain ⟨k₁, k₂⟩ := k i x hx
    exact ⟨(same _ (.inl k₁)).trans k₁, (same _ (by unfold In; rw [k₂]; split_ifs <;> simp)).trans k₂⟩
  · rw [f.called] at e; rw [dead]
    rcases h.held j hj l i y e a with ((b | b) | b) | b
    · rcases f.listed _ _ _ b with c | c | c | c
      exacts [.inl (.inl (.inl c)), .inl (.inr c), (hj c).elim, .inr (c l i e rfl a)]
    · exact .inl ((f.masked _ _ _ b).imp .inr id)
    · exact .inl (.inr (f.spent _ _ b))
    · exact .inr b
  · rw [f.called] at e
    rcases h.masked j v e i hi κ a with b | b
    exacts [f.masked _ _ _ b, .inr (f.spent _ _ b)]
  · simpa only [f.called, dead] using h.pair
  · simpa only [f.called, dead] using h.after
theorem Sound.fades (h : B.Sound C C') (f : Fades C C' B B') : B'.Sound C C' :=
  have ag (v) : B'.Agreed C v ↔ B.Agreed C v := by simp only [Agreed, f.called]
  ⟨h.toLocal.fades f, by simpa only [f.records, ag] using h.records, by simpa only [f.records, ag] using h.complete⟩

theorem Fades.grow (h : B.Local C C') (hc : B'.called = B.called) (hr : B'.records = B.records) (hm : B'.mark = B.mark) (hl : B'.lists = B.lists)
    (h₁ : B.made ⊆ B'.made) (h₂ : B.committed ⊆ B'.committed) : Fades C C' B B' :=
  ⟨hc, hr, h₂, fun j y e => (h.honest j y (hm ▸ e)).imp id fun a => h₁ a, fun j a e => h₂ (h.free j a (hm ▸ e)), fun _ _ e => hm ▸ e,
    fun _ _ _ e => .inl (hm ▸ e), fun _ _ _ e => .inl (hm ▸ e), fun _ _ _ e => ⟨hl ▸ e, fun _ _ => by rw [hm]⟩⟩

@[simp] theorem setMarks_mark (j f l y) : (B.setMarks j f).mark l y = if l = j then f y else B.mark l y := by
  by_cases e : l = j <;> simp [setMarks, e]
theorem leave_mark (j n keep l y) : (B.leave j n keep).mark l y =
    if l = j ∧ B.In j n y then some (if keep y then .free else .spent) else B.mark l y := by
  show (B.setMarks j _).mark l y = _
  rw [setMarks_mark]; by_cases e : l = j <;> simp [e]
theorem leave_lists (j n keep l m) : (B.leave j n keep).lists l m = if l = j ∧ m = n then none else B.lists l m := by
  by_cases e : l = j <;> simp [leave, e, update_apply]

/-- One mark changes, at an item that no list holds. -/
theorem Fades.one (h : B.Local C C') {j y m} (T) (hj : j ∉ C ∧ y ∈ B.made) (hy : ∀ n, ¬ B.In j n y) (hs : B.mark j y = some .spent → m = .spent)
    (hf : ∀ a, y = .attempt a → m = .free → a ∈ B.committed) :
    Fades C C' B { B.setMarks j (update (B.mark j) y (some m)) with took := T } := by
  have mk (l z) : Book.mark { B.setMarks j (update (B.mark j) y (some m)) with took := T } l z = if l = j ∧ z = y then some m else B.mark l z := by
    show (B.setMarks j _).mark l z = _
    rw [setMarks_mark]; by_cases e : l = j <;> simp [e, update_apply]
  have := h.honest; have := h.free
  refine ⟨rfl, rfl, fun _ e => e, fun l z e => ?_, fun l a e => ?_, fun l z e => ?_, fun l z n e => .inl ?_, fun l z n e => .inl ?_,
    fun l n o e => ⟨e, fun z a => ?_⟩⟩ <;> simp only [mk] at * <;> simp only [In, setMarks] at * <;> grind
/-- A list is forgotten. -/
theorem Fades.leave (h : B.Local C C') {j n} {keep : Item → Prop} (hk : ∀ y, keep y → B.mark j y = some (.listed n) ∧
    (∀ a, y = .attempt a → a ∈ B.committed) ∧ (j ∈ C' ∨ ∀ (l : Listing p) i, l.base ∈ B.called j → l.coin = n → l.At i y → B.Dead l i)) :
    Fades C C' B (B.leave j n keep) := by
  have := h.honest; have := h.free
  refine ⟨rfl, rfl, fun _ e => e, fun l z e => ?_, fun l a e => ?_, fun l z e => ?_, fun l z m e => ?_, fun l z m e => ?_, fun l m o e => ?_⟩
  · have : B.mark l z ≠ none := by rw [leave_mark] at e; simp only [In] at e; grind
    exact h.honest l z this
  · show a ∈ B.committed
    rw [leave_mark] at e; grind
  · rw [leave_mark]; simp only [In]; grind
  · rw [leave_mark]; simp only [In]; grind
  · rw [leave_mark]
    by_cases a : l = j ∧ B.In j n z
    · obtain ⟨rfl, a⟩ := a
      obtain rfl : m = n := by simp only [In] at a; grind
      by_cases k : keep z
      · exact .inr (.inr (hk z k).2.2)
      · simp [a, k]
    · rw [if_neg a]; exact .inl e
  · rw [leave_lists] at e
    refine ⟨by grind, fun z a => ?_⟩
    rw [leave_mark]; simp only [In] at *; grind
theorem Fades.close (h : B.Local C C') (j n) : Fades C C' B (B.leave j n fun _ => False) := Fades.leave h fun _ e => e.elim
theorem Fades.restart (h : B.Local C C') (j) :
    Fades C C' B { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none } := by
  have mk (l z) : Book.mark { B.setMarks j fun y => (B.mark j y).map fun _ => Mark.spent with lists := update B.lists j fun _ => none } l z =
      if l = j then (B.mark j z).map fun _ => .spent else B.mark l z := setMarks_mark ..
  refine ⟨rfl, rfl, fun _ e => e, fun l z e => h.honest l z ?_, fun l a e => h.free l a ?_, fun l z e => ?_, fun l z n e => ?_, fun l z n e => ?_,
    fun l n o e => ?_⟩
  · rw [mk] at e; split_ifs at e with a
    · subst a; intro x; simp [x] at e
    · exact e
  · rw [mk] at e; split_ifs at e with a
    · simp at e
    · exact e
  · rw [mk]; split_ifs with a
    · subst a; simp [e]
    · exact e
  · rw [mk]; split_ifs with a
    · subst a; simp [e]
    · exact .inl e
  · rw [mk]; split_ifs with a
    · subst a; simp [e]
    · exact .inl e
  · by_cases a : l = j
    · subst a; simp at e
    · exact ⟨by simpa [update_of_ne a] using e, fun z _ => by rw [mk, if_neg a]⟩
/-- A party reclaims. -/
theorem Fades.reclaim (h : B.Local C C') {j n i o} (ho : B.lists j n = some o)
    (hr : j ∈ C' ∨ ∃ r ∈ B.records n, r.list = o.view.list ∧ r.passed = some i) : Fades C C' B (B.leave j n fun y =>
      B.mark j y = some (.listed n) ∧ ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit) := by
  obtain ⟨a, b, -⟩ := h.opened j n o ho
  obtain ⟨-, -, va, -, -, -, cm⟩ := h.called j _ a
  refine Fades.leave h fun y ⟨e, x, hx, hy⟩ => ⟨e, fun t ht => ?_, hr.imp id fun ⟨r, r₁, r₂, r₃⟩ l k c d g => ?_⟩
  · subst ht
    rcases hy with hy | hy
    · exact Item.attempt.inj hy ▸ cm x (List.mem_of_mem_drop hx)
    · cases hy
  · obtain rfl : l = o.view.list := h.once j _ c _ a (d.trans b.symm)
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_drop] at ht
    obtain rfl := g.unique va.2.2.2.2 ⟨x, ht, hy⟩
    exact ⟨r, b ▸ r₁, r₂, i, by omega, r₃⟩
end Book

end MoulinTables
