import LargeTables.Statement.Signers
import MoulinTables.Proof.Use.Sound

/-! # The invariant of the book, and the acts that change marks alone -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position)
open MoulinTables.Listing (mem_items at_attempt at_kit)
variable {p : Profile}

/-- The view of step 1. -/
abbrev baseOf (l : Listing p) : View p := { list := l }
/-- The view of step 2. -/
abbrev tossed (l : Listing p) (t : p.Toss) : View p := { list := l, toss := some t }
/-- The tests on a list that read no mark. -/
def Valid (l : Listing p) : Prop := #l.signers = p.T ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.most ∧ l.items.Nodup
theorem mem_all {l : Listing p} {y} : y ∈ l.all ↔ y = .coin l.coin ∨ ∃ i, l.At i y := by rw [Listing.all, List.mem_cons, mem_items]
theorem at_attempt' {l : Listing p} {i a} (h : l.At i (.attempt a)) : ∃ x, l.positions[i]? = some x ∧ x.attempt = a := by
  obtain ⟨x, e, a | a⟩ := h
  · exact ⟨x, e, (Item.attempt.inj a).symm⟩
  · cases a

/-- Two signer sets share an honest party. -/
theorem exists_common (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) {l l' : Listing p} (h : Valid l) (h' : Valid l') :
    ∃ j, j ∈ l.signers ∧ j ∈ l'.signers ∧ j ∉ C := by
  have a := card_union_add_card_inter l.signers l'.signers
  have b : #(l.signers ∪ l'.signers) ≤ p.N := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have c := le_card_sdiff C (l.signers ∩ l'.signers)
  have d := ok.overlap
  obtain ⟨j, e⟩ := card_pos.1 (show 0 < #((l.signers ∩ l'.signers) \ C) by rw [h.1, h'.1] at a; omega)
  exact ⟨j, (mem_inter.1 (mem_sdiff.1 e).1).1, (mem_inter.1 (mem_sdiff.1 e).1).2, (mem_sdiff.1 e).2⟩

variable (C : Finset p.Party) (B : Book p)
/-- An earlier position of this complete list has passed. -/
def Dead (l : Listing p) (i : ℕ) : Prop := ∃ r, B.records l.coin = some r ∧ r.list = l ∧ ∃ k < i, r.passed = some k
/-- The list holds the item at this party, or the item is spent. -/
def Bound (j : p.Party) (n : Name) (y : Item) : Prop := B.mark j y = some (.listed n) ∨ B.mark j y = some .spent

/-- What holds at each party. -/
structure Local : Prop where
  honest : ∀ j y, B.mark j y ≠ none → j ∉ C ∧ y ∈ B.made
  free : ∀ j a, B.mark j (.attempt a) = some .free → a ∈ B.committed
  called : ∀ j, ∀ v ∈ B.called j, j ∈ v.list.signers ∧ j ∉ C ∧ Valid v.list ∧ baseOf v.list ∈ B.called j ∧
    Bound B j v.list.coin (.coin v.list.coin) ∧ (∀ x ∈ v.list.positions, x.attempt ∈ B.committed) ∧ ∀ t, v.toss = some t → tossed v.list t ∈ B.called j
  once : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → v.list = v'.list
  toss : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → ∀ t t', v.toss = some t → v'.toss = some t' → t = t'
  opened : ∀ j n o, B.lists j n = some o → o.view ∈ B.called j ∧ o.view.list.coin = n ∧
    (o.view.toss = none → ∀ v ∈ B.called j, v.list.coin = n → v = baseOf o.view.list) ∧
    (o.view.toss ≠ none → o.chals.length = o.view.list.positions.length) ∧ (∀ v ∈ B.called j, v.list.coin = n → v.sent ≤ o.view.sent) ∧
    ∀ y ∈ o.view.list.all, B.mark j y = some (.listed n)
  kits : ∀ j (l : Listing p) i κ, baseOf l ∈ B.called j → l.At i (.kit κ) → Bound B j l.coin (.kit κ)
  held : ∀ j (l : Listing p) i y, baseOf l ∈ B.called j → l.At i y → Bound B j l.coin y ∨ Dead B l i
  pair : ∀ j (l l' : Listing p) i i' y, baseOf l ∈ B.called j → baseOf l' ∈ B.called j → l ≠ l' → l.At i y → l'.At i' y → Dead B l i ∨ Dead B l' i'
  single : ∀ j (l l' : Listing p) i i' κ, baseOf l ∈ B.called j → baseOf l' ∈ B.called j → l.At i (.kit κ) → l'.At i' (.kit κ) → l = l'

/-- What holds of the records. -/
structure Recorded : Prop where
  records : ∀ n r, B.records n = some r → r.list.coin = n ∧ Valid r.list ∧ B.Agreed C (baseOf r.list) ∧
    (r.numbers ≠ [] → ∃ t, B.Agreed C (tossed r.list t) ∧ (r.true → t = r.toss)) ∧ (r.true → r.numbers ≠ []) ∧ (0 < r.ready → r.true) ∧
    ∀ k, r.passed = some k → r.asked = k + 1
  complete : ∀ l : Listing p, Valid l → B.Agreed C (baseOf l) → ∃ r, B.records l.coin = some r ∧ r.list = l

structure Sound : Prop extends Local C B, Recorded C B

variable {C B} {B' : Book p}
/-- A change of marks, and lists that are forgotten. -/
structure Fades (C : Finset p.Party) (B B' : Book p) : Prop where
  called : B'.called = B.called
  records : B'.records = B.records
  committed : B.committed ⊆ B'.committed
  honest : ∀ j y, B'.mark j y ≠ none → j ∉ C ∧ y ∈ B'.made
  free : ∀ j a, B'.mark j (.attempt a) = some .free → a ∈ B'.committed
  spent : ∀ j y, B.mark j y = some .spent → B'.mark j y = some .spent
  listed : ∀ j y n, B.mark j y = some (.listed n) → B'.mark j y = some (.listed n) ∨ B'.mark j y = some .spent ∨
    (∃ a, y = .attempt a) ∧ ∀ (l : Listing p) i, baseOf l ∈ B.called j → l.coin = n → l.At i y → Dead B l i
  lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o ∧ ∀ y, B.mark j y = some (.listed n) → B'.mark j y = some (.listed n)

theorem Local.fades (h : Local C B) (f : Fades C B B') : Local C B' := by
  have dead (l i) : Dead B' l i ↔ Dead B l i := by simp only [Dead, f.records]
  have bound {j n y} (b : Bound B j n y) (hy : ∀ a, y ≠ .attempt a) : Bound B' j n y := by
    rcases b with b | b
    · rcases f.listed _ _ _ b with c | c | ⟨⟨a, c⟩, -⟩
      exacts [.inl c, .inr c, (hy a c).elim]
    · exact .inr (f.spent _ _ b)
  refine ⟨f.honest, f.free, fun j v e => ?_, f.called ▸ h.once, f.called ▸ h.toss, fun j n o e => ?_,
    fun j l i κ e a => bound (h.kits j l i κ (f.called ▸ e) a) nofun, fun j l i y e a => ?_, ?_, f.called ▸ h.single⟩
  · rw [f.called] at e ⊢
    obtain ⟨a, b, c, d, g, m, t⟩ := h.called j v e
    exact ⟨a, b, c, d, bound g nofun, fun x hx => f.committed (m x hx), t⟩
  · obtain ⟨e', same⟩ := f.lists j n o e
    obtain ⟨a, b, c, d, g, k⟩ := h.opened j n o e'
    exact ⟨f.called ▸ a, b, f.called ▸ c, d, f.called ▸ g, fun y hy => same y (k y hy)⟩
  · rw [f.called] at e; rw [dead]
    rcases h.held j l i y e a with (b | b) | b
    · rcases f.listed _ _ _ b with c | c | c
      exacts [.inl (.inl c), .inl (.inr c), .inr (c.2 l i e rfl a)]
    · exact .inl (.inr (f.spent _ _ b))
    · exact .inr b
  · simpa only [f.called, dead] using h.pair
theorem Sound.fades (h : Sound C B) (f : Fades C B B') : Sound C B' :=
  have ag (v) : B'.Agreed C v ↔ B.Agreed C v := by simp only [Agreed, f.called]
  ⟨h.toLocal.fades f, by simpa only [f.records, ag] using h.records, by simpa only [f.records, ag] using h.complete⟩

theorem Fades.grow (h : Local C B) (hc : B'.called = B.called) (hr : B'.records = B.records) (hm : B'.mark = B.mark) (hl : B'.lists = B.lists)
    (h₁ : B.made ⊆ B'.made) (h₂ : B.committed ⊆ B'.committed) : Fades C B B' :=
  ⟨hc, hr, h₂, fun j y e => (h.honest j y (hm ▸ e)).imp id fun a => h₁ a, fun j a e => h₂ (h.free j a (hm ▸ e)), fun _ _ e => hm ▸ e,
    fun _ _ _ e => .inl (hm ▸ e), fun _ _ _ e => ⟨hl ▸ e, fun _ e => by rw [hm]; exact e⟩⟩

@[simp] theorem setMarks_mark (j f l y) : (B.setMarks j f).mark l y = if l = j then f y else B.mark l y := by
  by_cases e : l = j <;> simp [setMarks, e]
theorem leave_mark (j n keep l y) : (B.leave j n keep).mark l y =
    if l = j ∧ B.mark j y = some (.listed n) then some (if keep y then .free else .spent) else B.mark l y := by
  show (B.setMarks j _).mark l y = _
  rw [setMarks_mark]; by_cases e : l = j <;> simp [e]
theorem leave_lists (j n keep l m) : (B.leave j n keep).lists l m = if l = j ∧ m = n then none else B.lists l m := by
  by_cases e : l = j <;> simp [leave, e, update_apply]

/-- One mark changes, at an item that no list holds. -/
theorem Fades.one (h : Local C B) {j y m} (T) (hj : j ∉ C ∧ y ∈ B.made) (hy : ∀ n, B.mark j y ≠ some (.listed n))
    (hs : B.mark j y = some .spent → m = .spent) (hf : ∀ a, y = .attempt a → m = .free → a ∈ B.committed) :
    Fades C B { B.setMarks j (update (B.mark j) y (some m)) with took := T } := by
  have mk (l z) : Book.mark { B.setMarks j (update (B.mark j) y (some m)) with took := T } l z = if l = j ∧ z = y then some m else B.mark l z := by
    show (B.setMarks j _).mark l z = _
    rw [setMarks_mark]; by_cases e : l = j <;> simp [e, update_apply]
  have := h.honest; have := h.free
  refine ⟨rfl, rfl, fun _ e => e, fun l z e => ?_, fun l a e => ?_, fun l z e => ?_, fun l z n e => .inl ?_,
    fun l n o e => ⟨e, fun z a => ?_⟩⟩ <;> simp only [mk] at * <;> simp only [setMarks] at * <;> grind
/-- A list is forgotten. -/
theorem Fades.leave (h : Local C B) {j n} {keep : Item → Prop} (hk : ∀ y, keep y → ∃ a, y = .attempt a ∧ a ∈ B.committed ∧
    ∀ (l : Listing p) i, baseOf l ∈ B.called j → l.coin = n → l.At i y → Dead B l i) : Fades C B (B.leave j n keep) := by
  have := h.honest; have := h.free
  refine ⟨rfl, rfl, fun _ e => e, fun l z e => ?_, fun l a e => ?_, fun l z e => ?_, fun l z m e => ?_, fun l m o e => ?_⟩
  · have : B.mark l z ≠ none := by rw [leave_mark] at e; grind
    exact h.honest l z this
  · show a ∈ B.committed
    rw [leave_mark] at e; grind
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
theorem Fades.close (h : Local C B) (j n) : Fades C B (B.leave j n fun _ => False) := Fades.leave h fun _ e => e.elim
theorem Fades.restart (h : Local C B) (j) :
    Fades C B { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none } := by
  have mk (l z) : Book.mark { B.setMarks j fun y => (B.mark j y).map fun _ => Mark.spent with lists := update B.lists j fun _ => none } l z =
      if l = j then (B.mark j z).map fun _ => .spent else B.mark l z := setMarks_mark ..
  refine ⟨rfl, rfl, fun _ e => e, fun l z e => h.honest l z ?_, fun l a e => h.free l a ?_, fun l z e => ?_, fun l z n e => ?_, fun l n o e => ?_⟩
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
  · by_cases a : l = j
    · subst a; simp at e
    · exact ⟨by simpa [update_of_ne a] using e, fun z b => by rw [mk, if_neg a]; exact b⟩
/-- A party reclaims on a position that has passed. -/
theorem Fades.reclaim (h : Local C B) {j n i o r} (ho : B.lists j n = some o) (r₁ : B.records n = some r) (r₂ : r.list = o.view.list)
    (r₃ : r.passed = some i) : Fades C B (B.free j n i) := by
  obtain ⟨a, b, -⟩ := h.opened j n o ho
  obtain ⟨-, -, va, -, -, cm, -⟩ := h.called j _ a
  refine Fades.leave h fun y ⟨o', e, x, hx, hy⟩ => ?_
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans e)
  refine ⟨_, hy, cm x (List.mem_of_mem_drop hx), fun l k c d g => ?_⟩
  obtain rfl : l = o.view.list := h.once j _ c _ a (d.trans b.symm)
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hx
  rw [List.getElem?_drop] at ht
  obtain rfl := g.unique va.2.2.2 ⟨x, ht, .inl hy⟩
  exact ⟨r, b ▸ r₁, r₂, i, by omega, r₃⟩

end LargeTables.Signer.Using
