import RobustTables.Proof.Sound.Books

/-! # Progress: the books after a list -/
noncomputable section
namespace RobustTables.Sound.Session
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {g : X.Fixed} {Z : X.Cheats} {next : Books p → Turn p}
  {B : Books p} {u u' : Both' Z} {ε : ℝ}

theorem mem_items {l : Listing p} {y : Item} : y ∈ l.items ↔ ∃ x ∈ l.positions, y = .attempt x.attempt ∨ y = .kit x.kit := by
  simp only [Listing.items, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
/-- The books with the items of a list taken out, but for those from the positions `a` and `n` on. -/
def spent (B : Books p) (l : Listing p) (r : Ending p) (a n : ℕ) : Books p := { B with
  attempts := B.attempts.filter fun y => y.attempt ∉ (l.positions.take a).map (·.attempt)
  kits := B.kits.filter (· ∉ (l.positions.take n).map (·.kit)), coins := B.coins.filter (· ≠ l.coin), lists := (l, B.sum, r) :: B.lists }
theorem drop_of_not_take {α β : Type} {l : List α} {f : α → β} {n : ℕ} {x : α} (hx : x ∈ l) (h : f x ∉ (l.take n).map f) : x ∈ l.drop n := by
  rw [← List.take_append_drop n l, List.mem_append] at hx
  exact hx.resolve_left fun e => h (List.mem_map_of_mem e)
theorem Inv.spent (i : Inv C C' key g Z next B u) {Q l plan r} (ad : B.Admits X Q (.list l plan)) (s : Firm.Set C key g Z u') (b : Beside Z l u u')
    (sound : r.Sound C g.hash key u'.2.2.2 l B.sum) {a n : ℕ}
    (free : ∀ j ∈ l.signers \ C, (∀ x ∈ l.positions.drop a, u'.2.2.1.desk.book.mark j (.attempt x.attempt) = some .free) ∧
      ∀ x ∈ l.positions.drop n, u'.2.2.1.desk.book.mark j (.kit x.kit) = some .free) : Inv C C' key g Z next (spent B l r a n) u' := by
  obtain ⟨-, -, -, -, -, -, coin, stock, -⟩ := ad
  have fresh (c) (h : Fresh c u.2) (nb : ¬ Begun B c) : Fresh c u'.2 :=
    ⟨b.front ▸ h.stage, b.front ▸ h.spoiled, b.front ▸ h.chosen, b.made ▸ h.made, b.front ▸ h.summed, b.committed ▸ h.committed⟩
  have begun (y) (h : y ∈ .coin l.coin :: l.items) : Begun B (X.batch y) := by
    rcases List.mem_cons.1 h with rfl | h
    · exact (i.others _ (List.mem_append_right _ (List.mem_map_of_mem coin))).1
    · obtain ⟨x, hx, rfl | rfl⟩ := mem_items.1 h
      · obtain ⟨y, hy, e, -⟩ := (stock x hx).2; exact e ▸ i.given y (i.attempts y hy).1
      · exact (i.others _ (List.mem_append_left _ (List.mem_map_of_mem (stock x hx).1))).1
  have hon (a) : g.honest C' key u'.2.1 u'.2.2.2 a = g.honest C' key u.2.1 u.2.2.2 a := by
    obtain ⟨T, e, -⟩ := b.vault
    rw [b.front, e]; rfl
  refine ⟨s, i.blame, i.events, i.failed, fun c h => fresh c (i.fresh c h) h, b.tries ▸ i.tries, b.fixed ▸ i.fixed, fun y hy => ?_, fun y hy => ?_,
    fun j c h => ?_, i.given, i.once, i.joined, fun y hy => ?_, fun y hy x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨hy, out⟩ := List.mem_filter.1 hy
    refine ⟨(i.attempts y hy).1, fun j hj => ⟨?_, b.took ▸ ((i.attempts y hy).2 j hj).2⟩⟩
    by_cases c : j ∉ l.signers ∨ .attempt y.attempt ∉ Item.coin l.coin :: l.items
    · exact b.free j _ c ((i.attempts y hy).2 j hj).1
    · simp only [not_or, not_not, List.mem_cons, reduceCtorEq, false_or, mem_items, or_false, Item.attempt.injEq] at c
      obtain ⟨c, x, hx, e⟩ := c
      exact e ▸ (free j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩)).1 x (drop_of_not_take hx (e ▸ of_decide_eq_true out))
  · have old : y ∈ B.kits.map Item.kit ++ B.coins.map Item.coin :=
      (((List.filter_sublist).map _).append ((List.filter_sublist).map _)).subset hy
    refine ⟨(i.others y old).1, fun j hj => ?_⟩
    by_cases c : j ∉ l.signers ∨ y ∉ Item.coin l.coin :: l.items
    · exact b.free j _ c ((i.others y old).2 j hj)
    · simp only [not_or, not_not] at c
      rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy <;> obtain ⟨-, out⟩ := List.mem_filter.1 hz
      · simp only [List.mem_cons, reduceCtorEq, false_or, mem_items, Item.kit.injEq] at c
        obtain ⟨c, x, hx, e⟩ := c
        exact e ▸ (free j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩)).2 x (drop_of_not_take hx (e ▸ of_decide_eq_true out))
      · simp only [List.mem_cons, reduceCtorEq, mem_items, Item.coin.injEq, or_self, and_false, exists_false, or_false] at c
        exact (of_decide_eq_true out c.2).elim
  · by_cases e : c = l.coin
    · exact ⟨e ▸ begun _ List.mem_cons_self, fun h => of_decide_eq_true (List.mem_filter.1 h).2 e⟩
    · rw [b.answered j c e] at h
      exact ⟨(i.answered j c h).1, fun h' => (i.answered j c h).2 (List.mem_of_mem_filter h')⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨fun x hx => b.made ▸ made_of_fixed i.set (i.fixed x (begun x hx)), sound⟩
    · exact ⟨b.made ▸ (i.lists y hy).1, (i.lists y hy).2.kept (b.kept _)⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨y, hy, e, e'⟩ := (stock x hx).2
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun z : Stock => decide (z.attempt = x.attempt))).2 ⟨y, hy, decide_eq_true e⟩)
      have : y' = y := i.once y' (i.attempts y' (List.mem_of_find?_eq_some hy')).1 y (i.attempts y hy).1
        ((by simpa using List.find?_some hy' : y'.attempt = x.attempt).trans e.symm)
      have e'' : B.sum x.attempt = y.e := by rw [Books.sum, hy', this]; rfl
      show (⟨x.attempt, B.sum x.attempt, x.commit⟩ : Stock) ∈ B.given
      rw [e'', ← e, ← e']; exact (i.attempts y hy).1
    · exact i.listed y hy x hx
  · rw [hon]; intro m c; exact i.clean y hy ((clean_congr (by rw [b.roots]) _).1 c)

/-- One list. -/
theorem Inv.list (k : Keeps) (k' : KeepsNet) (sv : Serves) (fine : X.Fine C C' ε) {Q : ℕ} (i : Inv C C' key g Z next B u) {l plan r}
    (ad : B.Admits X Q (.list l plan)) (h : Runs' C C' Q key g Z (serve' key.pub B.sum l plan) u r u') : Inv C C' key g Z next (B.afterList l r) u' := by
  obtain ⟨act, card, mk, nd, ne, short, coin, stock, sum, chain⟩ := id ad
  have item (y) (h : y ∈ .coin l.coin :: l.items) : Begun B (X.batch y) ∧ ∀ j ∈ X.makers y \ C, u.2.2.1.desk.book.mark j y = some .free := by
    rcases List.mem_cons.1 h with rfl | h
    · exact i.others _ (List.mem_append_right _ (List.mem_map_of_mem coin))
    · obtain ⟨x, hx, rfl | rfl⟩ := mem_items.1 h
      · obtain ⟨y, hy, e, -⟩ := (stock x hx).2
        exact e ▸ ⟨i.given y (i.attempts y hy).1, fun j hj => ((i.attempts y hy).2 j hj).1⟩
      · exact i.others _ (List.mem_append_left _ (List.mem_map_of_mem (stock x hx).1))
  have into {y} (h : y ∈ .coin l.coin :: l.items) {j} (hj : j ∈ l.signers \ C) : j ∈ X.makers y \ C := sdiff_subset_sdiff (mk y h) le_rfl hj
  obtain ⟨b, sound, free⟩ := sv p X C C' Q ε key g Z fine B.sum l plan u r u' i.set ⟨card, mk, nd, ne, short⟩ (fun j hj => ⟨fun y h => (item y h).2 j (into h hj),
    fun x hx => by
      obtain ⟨y, hy, e, e'⟩ := (stock x hx).2
      rw [← e, ← e']
      exact ((i.attempts y hy).2 j (e ▸ into (List.mem_cons_of_mem _ (mem_items.2 ⟨x, hx, .inl rfl⟩)) hj)).2,
    by_contra fun c => (i.answered j _ c).2 coin⟩) (fun y h => i.fixed y (item y h).1) sum chain h
  have s := (i.set.runs' k k' fine h).1
  have all : Inv C C' key g Z next (Session.spent B l r 16 16) u' := i.spent ad s b sound fun j _ => by simp [List.drop_eq_nil_of_le short]
  cases r with
  | signed n m σ => exact i.spent ad s b sound free
  | missed n m => exact i.spent ad s b sound free
  | refused => exact all
  | unpicked => exact all
  | stalled => exact all
  | event e made =>
    have sf := suffer (B := Session.spent B l (.event e made) 16 16) (e := e) ⟨sound.1, sound.2.1⟩ act all.blame all.events
    exact { all with blame := sf.1, events := sf.2 }

end RobustTables.Sound.Session
