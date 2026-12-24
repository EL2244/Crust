import Refine.Yedoma.Proof.Layout.Facts
import Refine.Yedoma.Proof.Layout.PurePools
/-! # Pools, and bounds on the entries that they take -/
namespace Refine.Yedoma
open Deal (Pool Lines upto)
open yedoma.profile (Kind)
open Pure (partsOf keysOf keysOf_facts keysOf_concat known_cons look shape_le)
open Classical
variable {p : Profile} {o : Order} {lots : List Lot} {s : ℕ} {carried : List New}

/-- The price of the lines of some pools, and a sixteenth of the price of opening their entries. -/
def cost (pools : List Pool) : ℕ := (pools.map fun p => 145 * (p.lines / 16 + 150) + 7 * (p.lines + 25)).sum
theorem cost_ge (pools : List Pool) : (pools.map fun p => 128 * (p.lines / 16 + 150) + 4 * (p.lines + 25)).sum ≤ cost pools ∧
    580 * (pools.map (·.lines / 16 + 150)).sum + 7 * (pools.map fun p => 4 * (p.lines + 25)).sum ≤ 4 * cost pools := by
  induction pools with
  | nil => simp [cost]
  | cons x l ih => simp only [cost, List.map_cons, List.sum_cons] at *; omega
theorem cost_le (pools : List Pool) : 16 * cost pools ≤ 257 * (pools.map (·.lines)).sum + 350800 * pools.length := by
  induction pools with
  | nil => simp [cost]
  | cons x l ih => simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *; omega
/-- The most items of one kind in a slot, and the bound on the cost of a slot. -/
def perSlot (p : Profile) : ℕ := upTo 64 p.slots
def slotCost (p : Profile) : ℕ := 122701 * perSlot p + 420000
theorem perSlot_le (hp : p.Valid) : p.slots ≤ 9 ∧ p.slots * perSlot p ≤ 72 ∧ perSlot p ≤ 64 := by
  have h9 : 1 ≤ p.slots ∧ p.slots ≤ 9 := by
    have := hp.sizes
    rcases hp.packs with h | ⟨h1, h2, h3, h4, -⟩
    · omega
    · have := hp.forms.1 h4
      have c := hp.code
      have : p.f ≠ 9 ∧ p.f ≠ 10 := ⟨fun e => by simp [e, Code.of] at c, fun e => by simp [e, Code.of] at c⟩
      omega
  refine ⟨h9.2, ?_⟩
  obtain ⟨h1, h2⟩ := h9
  simp only [perSlot]
  generalize p.slots = n at *
  interval_cases n <;> simp [upTo]
/-- A price of this form, on all slots. -/
theorem on_slots (hp : p.Valid) {n : ℕ} (h : n ≤ p.slots) (a b : ℕ) : n * (a * perSlot p + b) ≤ 72 * a + 9 * b := by
  obtain ⟨h1, h2, -⟩ := perSlot_le hp
  have := Nat.mul_le_mul_right a ((Nat.mul_le_mul_right _ h).trans h2)
  have := Nat.mul_le_mul_right b (h.trans h1)
  rw [Nat.mul_add, Nat.mul_comm a, ← Nat.mul_assoc]; omega
theorem sqrt_le (x : ℕ) : 64 * x.sqrt ≤ x + 1024 := by
  have := Nat.sqrt_le x
  nlinarith [sq_nonneg ((x.sqrt : ℤ) - 32)]
theorem longLines_le (x : ℕ) : 448 * longLines x ≤ 520 * x + 8640 := by
  have := sqrt_le x
  have h : longLines x * 7340032 ≤ (x + x.sqrt) * 8380417 + 7340032 - 1 := Nat.div_mul_le_self _ _
  omega
theorem shortLines_le (x : ℕ) : 61440 * shortLines x ≤ 66365 * x + 1237568 := by
  have := sqrt_le x
  simp only [shortLines, upTo]; split <;> omega
theorem Code.Known.lines_pos {k : Code} (h : k.Known) : 0 < k.lines ∧ 0 < k.words ∧ k.leadersOf < k.words ∧ k.lines ≤ 25 := by
  have := h.cases
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
theorem leaders_code (h : 0 < p.leaders) : p.codeOf = .leaders p.leaders := by
  simp only [Profile.leaders] at *
  cases e : p.codeOf <;> simp_all [Code.leadersOf]
theorem map_range_at {α : Type} [Inhabited α] (f : ℕ → α) {n k : ℕ} (h : k < n) : ((List.range n).map f)[k]! = f k := by simp [h]
theorem known_mem {l c r} (h : o.known l c = some r) : ∀ y ∈ r, y ∈ o.kept ++ o.fresh ∨ y ∈ c := by
  induction l generalizing c r with
  | nil => simp only [Order.known] at h; split at h <;> simp_all
  | cons x l ih =>
    obtain ⟨y, r', rfl, hy, h'⟩ := known_cons (x := x.1) (k := x.2) h
    intro z m
    rcases List.mem_cons.1 m with rfl | m
    · cases e : x.1 <;> simp only [e, look, Order.news] at hy
      · left; split at hy <;> simp [List.mem_of_getElem? hy]
      · exact .inr (List.mem_of_head? hy)
    · exact (ih h' z m).imp_right List.mem_of_mem_drop
theorem turns_lt (hf : o.Fits p carried) (hp : p.Valid) (hc : ∀ x ∈ carried, x.turn < lanes) (a : ℕ) : (turns o carried)[a]! < lanes := by
  obtain ⟨h1, all, hall, -⟩ := hf
  have hall : o.known o.named carried = some all := hall
  have := hp.sizes
  have z : (0 : ℕ) < lanes := by simp [lanes]
  by_cases ha : a < o.attempts.length
  · simp only [turns, hall, Option.getD_some, map_range_at _ ha]
    by_cases h2 : 2 * a < all.length
    · rw [getElem!_pos all _ h2]
      rcases known_mem hall _ (List.getElem_mem h2) with m | m
      · have := h1 _ m
        simp only [lanes]; split at this <;> omega
      · exact hc _ m
    · rw [getElem!_neg all _ h2]; exact z
  · rw [getElem!_neg (turns o carried) _ (by simpa [turns] using ha)]; exact z
theorem noncePools_eq : noncePools p o lots = let all := lots.zipIdx.flatMap (partsOf o)
    ((keysOf all).map fun k => ⟨longLines (placesOf lots ((all.filter (·.1 = k)).map (·.2))), k.slot, if 0 < p.leaders then some k.turn else none⟩,
      (keysOf all).map fun k => (all.filter (·.1 = k)).map (·.2)) := rfl
theorem noncePools_bare {lots' : List Lot} (h : lots'.map Lot.bare = lots.map Lot.bare) : noncePools p o lots' = noncePools p o lots := by
  have key (l : List Lot) : noncePools p o (l.map Lot.bare) = noncePools p o l := by
    have h1 : (l.map Lot.bare).zipIdx.flatMap (partsOf o) = l.zipIdx.flatMap (partsOf o) := by
      rw [List.zipIdx_map, List.flatMap_map]; rfl
    have h2 : placesOf (l.map Lot.bare) = placesOf l := by
      funext x; simp only [placesOf]; congr 1
      refine List.map_congr_left fun y _ => ?_
      by_cases c : y.1 < l.length <;> simp [c, Lot.size, Lot.bare]
    simp only [noncePools_eq, h1, h2]
  rw [← key lots', h, key]
theorem keysOf_mem {all : List (New × ℕ × ℕ)} {k} (h : k ∈ keysOf all) : ∃ x ∈ all, x.1 = k := by
  induction all using List.reverseRecOn with
  | nil => simp [keysOf] at h
  | append_singleton l x ih =>
    rw [keysOf_concat] at h
    split at h
    · obtain ⟨y, m, e⟩ := ih h; exact ⟨y, by simp [m], e⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, m, e⟩ := ih h; exact ⟨y, by simp [m], e⟩
      · exact ⟨x, by simp, by simp at h; exact h.symm⟩
theorem mem_parts {y} : y ∈ lots.zipIdx.flatMap (partsOf o) ↔ y.2.1 < lots.length ∧ lots[y.2.1]!.kind ≠ .Low ∧ y.2.2 < lots[y.2.1]!.count ∧
    y.1 = (o.news lots[y.2.1]!.kind)[lots[y.2.1]!.first + y.2.2]! := by
  simp only [List.mem_flatMap, partsOf]
  constructor
  · rintro ⟨⟨x, g⟩, hx, hy⟩
    obtain ⟨hg, e⟩ := List.mem_zipIdx' hx
    split at hy <;> simp only [List.not_mem_nil, List.mem_map, List.mem_range] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    simp only [getElem!_pos lots g hg, ← e]
    exact ⟨hg, ‹_›, ha, trivial⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [getElem!_pos lots _ h1] at h2 h3 h4
    refine ⟨(lots[y.2.1], y.2.1), List.mem_zipIdx_iff_getElem?.2 (by simp [h1]), ?_⟩
    simp only [h2, if_false, List.mem_map, List.mem_range]
    exact ⟨_, h3, by rw [← h4]⟩
theorem upTo_mono {a b c : ℕ} (h : a ≤ b) : upTo a c ≤ upTo b c := Nat.div_le_div_right (by omega)
/-- The counts of the lots of a slot. -/
theorem lotsIn_counts (ho : o.Formed) : ((lotsIn p o s).1.zipIdx.flatMap (partsOf o)).length ≤ 2 * min 64 (perSlot p) ∧
    ((lotsIn p o s).1.map (·.lanes)).sum ≤ 58 * perSlot p ∧ (∀ x ∈ (lotsIn p o s).1, x.count ≤ perSlot p) ∧
    ((lotsIn p o s).1.map fun x => x.size * x.count).sum ≤ 2816 * perSlot p := by
  obtain ⟨h1, h2, h3, -⟩ := ho.counts
  have key (c : ℕ) (hc : c ≤ 64) : (share p c s).2 ≤ perSlot p ∧ (share p c s).2 ≤ 64 :=
    ⟨share_le.2.trans (upTo_mono hc), by have := (share_le (p := p) (count := c) (s := s)).1; omega⟩
  have a := key _ h1
  have b := key _ h2
  have c := key _ h3
  simp only [lotsIn, List.foldl]
  generalize share p o.kept.length s = x at *
  generalize share p o.fresh.length s = y at *
  generalize share p o.attempts.length s = z at *
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  simp only at a b c
  by_cases hx : 0 < x2 <;> by_cases hy : 0 < y2 <;> by_cases hz : 0 < z2 <;> simp [hx, hy, hz, Lot.lanes, Lot.size, shape, partsOf] <;> omega
theorem placesOf_le {parts : List (ℕ × ℕ)} (h : ∀ y ∈ parts, lots[y.1]!.kind ≠ .Low) : parts.length ≤ placesOf lots parts ∧
    placesOf lots parts ≤ 768 * parts.length := by
  induction parts with
  | nil => simp [placesOf]
  | cons y l ih =>
    have := ih fun z m => h z (by simp [m])
    have h1 : 1 ≤ lots[y.1]!.size ∧ lots[y.1]!.size ≤ 768 := by
      have := h y (by simp)
      simp only [Lot.size]; generalize lots[y.1]!.kind = k at *; cases k <;> simp [shape] at this ⊢
    simp only [placesOf, List.map_cons, List.sum_cons, List.length_cons] at *; omega
theorem noncePools_spec (hp : p.Valid) (ho : o.Formed) (hf : o.Fits p carried) : let lots := (lotsIn p o s).1
    let x := noncePools p o lots
    x.1.length = x.2.length ∧ x.1.length ≤ 128 ∧ (x.1 ≠ [] ↔ ∃ y ∈ lots, y.kind ≠ .Low) ∧
    (∀ P ∈ x.1, 0 < P.lines ∧ P.slot < p.slots ∧ ∀ t ∈ P.turn, t < lanes) ∧
    ∀ k ∈ x.2, k.length ≤ 128 ∧ ∀ y ∈ k, y.1 < lots.length ∧ lots[y.1]!.kind ≠ .Low ∧ y.2 < lots[y.1]!.count := by
  intro lots x
  have hc := (lotsIn_counts (p := p) (s := s) ho).1
  have hs := (Pure.lotsIn_small (P := p) ho s).2.2
  obtain ⟨k1, k2, k3⟩ := keysOf_facts (lots.zipIdx.flatMap (partsOf o))
  have hx : x = _ := noncePools_eq
  simp only at hx
  have parts (k : New) : ∀ y ∈ ((lots.zipIdx.flatMap (partsOf o)).filter (·.1 = k)).map (·.2),
      y.1 < lots.length ∧ lots[y.1]!.kind ≠ .Low ∧ y.2 < lots[y.1]!.count := by
    intro y m
    obtain ⟨z, m', rfl⟩ := List.mem_map.1 m
    have := mem_parts.1 (List.mem_filter.1 m').1
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  rw [hx]
  refine ⟨by simp, by rw [List.length_map]; exact k2.trans (hc.trans (by omega)), ?_, fun P m => ?_, fun k m => ?_⟩
  · rw [Ne, List.map_eq_nil_iff]
    constructor
    · intro h
      obtain ⟨k, m⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨y, m, -⟩ := keysOf_mem m
      obtain ⟨h1, h2, -⟩ := mem_parts.1 m
      exact ⟨_, List.getElem_mem h1, by rwa [getElem!_pos lots _ h1] at h2⟩
    · rintro ⟨y, m, h⟩ e
      obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem m
      have := k3 ((o.news lots[g]!.kind)[lots[g]!.first + 0]!, g, 0) (mem_parts.2 ⟨hg, by rwa [getElem!_pos lots _ hg], by rw [getElem!_pos lots _ hg]; exact (lotsIn_mem m).1, rfl⟩)
      simp [e] at this
  · obtain ⟨k, mk, rfl⟩ := List.mem_map.1 m
    obtain ⟨y, my, rfl⟩ := keysOf_mem mk
    obtain ⟨h1, h2, h3, h4⟩ := mem_parts.1 my
    have h5 := (hs _ (List.getElem_mem h1)).2.2.2
    rw [← getElem!_pos lots _ h1] at h5
    have h6 : y.1 ∈ o.kept ++ o.fresh := by
      rw [h4]
      generalize lots[y.2.1]! = z at *
      obtain ⟨kind, _⟩ := z
      cases kind <;> simp [side, Order.news] at h2 h3 h5 ⊢
      · left; rw [List.getElem?_eq_getElem (by omega)]; simp
      · right; rw [List.getElem?_eq_getElem (by omega)]; simp
    have h7 := hf.1 _ h6
    have := hp.sizes
    have := hp.slots
    have h8 := (placesOf_le fun z m => (parts y.1 z m).2.1).1
    have h9 : 0 < (((lots.zipIdx.flatMap (partsOf o)).filter (·.1 = y.1)).map (·.2)).length :=
      List.length_pos_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨my, by simp⟩))
    refine ⟨?_, by show y.1.slot < _; split at h7 <;> omega, fun t e => ?_⟩
    · simp only [longLines, upTo, Common.q]; omega
    · split at h7 <;> simp_all [lanes]; omega
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 m
    exact ⟨by rw [List.length_map]; exact (List.length_filter_le _ _).trans (hc.trans (by omega)), parts k⟩
theorem filter_sum {keys : List New} (h : keys.Nodup) (all : List (New × ℕ × ℕ)) :
    (keys.map fun k => (all.filter (·.1 = k)).length).sum ≤ all.length := by
  induction all with
  | nil => simp
  | cons x l ih =>
    have one : ∀ keys : List New, keys.Nodup → (keys.map fun k => ((x :: l).filter (·.1 = k)).length).sum ≤
        (keys.map fun k => (l.filter (·.1 = k)).length).sum + if x.1 ∈ keys then 1 else 0 := by
      intro keys h
      induction keys with
      | nil => simp
      | cons k ks ih =>
        have := ih (List.nodup_cons.1 h).2
        have hk := (List.nodup_cons.1 h).1
        by_cases e : x.1 = k
        · subst e; simp [hk, List.filter_cons] at this ⊢; omega
        · simp only [List.map_cons, List.sum_cons, List.filter_cons, e, decide_false, List.mem_cons, false_or] at this ⊢
          simp only [Bool.false_eq_true, if_false]; omega
    have := one keys h
    split at this <;> simp only [List.length_cons] <;> omega
/-- A bound on k times a sum, item by item. -/
theorem sum_le {α : Type} (l : List α) (f g : α → ℕ) (k c : ℕ) (h : ∀ x ∈ l, k * f x ≤ g x + c) :
    k * (l.map f).sum ≤ (l.map g).sum + c * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y m => h y (by simp [m])
    have := h x (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]; omega
/-- At most k pools with at most n lines in all. -/
def AtMost (pools : List Pool) (n k : ℕ) : Prop := (pools.map (·.lines)).sum ≤ n ∧ pools.length ≤ k
/-- The four sets of lines of a slot. round is the list of pools of the rounding, in either form, or none. -/
theorem slot_pools (hp : p.Valid) (ho : o.Formed) (turns : List ℕ) (round : List Pool) : let lots := (lotsIn p o s).1
    let count (r : ℕ) := (needs p o lots r).length
    (round = [] ∨ ∃ x ∈ lots, round = (stretches x turns).map (fun y => ⟨y.2 * 1536, 0, some turns[y.1]!⟩) ∨ round = [⟨x.count * 1536, s, none⟩]) →
    AtMost (noncePools p o lots).1 (1824 * perSlot p) (2 * perSlot p) ∧ AtMost round (1536 * perSlot p) (perSlot p + 1) ∧
      AtMost ((List.range p.slots).map fun r => ⟨shortLines (2 * count r), r, none⟩) (126 * perSlot p + 182) 9 ∧
      AtMost ((List.range p.slots).map fun r => ⟨count r, r, none⟩) (58 * perSlot p) 9 := by
  intro lots count hr
  obtain ⟨c1, c2, c3, -⟩ := lotsIn_counts (p := p) (s := s) ho
  obtain ⟨k1, k2, -⟩ := keysOf_facts (lots.zipIdx.flatMap (partsOf o))
  have n1 := needs_sum (o := o) (lots := lots) (show 0 < p.slots from hp.slots.1)
  have n2 : ((List.range p.slots).map count).sum ≤ 58 * perSlot p := n1 ▸ c2
  have n3 : (lots.zipIdx.flatMap (partsOf o)).length ≤ 2 * perSlot p := c1.trans (by omega)
  have := (perSlot_le hp).1
  refine ⟨⟨?_, by simpa [noncePools_eq] using k2.trans n3⟩, ?_, ⟨?_, by simpa⟩, by simpa [Function.comp_def] using n2, by simpa⟩
  · have f := filter_sum k1 (lots.zipIdx.flatMap (partsOf o))
    have := sum_le (keysOf (lots.zipIdx.flatMap (partsOf o)))
      (fun k => longLines (placesOf lots (((lots.zipIdx.flatMap (partsOf o)).filter (·.1 = k)).map (·.2))))
      (fun k => 399360 * ((lots.zipIdx.flatMap (partsOf o)).filter (·.1 = k)).length) 448 8640 fun k _ => by
      have := (placesOf_le (lots := lots) (parts := ((lots.zipIdx.flatMap (partsOf o)).filter (·.1 = k)).map (·.2)) fun z m => by
        obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
        exact (mem_parts.1 (List.mem_filter.1 m').1).2.1).2
      rw [List.length_map] at this
      exact (longLines_le _).trans (by omega)
    simp only [noncePools_eq, List.map_map, Function.comp_def, List.sum_map_mul_left] at this ⊢
    omega
  · rcases hr with rfl | ⟨x, m, rfl | rfl⟩
    · simp [AtMost]
    · have := c3 x m
      obtain ⟨s1, s2, -⟩ := stretches_cover (low := x) (turns := turns)
      simp only [AtMost, List.map_map, Function.comp_def, List.sum_map_mul_right, s1, List.length_map]; omega
    · have := c3 x m
      simp [AtMost]; omega
  · have c := sum_le (List.range p.slots) (fun r => shortLines (2 * count r)) (fun r => 132730 * count r) 61440 1237568 fun r _ =>
      (shortLines_le _).trans (by omega)
    simp only [List.length_range, List.sum_map_mul_left, List.map_map, Function.comp_def] at c ⊢
    omega
theorem lines_le {l : Lines} {pools : List Pool} {e : ℕ} (he : e ≤ 25) (h1 : l.each = e)
    (h2 : l.groups = (pools.map (upto ·.lines e)).sum) : l.count ≤ (pools.map (·.lines)).sum + 24 * pools.length := by
  have := sum_le pools (fun x => upto x.lines e * e) (·.lines) 1 24 fun x _ => by
    have := Nat.div_mul_le_self (x.lines + e - 1) e
    simp only [upto]; omega
  rw [Lines.count, h1, h2, ← List.sum_map_mul_right]; omega
/-- Lines whose pools follow each other. -/
theorem sized_of {l : Lines} {pools : List Pool} {e : ℕ} (he : 0 < e) (h1 : l.each = e) (hc : l.count < lanes)
    (h2 : l.groups = (pools.map (upto ·.lines e)).sum)
    (h3 : l.pools = (List.range pools.length).map fun k => (((pools.take k).map (upto ·.lines e)).sum, upto pools[k]!.lines e)) :
    l.Sized ∧ l.pools.length = pools.length ∧ (pools.map (·.lines)).sum ≤ l.count ∧ (e = 1 → l.count = (pools.map (·.lines)).sum) ∧
      (0 < l.groups ↔ ∃ P ∈ pools, 0 < P.lines) ∧ ∀ k < pools.length, pools[k]!.lines ≤ l.pools[k]!.2 * l.each := by
  have up (n : ℕ) : n ≤ upto n e * e ∧ (0 < upto n e ↔ 0 < n) := by
    have := Nat.div_add_mod (n + e - 1) e
    have := Nat.mod_lt (n + e - 1) he
    refine ⟨by rw [upto, Nat.mul_comm]; omega, ?_⟩
    rw [upto, Nat.div_pos_iff]; omega
  have hg : l.groups ≤ l.count := by rw [Lines.count, h1]; exact Nat.le_mul_of_pos_right _ he
  refine ⟨⟨hc, by omega, fun x m => ?_⟩, by simp [h3], ?_, fun z => ?_, ?_, fun k hk => ?_⟩
  · rw [h3] at m
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 m
    have hk := List.mem_range.1 hk
    have := congrArg (fun l => (l.map (upto ·.lines e)).sum) (List.take_append_drop k pools)
    rw [List.drop_eq_getElem_cons hk] at this
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at this
    rw [h2, getElem!_pos pools k hk]; simp only; omega
  · rw [Lines.count, h1, h2, ← List.sum_map_mul_right]
    exact List.sum_le_sum fun x _ => (up _).1
  · simp [Lines.count, h1, h2, z, upto]
  · rw [h2, List.sum_pos_iff_exists_pos_nat]
    simp [(up _).2]
  · simp only [h3, h1, map_range_at _ hk]
    exact (up _).1
theorem spans_of {l : Lines} {e : ℕ} (he : 0 < e) (h1 : l.each = e) :
    let pools : List Pool := (List.range p.slots).map fun r => ⟨(needs p o lots r).length, r, none⟩
    l.groups = (pools.map (upto ·.lines e)).sum →
    l.pools = ((List.range pools.length).map fun k => (((pools.take k).map (upto ·.lines e)).sum, upto pools[k]!.lines e)) → Spans p o lots l := by
  intro pools h2 h3
  subst h1
  refine ⟨he, by simpa [pools, Function.comp_def] using h2, ?_⟩
  rw [h3]
  simp only [pools, List.length_map, List.length_range]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  rw [map_range_at _ hk, ← List.map_take, List.take_range, Nat.min_eq_left hk.le, List.map_map]; rfl
/-- The lots of nonces come first. -/
theorem lots_split (h : lots.map Lot.bare = (lotsIn p o s).1) :
    lots = lots.filter (fun x => by classical exact decide (x.kind ≠ .Low)) ++ (lots.getLast?.filter fun x => by classical exact decide (x.kind = .Low)).toList := by
  obtain ⟨h1, h2⟩ := lotsIn_sorted (p := p) (o := o) (s := s)
  rw [← h] at h1 h2
  simp only [List.map_map, List.length_map, Function.comp_def, Lot.bare] at h1 h2
  have k (x : Lot) : side x.kind ≤ 2 ∧ (x.kind = .Low ↔ side x.kind = 2) := by cases x.kind <;> simp [side]
  rcases List.eq_nil_or_concat lots with rfl | ⟨l, x, rfl⟩
  · rfl
  · simp only [List.concat_eq_append, List.map_append, List.pairwise_append, List.mem_map, List.map_singleton, List.mem_singleton] at h1
    have hl : l.filter (fun x => decide (x.kind ≠ .Low)) = l := List.filter_eq_self.2 fun y m => by
      have a := h1.2.2 _ ⟨y, m, rfl⟩ _ rfl
      have b := (k x).1
      simp only [decide_eq_true_eq]; intro c
      have := (k y).2.1 c
      omega
    rw [List.concat_eq_append, List.filter_append, List.getLast?_concat, hl]
    by_cases c : x.kind = .Low <;> simp [c, Option.filter]
/-- The lot of low parts holds the share of the attempts. -/
theorem low_share {x : Lot} (h : lots.map Lot.bare = (lotsIn p o s).1) (hx : x ∈ lots) (hk : x.kind = .Low) :
    (x.first, x.count) = share p o.attempts.length s := by
  have := (lotsIn_mem (h ▸ List.mem_map_of_mem hx)).2.2.2.2
  simpa [Lot.bare, hk, side] using this
/-- An attempt that names a new part leaves a slot with nonces. -/
theorem namesNew_lot (hp : p.Valid) (ho : o.Formed) (h : NamesNew o) : ∃ s < p.slots, ∃ x ∈ (lotsIn p o s).1, x.kind ≠ .Low := by
  obtain ⟨x, m, i, e⟩ := h
  have hi := ho.range x m
  rw [e] at hi
  simp only at hi
  have hs := hp.slots.1
  have key (c : ℕ) (hc : 0 < c) : 0 < (share p c 0).2 := by
    have : 0 < upTo c p.slots := by rw [upTo, Nat.div_pos_iff]; omega
    simp [share]; omega
  refine ⟨0, hs, ?_⟩
  have h2 : 0 < (share p o.kept.length 0).2 ∨ 0 < (share p o.fresh.length 0).2 := by
    simp only [Order.news] at hi
    split at hi
    exacts [.inl (key _ (by omega)), .inr (key _ (by omega))]
  simp only [lotsIn, List.foldl]
  generalize share p o.kept.length 0 = x at *
  generalize share p o.fresh.length 0 = y at *
  generalize share p o.attempts.length 0 = z at *
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  by_cases hx : 0 < x2 <;> by_cases hy : 0 < y2 <;> by_cases hz : 0 < z2 <;> simp_all

end Refine.Yedoma
