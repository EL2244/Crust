import Refine.Yedoma.Statement.Laid
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Layout.FactsPlaces
/-! # Facts on the lanes of a layout -/
namespace Refine.Yedoma
set_option linter.unusedVariables false
open Deal (Pool Lines upto)
open yedoma.profile (Kind)
variable {p : Profile} {o : Order} {lots : List Lot} {s r g lane count : ℕ}

/-! ## Needs -/
/-- The lanes of a lot whose residues lie in slot r. -/
def Lot.needs (p : Profile) (o : Order) (r : ℕ) (x : Lot) : List ℕ :=
  ((List.range (x.count * (shape x.kind).slots)).map fun i => i % (shape x.kind).slots * x.count + i / (shape x.kind).slots).filter
    (x.shortSlot p o · = r)
theorem needs_eq : needs p o lots r = lots.zipIdx.flatMap fun y => (y.1.needs p o r).map (y.2, ·) := rfl
theorem Lot.needs_perm (x : Lot) : (x.needs p o r).Perm ((List.range x.lanes).filter (x.shortSlot p o · = r)) :=
  (turned_perm _ _).filter _
theorem needs_length : (needs p o lots r).length = (lots.map fun x => (x.needs p o r).length).sum := by
  rw [needs_eq, List.length_flatMap]
  conv => rhs; rw [← List.zipIdx_map_fst 0 lots, List.map_map]
  simp [Function.comp_def]
theorem mem_needs (hc : ∀ x ∈ lots, 0 < x.count) :
    (g, lane) ∈ needs p o lots r ↔ g < lots.length ∧ lane < lots[g]!.lanes ∧ lots[g]!.shortSlot p o lane = r := by
  simp only [needs_eq, List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
    (Lot.needs_perm _).mem_iff, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨x, i, h, a, ⟨h1, h2⟩, rfl, rfl⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨hi, by rwa [getElem!_pos lots i hi], by rwa [getElem!_pos lots i hi]⟩
  · rintro ⟨h, h1, h2⟩
    rw [getElem!_pos lots g h] at h1 h2
    exact ⟨lots[g], g, by simp [h], lane, ⟨h1, h2⟩, rfl, rfl⟩
theorem needs_nodup (hc : ∀ x ∈ lots, 0 < x.count) : (needs p o lots r).Nodup := by
  rw [needs_eq, List.nodup_flatMap]
  refine ⟨fun y _ => List.Nodup.map (fun a b e => (Prod.mk.inj e).2) ((Lot.needs_perm _).nodup_iff.2 (List.nodup_range.filter _)), ?_⟩
  refine (List.pairwise_map.1 (List.nodup_zipIdx_map_snd lots)).imp fun {a b} h x h1 h2 => h ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
  obtain ⟨_, _, e⟩ := List.mem_map.1 h2
  exact (Prod.mk.inj e).1.symm
theorem needs_length_le : (needs p o lots r).length ≤ (lots.map (·.lanes)).sum := by
  rw [needs_length]
  refine List.sum_le_sum fun x _ => ?_
  rw [x.needs_perm.length_eq]
  simpa using List.length_filter_le (fun i => decide (x.shortSlot p o i = r)) (List.range x.lanes)
theorem needs_sum (hp : 0 < p.slots) :
    ((List.range p.slots).map fun r => (needs p o lots r).length).sum = (lots.map (·.lanes)).sum := by
  simp only [needs_length]
  induction lots with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih, x.needs_perm.length_eq]
    rw [sum_filter_eq _ (x.shortSlot p o) fun i _ => Nat.mod_lt _ hp]; simp
theorem needs_bare {lots' : List Lot} (h : lots'.map Lot.bare = lots.map Lot.bare) : needs p o lots' r = needs p o lots r := by
  have e (l : List Lot) : needs p o l r = needs p o (l.map Lot.bare) r := by
    rw [needs_eq, needs_eq, List.zipIdx_map, List.flatMap_map]; rfl
  rw [e lots', h, ← e]

/-! ## Lots -/
theorem share_le : (share p count s).1 + (share p count s).2 ≤ count ∧ (share p count s).2 ≤ upTo count p.slots := by
  simp only [share]; omega
/-- The lot of n items of a kind in slot s, if it has any. -/
def lotOf (p : Profile) (s : ℕ) (k : Kind) (n start : ℕ) : List Lot :=
  if 0 < (share p n s).2 then [⟨k, (share p n s).1, (share p n s).2, none, [], start, none⟩] else []
theorem lotsIn_eq : let (a, b, c) := (17 * (share p o.kept.length s).2, 15 * (share p o.fresh.length s).2, 26 * (share p o.attempts.length s).2)
    lotsIn p o s = (lotOf p s .Kept o.kept.length 0 ++ lotOf p s .Fresh o.fresh.length a ++ lotOf p s .Low o.attempts.length (a + b), a + b + c) := by
  simp only [lotsIn, List.foldl, lotOf, shape]
  split_ifs <;> simp_all
theorem lotsIn_mem {x : Lot} (h : x ∈ (lotsIn p o s).1) : 0 < x.count ∧ x.places = none ∧ x.digits = [] ∧ x.lambda = none ∧
    (x.first, x.count) = share p [o.kept.length, o.fresh.length, o.attempts.length][side x.kind]! s := by
  rw [lotsIn_eq] at h
  simp only [lotOf, List.mem_append] at h
  rcases h with (h | h) | h <;> split_ifs at h <;> simp at h <;> subst h <;> simpa [side]
/-- The kinds rise, so a lot of low parts is the last one. -/
theorem lotsIn_sorted : ((lotsIn p o s).1.map (side ·.kind)).Pairwise (· < ·) ∧ (lotsIn p o s).1.length ≤ 3 := by
  rw [lotsIn_eq]
  simp only [lotOf]
  split_ifs <;> simp [side]
theorem lotsIn_start : (lotsIn p o s).2 = ((lotsIn p o s).1.map (·.lanes)).sum ∧
    ∀ g < (lotsIn p o s).1.length, (lotsIn p o s).1[g]!.start = (((lotsIn p o s).1.take g).map (·.lanes)).sum := by
  rw [lotsIn_eq]
  simp only [lotOf]
  split_ifs <;> simp_all [Lot.lanes, shape, Nat.add_assoc] <;> intro g hg <;> interval_cases g <;> simp
theorem lotsIn_small (h : o.Formed) : (lotsIn p o s).2 ≤ 58 * 64 ∧ ∀ x ∈ (lotsIn p o s).1, x.first + x.count ≤ 64 := by
  have h1 := share_le (p := p) (count := o.kept.length) (s := s)
  have h2 := share_le (p := p) (count := o.fresh.length) (s := s)
  have h3 := share_le (p := p) (count := o.attempts.length) (s := s)
  have := h.counts
  refine ⟨by rw [lotsIn_eq]; simp only; omega, fun x hx => ?_⟩
  have e := (lotsIn_mem hx).2.2.2.2
  cases hk : x.kind <;> simp [hk, side, Prod.ext_iff] at e <;> omega

/-! ## Masks -/
/-- The lines of masks have one pool for each slot, with room for its needs, and the pools follow each other. -/
def Spans (p : Profile) (o : Order) (lots : List Lot) (l : Lines) : Prop :=
  let c (r : ℕ) := upto (needs p o lots r).length l.each
  0 < l.each ∧ l.groups = ((List.range p.slots).map c).sum ∧ l.pools = (List.range p.slots).map fun r => (((List.range r).map c).sum, c r)
theorem lane_lt {l : Lines} {k i : ℕ} (hk : k < l.pools.length) (h : l.pools[k]!.1 + l.pools[k]!.2 ≤ l.groups)
    (hi : i < l.pools[k]!.2 * l.each) : l.lane k i < l.count := by
  have h0 : 0 < l.pools[k]!.2 := Nat.pos_of_mul_pos_right (show 0 < l.pools[k]!.2 * l.each by omega)
  have h1 : i / l.pools[k]!.2 + 1 ≤ l.each := Nat.div_lt_of_lt_mul hi
  have h2 := Nat.mod_lt i h0
  have h3 := Nat.mul_le_mul_right l.groups h1
  simp only [Lines.lane, Lines.count]
  rw [Nat.add_mul, Nat.mul_comm l.each] at h3; omega
/-- The writes that make maskOf. -/
def maskWrites (p : Profile) (o : Order) (lots : List Lot) (l : Lines) : List (ℕ × ℕ) :=
  (List.range p.slots).flatMap fun r => (needs p o lots r).zipIdx.map fun x => (lots[x.1.1]!.start + x.1.2, l.lane r x.2)
theorem maskOf_eq {size} {l : Lines} : maskOf p o lots size l = writes (maskWrites p o lots l) (.replicate size 0) := by
  simp only [maskOf, writes, maskWrites, List.foldl_flatMap, List.foldl_map]
theorem mem_maskWrites {l : Lines} {i v : ℕ} : (i, v) ∈ maskWrites p o lots l ↔
    ∃ r < p.slots, ∃ k x, (needs p o lots r)[k]? = some x ∧ i = lots[x.1]!.start + x.2 ∧ v = l.lane r k := by
  simp only [maskWrites, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨r, hr, x, h, rfl, rfl⟩; exact ⟨r, hr, x.2, x.1, h, rfl, rfl⟩
  · rintro ⟨r, hr, k, x, h, rfl, rfl⟩; exact ⟨r, hr, (x, k), h, rfl, rfl⟩
theorem maskOf_at {l : Lines} (hp : 0 < p.slots) {i : ℕ} (hi : i < (lotsIn p o s).2) :
    (i, (maskOf p o (lotsIn p o s).1 (lotsIn p o s).2 l)[i]!) ∈ maskWrites p o (lotsIn p o s).1 l := by
  obtain ⟨g, h1, h2, h3⟩ := prefix_split (lotsIn_start.1 ▸ hi)
  have h1 : g < (lotsIn p o s).1.length := by simpa using h1
  rw [← List.map_take, ← lotsIn_start.2 g h1] at h2 h3
  rw [getElem!_pos (List.map _ _) g (by simpa using h1), List.getElem_map, ← getElem!_pos _ g h1] at h3
  have m : (g, i - (lotsIn p o s).1[g]!.start) ∈ needs p o (lotsIn p o s).1 _ :=
    (mem_needs fun x hx => (lotsIn_mem hx).1).2 ⟨h1, by omega, rfl⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem m
  rw [maskOf_eq]
  exact writes_at (mem_maskWrites.2 ⟨_, Nat.mod_lt _ hp, k, _, hk, by simp only; omega, rfl⟩) (by simpa using hi)
theorem Spans.pool {l : Lines} (h : Spans p o lots l) (hr : r < p.slots) {k x} (hk : (needs p o lots r)[k]? = some x) :
    let c (r : ℕ) := upto (needs p o lots r).length l.each
    r < l.pools.length ∧ l.pools[r]! = (((List.range r).map c).sum, c r) ∧ ((List.range (r + 1)).map c).sum ≤ l.groups ∧ k < c r * l.each := by
  intro c
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by simpa [h2] using hr, by simp [h2, hr, c], h1 ▸ sum_range_mono c hr, ?_⟩
  have := (List.getElem?_eq_some_iff.1 hk).1
  have h3 := Nat.div_add_mod ((needs p o lots r).length + l.each - 1) l.each
  have h4 := Nat.mod_lt ((needs p o lots r).length + l.each - 1) h0
  simp only [c, upto]
  rw [Nat.mul_comm] at h3; omega
theorem Spans.inj {l : Lines} (h : Spans p o lots l) {r' k k' x x'} (hr : r < p.slots) (hr' : r' < p.slots)
    (hk : (needs p o lots r)[k]? = some x) (hk' : (needs p o lots r')[k']? = some x') (e : l.lane r k = l.lane r' k') : r = r' ∧ k = k' := by
  obtain ⟨-, a1, a2, a3⟩ := h.pool hr hk
  obtain ⟨-, b1, b2, b3⟩ := h.pool hr' hk'
  set c := fun r : ℕ => upto (needs p o lots r).length l.each with hc
  change k < c r * l.each at a3
  change k' < c r' * l.each at b3
  simp only [Lines.lane, a1, b1] at e
  change k / c r * _ + _ + k % c r = k' / c r' * _ + _ + k' % c r' at e
  have a4 := Nat.mod_lt k (Nat.pos_of_mul_pos_right (show 0 < c r * l.each by omega))
  have b4 := Nat.mod_lt k' (Nat.pos_of_mul_pos_right (show 0 < c r' * l.each by omega))
  have s1 (r : ℕ) : ((List.range (r + 1)).map c).sum = ((List.range r).map c).sum + c r := by simp [List.range_succ]
  rw [s1] at a2 b2
  have e1 : ((List.range r).map c).sum + k % c r = ((List.range r').map c).sum + k' % c r' := by
    have := congrArg (· % l.groups) e
    simp only [Nat.add_assoc, Nat.mul_add_mod_self_right] at this
    rwa [Nat.mod_eq_of_lt (b := l.groups) (by omega), Nat.mod_eq_of_lt (b := l.groups) (by omega)] at this
  have e2 : k / c r = k' / c r' := Nat.eq_of_mul_eq_mul_right (show 0 < l.groups by omega) (by omega)
  obtain rfl : r = r' := by
    rcases Nat.lt_trichotomy r r' with t | t | t
    · have := sum_range_mono c (show r + 1 ≤ r' from t); rw [s1] at this; omega
    · exact t
    · have := sum_range_mono c (show r' + 1 ≤ r from t); rw [s1] at this; omega
  exact ⟨rfl, by rw [← Nat.div_add_mod k (c r), ← Nat.div_add_mod k' (c r), e2]; omega⟩
theorem maskOf_length {size} {l : Lines} : (maskOf p o lots size l).length = size := by
  simp [maskOf_eq, writes_length]
theorem maskOf_lt {l : Lines} (hp : 0 < p.slots) (h : Spans p o (lotsIn p o s).1 l) :
    ∀ k ∈ maskOf p o (lotsIn p o s).1 (lotsIn p o s).2 l, k < l.count := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  obtain ⟨r, hr, j, x, hj, -, e⟩ := mem_maskWrites.1 (maskOf_at (l := l) hp (by simpa [maskOf_length] using hi))
  obtain ⟨a0, a1, a2, a3⟩ := h.pool hr hj
  rw [← getElem!_pos _ i hi, e]
  exact lane_lt a0 (by rw [a1]; simpa [List.range_succ] using a2) (by rwa [a1])
theorem maskOf_nodup {l : Lines} (hp : 0 < p.slots) (h : Spans p o (lotsIn p o s).1 l) :
    (maskOf p o (lotsIn p o s).1 (lotsIn p o s).2 l).Nodup := by
  refine List.nodup_iff_injective_getElem.2 fun ⟨i, hi⟩ ⟨i', hi'⟩ e => Fin.ext ?_
  obtain ⟨r, hr, j, x, hj, e1, e2⟩ := mem_maskWrites.1 (maskOf_at (l := l) hp (by simpa [maskOf_length] using hi))
  obtain ⟨r', hr', j', x', hj', e1', e2'⟩ := mem_maskWrites.1 (maskOf_at (l := l) hp (by simpa [maskOf_length] using hi'))
  rw [getElem!_pos _ i hi] at e2
  rw [getElem!_pos _ i' hi'] at e2'
  obtain ⟨rfl, rfl⟩ := h.inj hr hr' hj hj' (by rw [← e2, ← e2']; exact e)
  obtain rfl : x = x' := Option.some.inj (hj.symm.trans hj')
  exact e1.trans e1'.symm
theorem served_length {m : List ℕ} {n : ℕ} : (served m n).length = n := by
  exact (writes_length _ _).trans (by simp)
theorem served_at {m : List ℕ} {n i : ℕ} (hm : m.Nodup) (hn : ∀ k ∈ m, k < n) (hi : i < m.length) : (served m n)[m[i]!]! = i := by
  rw [getElem!_pos m i hi]
  have h := writes_at (w := m.zipIdx) (l := .replicate n noLane) (i := m[i]) (v := i) (by simp [List.mem_zipIdx_iff_getElem?, hi])
    (by simpa using hn _ (List.getElem_mem hi))
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)
  exact (List.Nodup.getElem_inj_iff hm).1 h2
theorem served_lt {m : List ℕ} {n : ℕ} (hm : m.length < 2 ^ 32) : ∀ k ∈ served m n, k < 2 ^ 32 := by
  intro k hk
  rcases mem_writes (w := m.zipIdx) hk with h | ⟨i, h⟩
  · rw [List.eq_of_mem_replicate h]; simp [noLane]
  · exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h)).1.trans hm

/-! ## The rounding -/
theorem top_sum (hp : p.Valid) : (∀ s < p.slots, (p.top s).1 = ((List.range s).map fun i => (p.top i).2).sum) ∧
    ((List.range p.slots).map fun i => (p.top i).2).sum = 1536 := by
  obtain ⟨h1, -, h2⟩ := hp.slots
  simp only [Profile.top]
  generalize p.slots = S at *
  interval_cases S <;> decide
theorem top_le (hp : p.Valid) (hs : s < p.slots) : (p.top s).1 + (p.top s).2 ≤ 1536 := by
  have := sum_range_mono (fun i => (p.top i).2) (show s + 1 ≤ p.slots from hs)
  rw [(top_sum hp).2, List.range_succ] at this
  rw [(top_sum hp).1 s hs]; simpa using this
theorem top_of (hp : p.Valid) {i : ℕ} (hi : i < 1536) : let s := i / upTo 1536 p.slots
    s < p.slots ∧ (p.top s).1 ≤ i ∧ i < (p.top s).1 + (p.top s).2 := by
  obtain ⟨h1, -, h2⟩ := hp.slots
  simp only [Profile.top, upTo]
  generalize p.slots = S at *
  interval_cases S <;> norm_num <;> split_ifs <;> omega
theorem rounded_lt (hp : p.Valid) {a i : ℕ} (ha : a < count) (hi : i < 1536) : rounded p count a i < count * 1536 := by
  obtain ⟨h1, h2, h3⟩ := top_of hp hi
  have h4 := Nat.mul_le_mul_left count (top_le hp h1)
  have h5 := Nat.mul_le_mul_right (p.top (i / upTo 1536 p.slots)).2 (show a + 1 ≤ count from ha)
  simp only [rounded]
  rw [Nat.mul_add] at h4; rw [Nat.add_mul] at h5; omega
theorem sortedLanes_eq : sortedLanes p count = writes ((List.range (count * 1536)).map fun i =>
    ((shape .Low).lane count (i % 1536) (i / 1536), rounded p count (i / 1536) (i % 1536))) (.replicate (count * 1536) 0) := by
  simp only [sortedLanes, writes, List.foldl_map]
theorem place_lt (k : Kind) : ∀ b < (shape k).blocks, (shape k).position b < (shape k).blocks := by cases k <;> decide +kernel
theorem lane_lt_places (k : Kind) {a i : ℕ} (ha : a < count) (hi : i < (shape k).places) :
    (shape k).lane count i a < (shape k).places * count := by
  have e : (shape k).places = 8 * (shape k).blocks := by cases k <;> rfl
  have h1 := place_lt k (i / 8) (by omega)
  have h2 := Nat.mul_le_mul_right (shape k).blocks (show i % 8 ≤ 7 by omega)
  have h3 := Nat.mul_le_mul_right count (show i % 8 * (shape k).blocks + (shape k).position (i / 8) + 1 ≤ (shape k).places by omega)
  simp only [Shape.lane]
  rw [Nat.add_mul] at h3; omega
theorem position_nodup : ((List.range 192).map (shape .Low).position).Nodup := by decide +kernel
theorem lane_inj {a i a' i' : ℕ} (ha : a < count) (hi : i < 1536) (ha' : a' < count) (hi' : i' < 1536)
    (e : (shape .Low).lane count i a = (shape .Low).lane count i' a') : i = i' ∧ a = a' := by
  have e1 : a = a' := by
    have := congrArg (· % count) e
    simpa [Shape.lane, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  subst e1
  have e2 := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ha) (Nat.add_right_cancel e)
  have b : (shape .Low).blocks = 192 := rfl
  have h1 := place_lt .Low (i / 8) (by omega)
  have h2 := place_lt .Low (i' / 8) (by omega)
  rw [b] at e2 h1 h2
  have e3 := List.inj_on_of_nodup_map position_nodup (x := i / 8) (by simp; omega) (y := i' / 8) (by simp; omega) (by omega)
  exact ⟨by omega, rfl⟩
theorem sortedLanes_length : (sortedLanes p count).length = count * 1536 := by
  simp [sortedLanes_eq, writes_length]
theorem sortedLanes_at {a i : ℕ} (ha : a < count) (hi : i < 1536) :
    (sortedLanes p count)[(shape .Low).lane count i a]! = rounded p count a i := by
  have hl := lane_lt_places .Low ha (show i < (shape .Low).places from hi)
  have hm : a * 1536 + i < count * 1536 := by omega
  rw [sortedLanes_eq]
  have m := List.mem_map_of_mem (f := fun i => ((shape .Low).lane count (i % 1536) (i / 1536), rounded p count (i / 1536) (i % 1536)))
    (List.mem_range.2 hm)
  simp only [show (a * 1536 + i) % 1536 = i by omega, show (a * 1536 + i) / 1536 = a by omega] at m
  obtain ⟨k, hk, e⟩ := List.mem_map.1 (writes_at (l := .replicate (count * 1536) 0) m (by rw [List.length_replicate, Nat.mul_comm]; exact hl))
  have hk := List.mem_range.1 hk
  obtain ⟨e1, e2⟩ := lane_inj (by omega) (by omega) ha hi (Prod.mk.inj e).1
  rw [← (Prod.mk.inj e).2, e1, e2]
theorem sortedLanes_lt (hp : p.Valid) : ∀ k ∈ sortedLanes p count, k < count * 1536 := by
  intro k hk
  have hl : 0 < count * 1536 := sortedLanes_length (p := p) ▸ List.length_pos_of_mem hk
  rw [sortedLanes_eq] at hk
  rcases mem_writes hk with h | ⟨i, h⟩
  · rwa [List.eq_of_mem_replicate h]
  · obtain ⟨j, hj, e⟩ := List.mem_map.1 h
    have hj := List.mem_range.1 hj
    exact (Prod.mk.inj e).2 ▸ rounded_lt hp (by omega) (by omega)
theorem topRuns_tile (hp : p.Valid) {n : ℕ} (h : count * 1536 ≤ n) : Tile (topRuns p count n) 0 n ∧ (topRuns p count n).length ≤ 14 := by
  have h1 := tile_range (fun s => (count * (p.top s).1, count * (p.top s).2)) p.slots fun s hs => by
    simp only [(top_sum hp).1 s hs, List.sum_map_mul_left]
  simp only [List.sum_map_mul_left, (top_sum hp).2] at h1
  have := hp.slots
  unfold topRuns
  refine ⟨tile_append h1 ?_, ?_⟩ <;> split_ifs <;> simp [Tile] <;> omega
theorem byTop_covers (hp : p.Valid) : (byTop p count).length = p.slots * count ∧ (∀ x ∈ byTop p count, x.1 + x.2 ≤ count * 1536) ∧
    ((byTop p count).map (·.2)).sum = count * 1536 := by
  refine ⟨by simp [byTop], fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    have h1 := top_le hp (Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hi))
    have h2 := Nat.mod_lt i (Nat.pos_of_mul_pos_left (show 0 < p.slots * count by omega))
    simp only; omega
  · simp only [byTop, List.map_map, Function.comp_def]
    rw [sum_range_div fun s => (p.top s).2, (top_sum hp).2]
theorem stretches_keep {low : Lot} {turns : List ℕ} : Tile (stretches low turns) low.first (low.first + low.count) ∧
    (stretches low turns).length ≤ low.count ∧ ∀ x ∈ stretches low turns, 0 < x.2 ∧ ∀ a, x.1 ≤ a → a < x.1 + x.2 → turns[a]! = turns[x.1]! := by
  simp only [stretches]
  induction low.count with
  | zero => simp [Tile]
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_concat]
    generalize List.foldl _ [] (List.range' low.first n) = out at ih ⊢
    obtain ⟨h1, h2, h3⟩ := ih
    split_ifs with c
    · refine ⟨tile_append h1 ⟨rfl, by simp [Tile]; omega⟩, by simpa using h2, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x hx
      · obtain rfl := List.mem_singleton.1 hx
        exact ⟨by simp, fun a _ _ => by rw [show a = low.first + n by simp at *; omega]⟩
    · rcases out.eq_nil_or_concat with rfl | ⟨l, y, rfl⟩
      · exact absurd (.inl (Eq.symm h1)) c
      · rw [List.concat_eq_append] at *
        have e : (l ++ [y]).modify ((l ++ [y]).length - 1) (fun x => (x.1, x.2 + 1)) = l ++ [(y.1, y.2 + 1)] := by
          simpa using modify_last l y _
        obtain ⟨b, t1, t2, t3⟩ := tile_split h1
        have t3 : b + y.2 = low.first + n := t3
        have hy := h3 y (by simp)
        rw [e]
        refine ⟨tile_append t1 ⟨t2, by simp [Tile]; omega⟩, by simp at h2 ⊢; omega, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact h3 x (List.mem_append_left _ hx)
        · obtain rfl := List.mem_singleton.1 hx
          refine ⟨by simp, fun a h4 h5 => ?_⟩
          by_cases d : a < y.1 + y.2
          · exact hy.2 a h4 d
          · have c2 : turns[low.first + n]! = turns[low.first + n - 1]! := by by_contra h; exact c (.inr h)
            rw [show a = low.first + n by simp at h5; omega, c2]
            exact hy.2 _ (by omega) (by omega)
theorem stretches_cover {low : Lot} {turns : List ℕ} : ((stretches low turns).map (·.2)).sum = low.count ∧
    (stretches low turns).length ≤ low.count ∧
    ∀ x ∈ stretches low turns, 0 < x.2 ∧ low.first ≤ x.1 ∧ x.1 + x.2 ≤ low.first + low.count ∧ ∀ a, x.1 ≤ a → a < x.1 + x.2 → turns[a]! = turns[x.1]! := by
  obtain ⟨h1, h2, h3⟩ := stretches_keep (low := low) (turns := turns)
  exact ⟨by have := h1.sum; omega, h2, fun x hx => ⟨(h3 x hx).1, (h1.mem hx).1, (h1.mem hx).2, (h3 x hx).2⟩⟩
/-- The stretches follow each other. -/
theorem stretches_tile {low : Lot} {turns : List ℕ} : Tile (stretches low turns) low.first (low.first + low.count) := stretches_keep.1

end Refine.Yedoma
