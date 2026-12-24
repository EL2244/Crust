import Refine.Yedoma.Proof.Layout.PureTurns
/-! # The calls of the layout on lots and pools -/
namespace Refine.Yedoma.Pure
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open Refine.SeedEngine (Words64)
open Deal (Pool Lines pairs)
open profile (Kind)
variable {p : profile.Profile} {o : items.Order}

/-- The lots of a slot are small, lie within the order, and their lanes within the tables. -/
theorem lotsIn_small {P : Profile} {O : Order} (ho : O.Formed) (s : ℕ) : SmallLots (lotsIn P O s).1 ∧ (lotsIn P O s).2 ≤ 64 * 58 ∧
    ∀ x ∈ (lotsIn P O s).1, x.start + x.lanes ≤ (lotsIn P O s).2 ∧ x.places = none ∧ x.digits = [] ∧
      x.first + x.count ≤ [O.kept.length, O.fresh.length, O.attempts.length][side x.kind]! := by
  obtain ⟨h1, h2, h3, -⟩ := ho.counts
  have key (c : ℕ) (hc : c ≤ 64) : (share P c s).1 + (share P c s).2 ≤ c ∧ (share P c s).2 ≤ 64 := by simp only [share]; omega
  have a := key _ h1
  have b := key _ h2
  have c := key _ h3
  simp only [lotsIn, List.foldl, SmallLots]
  generalize share P O.kept.length s = x at *
  generalize share P O.fresh.length s = y at *
  generalize share P O.attempts.length s = z at *
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  simp only at a b c
  by_cases hx : 0 < x2 <;> by_cases hy : 0 < y2 <;> by_cases hz : 0 < z2 <;> simp [hx, hy, hz, Lot.lanes, shape, side] <;> omega
/-- Each need names a lane of a lot. -/
theorem needs_mem {P : Profile} {O : Order} {lots : List Lot} {r : ℕ} {x} (h : x ∈ needs P O lots r) :
    x.1 < lots.length ∧ x.2 < lots[x.1]!.lanes := by
  simp only [needs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨⟨y, g⟩, hy, lane, ⟨⟨i, hi, rfl⟩, -⟩, rfl⟩ := h
  obtain ⟨hg, e⟩ := List.mem_zipIdx' hy
  have hj := (shape_le y.kind).1
  refine ⟨hg, ?_⟩
  simp only [getElem!_pos lots g hg, ← e, Lot.lanes]
  have h1 := Nat.mod_lt i hj
  have h2 : i / (shape y.kind).slots < y.count := by rw [Nat.div_lt_iff_lt_mul hj]; exact hi
  nlinarith
theorem needs_length {P : Profile} {O : Order} {lots : List Lot} (h : SmallLots lots) (r : ℕ) : (needs P O lots r).length ≤ 3 * (64 * 26) := by
  have : ∀ (l : List Lot) (k : ℕ), (∀ x ∈ l, x.count ≤ 64) → ((l.zipIdx k).flatMap fun (x, g) =>
      (((List.range (x.count * (shape x.kind).slots)).map fun i => i % (shape x.kind).slots * x.count + i / (shape x.kind).slots).filter
        (x.shortSlot P O · = r)).map (g, ·)).length ≤ l.length * (64 * 26) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro k hl
      have h1 := ih (k + 1) fun y m => hl y (by simp [m])
      have h2 := Nat.mul_le_mul (hl x (by simp)) (shape_le x.kind).2.1
      have h3 := List.length_filter_le (fun i => decide (x.shortSlot P O i = r))
        ((List.range (x.count * (shape x.kind).slots)).map fun i => i % (shape x.kind).slots * x.count + i / (shape x.kind).slots)
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons] at *
      omega
  have h1 := this lots 0 fun x m => by have := h.2 x m; omega
  have := h.1
  exact h1.trans (by omega)
@[step] theorem sorts_in_spec (hp : (Profile.of p).Valid) (ho : (Order.of o).Formed) (s : Usize) (hs : s.val ≤ 32) :
    layout.sorts_in p o s ⦃ l n => (l.val.map Lot.of, n.val) = lotsIn (.of p) (.of o) s.val ⦄ := by
  have := usize_big
  obtain ⟨h1, h2, h3, -⟩ := ho.counts
  simp only [Order.of, List.length_map] at h1 h2 h3
  let L : List (Kind × ℕ) := [(.Kept, o.kept.val.length), (.Fresh, o.fresh.val.length), (.Low, o.attempts.val.length)]
  let f (x : List Lot × ℕ) (k : Kind × ℕ) : List Lot × ℕ :=
    let (first, count) := share (.of p) k.2 s.val
    if 0 < count then (x.1 ++ [⟨k.1, first, count, none, [], x.2, none⟩], x.2 + (shape k.1).slots * count) else x
  unfold layout.sorts_in layout.sorts_in_loop
  refine index_loop (fun x => layout.sorts_in_loop.body p s _ x.1 x.2.1 x.2.2) (fun k x => x.1.val.length ≤ k ∧ x.2.val ≤ k * (26 * 64) ∧
    (x.1.val.map Lot.of, x.2.val) = (L.take k).foldl f ([], 0)) _ 0#usize 3#usize _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨l, n⟩ hi e ⟨a1, a2, a3⟩
    have hi' : i.val < 3 := by simpa using hi
    simp only [layout.sorts_in_loop.body, e, bind_tc_ok] at a1 a2 a3 ⊢
    step as ⟨c, ec⟩
    have hc : c.val = L[i.val].2 ∧ c.val ≤ 64 := by
      rw [ec]; rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h <;> simp [L, h] <;> omega
    step as ⟨a, b, eab⟩
    rw [List.take_add_one, List.foldl_append, ← a3, List.getElem?_eq_getElem (by simpa [L] using hi')]
    simp only [Option.toList_some, List.foldl, f, ← hc.1, ← eab]
    have hb : b.val ≤ 64 := by have := congrArg Prod.snd eab; simp only [share] at this; omega
    split
    · step as ⟨k, ek⟩
      have hk : k = L[i.val].1 := by
        rw [ek]; rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h <;> simp [L, h, layout.IN_BATCH]
      step as ⟨l', el⟩
      step with shape_words as ⟨z, ez, _⟩
      have := Nat.mul_le_mul (shape_le k).2.1 hb
      step as ⟨m, em⟩
      rw [ez] at em
      step as ⟨n', en⟩
      have : 0 < b.val := by scalar_tac
      exact ⟨_, rfl, by simp [el]; omega, by simp; omega, by simp [this, el, Lot.of, en, em, hk]⟩
    · have : ¬ 0 < b.val := by scalar_tac
      simp only [spec_ok]
      exact ⟨_, rfl, by simp; omega, a2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by simp only [this, if_false]⟩
  · rintro it it' ⟨l, n⟩ e ⟨-, -, a3⟩
    simp only [layout.sorts_in_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simpa [lotsIn, Order.of, L, f] using a3
/-- The needs of one lot. -/
def needsOf (P : Profile) (O : Order) (r : ℕ) (x : Lot × ℕ) : List (ℕ × ℕ) :=
  (((List.range (x.1.count * (shape x.1.kind).slots)).map fun i => i % (shape x.1.kind).slots * x.1.count + i / (shape x.1.kind).slots).filter
    (x.1.shortSlot P O · = r)).map (x.2, ·)
theorem needs_of_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (x : layout.Sort) (g r : Usize)
    (out : alloc.vec.Vec (Usize × Usize)) (hc : 0 < x.count.val) (hf : x.first.val + x.count.val ≤ 64) (hl : out.val.length ≤ 2 ^ 20) :
    layout.needs_of p o x g r out ⦃ y => pairs y.val = pairs out.val ++ needsOf (.of p) (.of o) r.val (.of x, g.val) ∧
      y.val.length ≤ out.val.length + 64 * 26 ⦄ := by
  have := usize_big
  have hk := shape_le x.kind
  unfold layout.needs_of layout.needs_of_loop
  step with shape_words as ⟨z, ez, _⟩
  have hn := Nat.mul_le_mul (show x.count.val ≤ 64 by omega) hk.2.1
  step as ⟨n, en⟩
  rw [ez] at en
  refine index_loop (fun y => layout.needs_of_loop.body p o _ _ _ _ _ _ _ g r z.slots y.1 y.2) (fun k y => y.val.length ≤ out.val.length + k ∧
    pairs y.val = pairs out.val ++ (((List.range k).map fun i => i % (shape x.kind).slots * x.count.val + i / (shape x.kind).slots).filter
      ((Lot.of x).shortSlot (.of p) (.of o) · = r.val)).map (g.val, ·)) _ 0#usize n _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    simp only [layout.needs_of_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have := Nat.mul_le_mul (show a.val ≤ 26 by have := Nat.mod_lt i.val hk.1; rw [ea, ez]; omega) (show x.count.val ≤ 64 by omega)
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    have : c.val ≤ i.val := ec ▸ Nat.div_le_self _ _
    step as ⟨d, ed⟩
    step with lot_slot_spec h64 hp ho x d hc (by omega) (by simp only [lanes]; omega) as ⟨t, et, _⟩
    have hd : i.val % (shape x.kind).slots * x.count.val + i.val / (shape x.kind).slots = d.val := by rw [ed, eb, ea, ec, ez]
    rw [List.range_succ, List.map_append, List.filter_append, List.map_append, ← List.append_assoc, ← h2]
    split
    · step as ⟨y', ey⟩
      have : (Lot.of x).shortSlot (.of p) (.of o) d.val = r.val := by rw [← et]; scalar_tac
      exact ⟨_, rfl, by simp [ey]; omega, by simp [ey, pairs, hd, this]⟩
    · have : (Lot.of x).shortSlot (.of p) (.of o) d.val ≠ r.val := by rw [← et]; scalar_tac
      simp only [spec_ok]
      exact ⟨_, rfl, by omega, by simp [hd, this]⟩
  · rintro it it' y e ⟨h1, h2⟩
    simp only [layout.needs_of_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, by rw [h2, en]; rfl, by omega⟩
@[step] theorem needs_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (sorts : Slice layout.Sort) (r : Usize)
    (hs : SmallLots (sorts.val.map .of)) :
    layout.needs p o sorts r ⦃ out => pairs out.val = needs (.of p) (.of o) (sorts.val.map .of) r.val ⦄ := by
  have h3 : sorts.val.length ≤ 3 := by simpa using hs.1
  unfold layout.needs layout.needs_loop
  refine index_loop (fun y => layout.needs_loop.body p o sorts r y.1 y.2) (fun k y => y.val.length ≤ k * (64 * 26) ∧
    pairs y.val = ((sorts.val.map Lot.of).zipIdx.take k).flatMap (needsOf (.of p) (.of o) r.val)) _ 0#usize _ _ (by simp)
    (by simp [pairs]) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi' : i.val < sorts.val.length := by simpa using hi
    simp only [layout.needs_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have hx := hs.2 (.of x) (List.mem_map_of_mem (ex ▸ List.getElem_mem hi'))
    step with needs_of_spec h64 hp ho x i r y hx.1 hx.2 (by omega) as ⟨z, ez, hz⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [List.take_add_one, List.flatMap_append, ← h2, ez]
    simp [hi', ex]
  · rintro it it' y e ⟨h1, h2⟩
    simp only [layout.needs_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, by rw [h2, List.take_of_length_le (by simp)]; rfl⟩
@[step] theorem short_pools_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (sorts : Slice layout.Sort)
    (hs : SmallLots (sorts.val.map .of)) : layout.short_pools p o sorts false ⦃ a b =>
      a.val.map Pool.of = (List.range p.slots.val).map
        (fun r => ⟨shortLines (2 * (needs (.of p) (.of o) (sorts.val.map .of) r).length), r, none⟩) ∧
      b.val.map Pool.of = (List.range p.slots.val).map fun r => ⟨(needs (.of p) (.of o) (sorts.val.map .of) r).length, r, none⟩ ⦄ := by
  have := usize_big
  have hS := slots_le hp
  unfold layout.short_pools layout.short_pools_loop
  refine index_loop (fun y => layout.short_pools_loop.body _ _ _ _ _ _ _ _ _ _ o sorts false y.1 y.2.1 y.2.2) (fun k y =>
    y.1.val.map Pool.of = (List.range k).map (fun r => ⟨shortLines (2 * (needs (.of p) (.of o) (sorts.val.map .of) r).length), r, none⟩) ∧
    y.2.val.map Pool.of = (List.range k).map fun r => ⟨(needs (.of p) (.of o) (sorts.val.map .of) r).length, r, none⟩) _ 0#usize _ _
    (by simp) (by simp) ?_ ?_
  · rintro r it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    have la : a.val.length = r.val := by simpa using congrArg List.length h1
    have lb : b.val.length = r.val := by simpa using congrArg List.length h2
    simp only [layout.short_pools_loop.body, e, bind_tc_ok]
    step with needs_spec h64 hp ho sorts r hs as ⟨v, ev⟩
    have lv : v.val.length = (needs (.of p) (.of o) (sorts.val.map .of) r.val).length := by rw [← ev]; simp [pairs]
    have := needs_length (P := .of p) (O := .of o) hs r.val
    step as ⟨c, ec⟩
    step with short_lines_spec h64 c (by simp only [lanes]; scalar_tac) as ⟨d, ed⟩
    have z : (UScalar.cast_fromBool .Usize false).val = 0 := by simp
    simp only [lift, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨g, eg⟩
    step as ⟨h, eh⟩
    rw [z, Nat.zero_mul] at eh
    step as ⟨k, ek⟩
    step as ⟨a', ea⟩
    step as ⟨b', eb⟩
    simp only at h1 h2
    exact ⟨_, rfl, by simp [ea, h1, List.range_succ, Pool.of, ek, eh, ed, ec, lv], by simp [eb, h2, List.range_succ, Pool.of, lv]⟩
  · rintro it it' ⟨a, b⟩ e h
    simp only [layout.short_pools_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem serve_spec (sorts : Slice layout.Sort) (list : Slice (Usize × Usize)) (masks : deal.Lines) (r : Usize) (m : Slice U32)
    (hl : ∀ x ∈ pairs list.val, x.1 < sorts.val.length ∧ (sorts.val.map Lot.of)[x.1]!.start + x.2 < m.val.length)
    (hm : (Lines.of masks).Sized) (hr : r.val < (Lines.of masks).pools.length)
    (hc : list.val.length ≤ (Lines.of masks).pools[r.val]!.2 * (Lines.of masks).each) :
    layout.serve sorts list masks r m ⦃ y => y.val.length = m.val.length ∧ nats y.val = (pairs list.val).zipIdx.foldl (init := nats m.val)
      fun out x => out.set ((sorts.val.map Lot.of)[x.1.1]!.start + x.1.2) ((Lines.of masks).lane r.val x.2) ⦄ := by
  have := usize_big
  have hr' : r.val < masks.pools.val.length := by simpa [Lines.of, pairs] using hr
  have hP : (Lines.of masks).pools[r.val]! = (masks.pools.val[r.val].1.val, masks.pools.val[r.val].2.val) := by simp [Lines.of, pairs, hr']
  obtain ⟨s1, s2, s3⟩ := hm
  have s3 := s3 _ (List.getElem_mem hr)
  rw [← getElem!_pos (Lines.of masks).pools _ hr, hP] at s3
  rw [hP] at hc
  simp only [Lines.count, Lines.of, lanes] at s1 s2 s3 hc
  unfold layout.serve layout.serve_loop
  refine index_loop (fun y => layout.serve_loop.body sorts list masks r y.1 y.2) (fun k y => y.val.length = m.val.length ∧
    nats y.val = ((pairs list.val).zipIdx.take k).foldl (init := nats m.val)
      fun out x => out.set ((sorts.val.map Lot.of)[x.1.1]!.start + x.1.2) ((Lines.of masks).lane r.val x.2)) _ 0#usize _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi' : i.val < list.val.length := by simpa using hi
    have hlane : deal.Lines.lane masks r i ⦃ z => z.val = (Lines.of masks).lane r.val i.val ∧ z.val < 2 ^ 32 ⦄ := by
      unfold deal.Lines.lane
      step as ⟨f, g, efg⟩
      rw [← efg] at s3 hc hP
      have hg : 0 < g.val := Nat.pos_of_ne_zero fun z => by simp [z] at hc; simp [hc] at hi'
      step as ⟨a, ea⟩
      have ha : a.val < masks.each.val := by rw [ea, Nat.div_lt_iff_lt_mul hg, Nat.mul_comm]; exact hi'.trans_le hc
      have : a.val * masks.groups.val ≤ masks.groups.val * masks.each.val := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ha.le
      have := Nat.mod_lt i.val hg
      simp only at s3
      step as ⟨b, eb⟩
      step as ⟨c, ec⟩
      step as ⟨d, ed⟩
      step as ⟨z, ez⟩
      exact ⟨by rw [Lines.lane, hP, ez, ec, eb, ea, ed]; rfl, by omega⟩
    simp only [layout.serve_loop.body, e, bind_tc_ok]
    step with hlane as ⟨z, ez, hz⟩
    step as ⟨g, l, egl⟩
    obtain ⟨h3, h4⟩ := hl (g.val, l.val) (by rw [pairs]; exact List.mem_map.2 ⟨_, List.getElem_mem hi', by rw [← egl]⟩)
    simp only at h3 h4
    step as ⟨s, es⟩
    have h5 : (sorts.val.map Lot.of)[g.val]!.start = s.from.val := by simp [h3, es, Lot.of]
    step as ⟨g', l', egl'⟩
    obtain ⟨rfl, rfl⟩ : g' = g ∧ l' = l := Prod.mk.inj (egl'.trans egl.symm)
    have := m.property
    step as ⟨a, ea⟩
    have hc : (UScalar.cast .U32 z).val = z.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using hz)
    simp only [lift, bind_tc_ok]
    step as ⟨y', ey⟩
    refine ⟨_, rfl, by simp [ey, h1], ?_⟩
    rw [List.take_add_one, List.foldl_append, ← h2]
    have : (pairs list.val).zipIdx[i.val]? = some ((g'.val, l'.val), i.val) := by simp [pairs, hi', ← egl]
    simp only [this, Option.toList_some, List.foldl, h5, ← ea, ← ez]
    simp [ey, nats, List.map_set, hc]
  · rintro it it' y e ⟨h1, h2⟩
    simp only [layout.serve_loop.body, e, bind_tc_ok]
    exact ⟨y, rfl, h1, by rw [h2, List.take_of_length_le (by simp [pairs])]⟩
/-- The loop of sources that fills the lines of masks, from zeros on size lanes. -/
theorem mask_of_spec (h64 : Words64) (hp : (Profile.of p).Valid) (ho : (Order.of o).Small) (sorts : alloc.vec.Vec layout.Sort)
    (masks : deal.Lines) (zeros : alloc.vec.Vec U32) (size : ℕ) (hz : nats zeros.val = .replicate size 0)
    (hs : SmallLots (sorts.val.map .of)) (hl : ∀ x ∈ sorts.val.map Lot.of, x.start + x.lanes ≤ size) (hm : (Lines.of masks).Sized)
    (hn : (Lines.of masks).pools.length = p.slots.val) (hc : ∀ r < p.slots.val,
      (needs (.of p) (.of o) (sorts.val.map .of) r).length ≤ (Lines.of masks).pools[r]!.2 * (Lines.of masks).each) :
    layout.sources_loop ⟨0#usize, p.slots⟩ p.n p.f p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals o sorts masks zeros
      ⦃ r => nats r.val = maskOf (.of p) (.of o) (sorts.val.map .of) size (.of masks) ⦄ := by
  unfold layout.sources_loop
  refine spec_mono (fold_loop (fun x => layout.sources_loop.body _ _ _ _ _ _ _ _ _ _ o sorts masks x.1 x.2) (fun r => nats r.val)
    (fun out r => (needs (.of p) (.of o) (sorts.val.map .of) r).zipIdx.foldl (init := out) fun out x =>
      out.set ((sorts.val.map Lot.of)[x.1.1]!.start + x.1.2) ((Lines.of masks).lane r x.2))
    (fun _ r => r.val.length = size) 0#usize p.slots zeros (by simp) (by simpa using congrArg List.length hz) ?_ ?_) fun r e => ?_
  · intro r it it' x _ hr e hx
    simp only [layout.sources_loop.body, e, bind_tc_ok]
    have d {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp
    step with needs_spec h64 hp ho (alloc.vec.Vec.deref sorts) r (by rwa [d]) as ⟨v, ev⟩
    rw [d] at ev
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    have key := serve_spec (alloc.vec.Vec.deref sorts) (alloc.vec.Vec.deref v) masks r x.slice (fun y hy => by
      rw [d] at hy ⊢
      have := needs_mem (ev ▸ hy)
      have h := hl _ (List.getElem_mem this.1)
      rw [← getElem!_pos (sorts.val.map Lot.of) _ this.1] at h
      exact ⟨by simpa using this.1, by show _ < x.val.length; have := this.2; omega⟩)
      hm (by omega) (by have := hc _ hr; rw [← ev] at this; simpa [pairs] using this)
    step with key as ⟨y, ly, ey⟩
    rw [d, d, ev] at ey
    exact ⟨_, rfl, ey, ly.trans hx⟩
  · intro it it' x e; simp [layout.sources_loop.body, e]
  · rw [e.1, hz, maskOf, List.range_eq_range']; rfl

end Refine.Yedoma.Pure
