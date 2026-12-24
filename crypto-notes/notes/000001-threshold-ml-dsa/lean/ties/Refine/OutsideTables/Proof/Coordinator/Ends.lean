import Refine.OutsideTables.Proof.Coordinator.Owed
/-! # The end of a list -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

/-- The positions of a list read as pairs of items. -/
def Paired (v : List (Std.Array view.Name 2#usize)) (l : List (Item × Item)) : Prop := v.map (·.val.map item) = l.map fun x => [x.1, x.2]
theorem Paired.length {v l} (h : Paired v l) : v.length = l.length := by simpa using congrArg List.length h
theorem Paired.at {v l} (h : Paired v l) {i : ℕ} (hi : i < l.length) : ∃ x y, (v[i]'(h.length ▸ hi)).val = [x, y] ∧ item x = l[i].1 ∧ item y = l[i].2 := by
  obtain ⟨x, y, e⟩ := List.length_eq_two.1 (show (v[i]'(h.length ▸ hi)).val.length = 2 from (v[i]'_).property)
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h.length ▸ hi : i < v.length), Option.map_some, e,
    List.map_cons, List.map_nil, Option.some.injEq, List.cons.injEq, and_true] at this
  exact ⟨x, y, e, this⟩
def side (kind : ℕ) (x : Item × Item) : Item := if kind = 0 then x.1 else x.2
theorem side_zero : side 0 = fun x => x.1 := rfl
theorem side_one : side 1 = fun x => x.2 := rfl
theorem part_spec (W : Words64) (v : Slice (Std.Array view.Name 2#usize)) (kind a : Usize) (free spent : alloc.vec.Vec view.Name) {l} (h : Paired v.val l)
    (hk : kind.val < 2) (hl : l.length ≤ 16) (hf : free.val.length < 2 ^ 50) (hs : spent.val.length < 2 ^ 50) :
    coordinator.part v kind a free spent ⦃ x y => items x = (l.drop a.val).map (side kind.val) ++ items free ∧
      items y = items spent ++ (l.take a.val).map (side kind.val) ⦄ := by
  have := umax W
  have lv := h.length
  unfold coordinator.part coordinator.part_loop
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec view.Name × alloc.vec.Vec view.Name => items r.1 = items spent ++ (l.take a.val).map (side kind.val) ∧
    items r.2 = (l.drop a.val).map (side kind.val)) ?_ ?_
  · refine index_loop _ (fun j (r : alloc.vec.Vec view.Name × alloc.vec.Vec view.Name) => items r.1 = items spent ++ ((l.take j).take a.val).map (side kind.val) ∧
      items r.2 = ((l.take j).drop a.val).map (side kind.val)) _ _ _ _ (by simp) (by simp [items]) ?_ ?_
    · rintro j it it' ⟨s, t⟩ hj e ⟨h1, h2⟩
      have hj : j.val < l.length := by simpa [lv] using hj
      obtain ⟨x, y, ev, ex, ey⟩ := h.at hj
      have ls := congrArg List.length h1; have lt := congrArg List.length h2
      simp only [items, List.length_map, List.length_append, List.length_take, List.length_drop] at ls lt
      have pick : ∀ z, z = (v.val[j.val]'(by omega)).val[kind.val]'(by simp [ev, hk]) → item z = side kind.val l[j.val] := fun z hz => by
        have : kind.val = 0 ∨ kind.val = 1 := by omega
        rcases this with k | k <;> simp [hz, ev, k, side, ex, ey]
      simp only [coordinator.part_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      split
      all_goals
        step as ⟨u, hu⟩
        step as ⟨z, hz⟩
        step as ⟨w, hw⟩
        have := pick z (by simp [hz, hu])
        refine ⟨_, rfl, ?_⟩
        simp only [items] at h1 h2 ⊢
        rw [List.take_succ_eq_append_getElem hj]
      · have : a.val ≤ (l.take j.val).length := by simp; scalar_tac
        rw [List.take_append_of_le_length this, List.drop_append_of_le_length this]
        simp [hw, h1, h2, *]
      · have : (l.take j.val ++ [l[j.val]]).length ≤ a.val := by simp; scalar_tac
        rw [List.take_of_length_le this, List.drop_of_length_le this]
        rw [List.take_of_length_le (by simp at this ⊢; omega)] at h1
        rw [List.drop_of_length_le (by simp at this ⊢; omega)] at h2
        simp only [hw, h1, h2, List.map_append, List.map_cons, List.map_nil, List.append_assoc, and_self, *]
    · rintro it it' ⟨s, t⟩ e hs
      simp only [coordinator.part_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (l := l) (by simp [lv])] at hs⟩
  rintro ⟨s, t⟩ ⟨h1, h2⟩
  have lt : t.val.length ≤ 16 := by have := congrArg List.length h2; simp [items] at this; omega
  simp only [uncurry_apply_pair]
  step with extend_spec' view.Name.Insts.CoreCloneClone (fun _ => rfl) t free.deref (by simp; omega) as ⟨w, hw⟩
  exact ⟨by simp only [items] at h2 ⊢; simp [hw, h2], h1⟩

/-- The board after the items in l are counted as spent. -/
def counted (b : Board) (l : List Item) : Board :=
  { b with counts := { b.counts with spent := b.counts.spent.mapIdx fun kind c => c + l.countP (·.kind = kind) }
           batches := b.batches.map fun s => { s with left := s.left - l.countP (·.rid = s.rid) } }
theorem counted_step (b : Board) (l : List Item) (x) : counted (counted b l) [x] = counted b (l ++ [x]) := by
  simp only [counted, List.mapIdx_mapIdx, List.map_map, Function.comp_def, List.countP_append, add_assoc, Nat.sub_sub]
theorem spend_spec (h : Core c b) (x : view.Name) (hk : x.kind.val < 3) (hc : ∀ y ∈ b.counts.spent, y < 2 ^ 63)
    (hl : ∀ s ∈ b.batches, s.rid = (item x).rid → 0 < s.left) : Coordinator.spend c x ⦃ (Goes c · (counted b [item x])) ⦄ := by
  have lb := h.batches.length_eq
  have sp : b.counts.spent = nats c.counts.spent.val := by rw [h.plain.2.1]; rfl
  set Z : Stored → Stored := fun s => { s with left := s.left - [item x].countP (·.rid = s.rid) } with hZ
  unfold Coordinator.spend Coordinator.spend_loop
  step as ⟨i, hi⟩
  have hi : i.val = x.kind.val := by scalar_tac
  step as ⟨u, hu⟩
  have : u.val < 2 ^ 63 := hc _ (by rw [sp, hu]; exact List.mem_map_of_mem (List.getElem_mem _))
  step as ⟨w, hw⟩
  step as ⟨a, ha⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec coordinator.Batch => List.Forall₂ (IsStored c.record.profile) v.val (b.batches.map Z)) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec coordinator.Batch) => List.Forall₂ (IsStored c.record.profile) v.val
      (b.batches.mapIdx fun j x => if j < k then Z x else x)) _ _ _ _ (by simp) (by simpa [Frazil.Desk.Proof.mapIdx_id] using h.batches) ?_ ?_
    · intro k it it' v hk e hv
      have hk : k.val < b.batches.length := by simpa [lb] using hk
      obtain ⟨lt, hs⟩ := forall₂_at hv (i := k.val) (y := b.batches[k.val]) (by simp [hk])
      simp only [Coordinator.spend_loop.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [array_eq, bind_tc_ok]
      step as ⟨n, hn⟩
      have en : n.val = [item x].countP (·.rid = b.batches[k.val].rid) := by
        rw [hn, ← hs.1, ← hy]
        by_cases c : y.rid = x.rid
        · simp [c, item]
        · have : x.rid.val ≠ y.rid.val := fun e => c (arr_eq.2 e.symm)
          simp [c, item, this]
      step as ⟨z, back, hz, hb⟩
      have : n.val ≤ z.left.val := by
        rw [en, hz, hs.2.2.2, List.countP_singleton]
        split
        · exact hl _ (List.getElem_mem hk) (by simp_all)
        · exact Nat.zero_le _
      step as ⟨d, hd⟩
      refine ⟨_, rfl, ?_⟩
      have := forall₂_set hv (i := k.val) (x := { z with left := d }) (y := b.batches[k.val]) (f := Z) (by simp [hk])
        ⟨hz ▸ hs.1, hz ▸ hs.2.1, hz ▸ hs.2.2.1, by simp only [hZ]; rw [hd, en, hz, hs.2.2.2]⟩
      rw [hb, alloc.vec.Vec.set_val_eq]
      convert this using 1
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_mapIdx, List.getElem_modify]
      split_ifs <;> first | rfl | omega
    · intro it it' v e hv
      simp only [Coordinator.spend_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      convert hv using 1
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_mapIdx]
      rw [if_pos (by simpa [lb] using h2)]
  have ⟨p1, p2, p3⟩ := h.plain
  refine (spec_ok _).2 ⟨⟨h.fixed, ⟨p1, ?_, p3⟩, h.pools, hv, h.run⟩, Same.refl c⟩
  simp only [counted, p2, tally, Tally.mk.injEq, true_and, ha, Array.set_val_eq]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [nats, List.getElem_mapIdx, List.getElem_map, List.getElem_set, List.countP_singleton, item, ← hi]
  split_ifs <;> simp_all
theorem spends_spec (h : Core c b) (v : alloc.vec.Vec view.Name) (hk : ∀ x ∈ items v, x.kind < 3) (hv : v.val.length ≤ 33)
    (hc : ∀ y ∈ b.counts.spent, y < 2 ^ 62 + 2 ^ 40) (hl : ∀ s ∈ b.batches, (items v).countP (·.rid = s.rid) ≤ s.left) :
    Coordinator.end_loop ⟨0#usize, v.len⟩ c v ⦃ (Goes c · (counted b (items v))) ⦄ := by
  unfold Coordinator.end_loop
  refine index_loop _ (fun k d => Goes c d (counted b ((items v).take k))) _ _ _ _ (by simp)
    ⟨by simpa [counted, Frazil.Desk.Proof.mapIdx_id] using h, Same.refl c⟩ ?_ ?_
  · rintro k it it' d hk' e ⟨g, s⟩
    have lt : k.val < (items v).length := by simpa [items] using hk'
    simp only [Coordinator.end_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : item x = (items v)[k.val] := by simp [items, hx]
    refine spec_bind (spend_spec g x (hk (item x) (ex ▸ List.getElem_mem lt)) (fun y hy => ?_) fun t ht e => ?_) fun d' ⟨g', s'⟩ => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      simp only [counted, List.getElem_mapIdx, List.length_mapIdx] at hi ⊢
      have := hc _ (List.getElem_mem hi)
      have := List.countP_le_length (p := fun y : Item => decide (y.kind = i)) (l := (items v).take k.val)
      simp only [List.length_take, items, List.length_map] at this
      simp only [items]; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      have := hl u hu
      have := (List.take_sublist (k.val + 1) (items v)).countP_le (p := fun y : Item => decide (y.rid = u.rid))
      rw [List.take_succ_eq_append_getElem lt, List.countP_append, ← ex, List.countP_singleton, if_pos (by simpa using e.symm)] at this
      dsimp only; omega
    · exact (spec_ok _).2 ⟨_, rfl, by rwa [counted_step, ex, ← List.take_succ_eq_append_getElem lt] at g', s.trans s'⟩
  · rintro it it' d e g
    simp only [Coordinator.end_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [items])] at g⟩

/-- What the end of a list reads of it. -/
structure Ending (r : coordinator.Run) (f : Live) : Prop where
  names : r.pool.val = f.pool ∧ item r.coin = f.coin ∧ Paired r.positions.val f.positions
  told : bytes r.seeds.val = f.seeds ∧ bytes r.owed.val = f.owed.flatten
theorem ending {r f} (h : IsLive p r f) : Ending r f := ⟨h.names, h.told.2⟩
theorem asked_at (r : coordinator.Run) : Array.index_usize r.asked 1#usize ⦃ x => x.val = (nats r.asked.val)[1]! ⦄ := by
  step as ⟨x, hx⟩
  rw [nats, hx, getElem!_pos _ _ (by simp), List.getElem_map]
theorem end_spec (W : Words64) (h : Core c b) {r f} (o : Out c.record.profile b f) (e : Ending r f) (m : Room (2 ^ 33) b) (pass : Option Both) {K}
    (hp : Option.Rel (Has (6 * keepers c.record.profile, 2 * keepers c.record.profile)) pass K)
    (ha : K ≠ none → 0 < f.answered ∧ (nats r.asked.val)[1]! = f.answered ∧ r.picks.val.length = f.picks.length) :
    Coordinator.end c r pass ⦃ (Goes c · (b.ends c.record f K)) ⦄ := by
  have := umax W
  have row := h.row
  have z := sizes row
  obtain ⟨x, hx⟩ := o.pool
  obtain ⟨e0, e1, e2⟩ := e.names
  have hx' : b.pools[r.pool.val]? = some x := e0 ▸ hx
  obtain ⟨lt, px⟩ := forall₂_at h.pools hx'
  obtain ⟨fa, fk, fc, ef, ea, ek, ec⟩ := IsPool.free px
  obtain ⟨m0, m1, m2, -⟩ := m.2.2.2 x (List.mem_of_getElem? hx)
  have o1 := owed_le row (o.frame.pools.2 x (List.mem_of_getElem? hx)).2.1
  have o2 := owed_le row o.owed.2
  have o3 := o.owed.1
  have lp := e2.length
  have sz := o.size.2
  set a := K.elim f.positions.length fun _ => f.answered with hA
  set k := K.elim f.positions.length fun _ => f.picks.length with hK
  set last := K.elim (entry 7 f.coin 0 []) fun κ => entry 6 f.coin (f.answered - 1) (showBytes c.record.profile 1 κ) with hL
  unfold Coordinator.end
  step as ⟨q, back, hq, hb⟩
  simp only [lift, bind_tc_ok]
  step as ⟨em, hem⟩
  refine spec_bind (Pₘ := fun q1 : coordinator.Pool => q1 = { q with owed := q1.owed } ∧
    bytes q1.owed.val = (x.owed ++ if f.seeds = [] then f.owed else []).flatten) ?_ fun q1 ⟨eq1, ho1⟩ => ?_
  · have es : em = true ↔ f.seeds = [] := by rw [hem, ← e.told.1]; simp [bytes]
    have lq : q.owed.val.length = x.owed.flatten.length := by rw [← bytes_length, hq, px.2.2.2]
    have lr : r.owed.val.length = f.owed.flatten.length := by rw [← bytes_length, e.told.2]
    split
    · have : q.owed.val.length + r.owed.deref.val.length ≤ Usize.max := by simp only [deref_val]; omega
      step as ⟨v, hv⟩
      rw [if_pos (es.1 ‹_›), hv]; simp [hq, px.2.2.2, e.told.2]
    · exact (spec_ok _).2 ⟨rfl, by rw [if_neg (mt es.2 ‹_›), hq, px.2.2.2]; simp⟩
  have l1 : q1.owed.val.length < 2 ^ 49 := by
    rw [← bytes_length, ho1, List.flatten_append, List.length_append]
    split
    · omega
    · simp only [List.flatten_nil, List.length_nil]; omega
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec U8 × Std.Array Usize 2#usize => bytes y.1.val = bytes q1.owed.val ++ last ∧ nats y.2.val = [a, k]) ?_ ?_
  · cases hp
    · rename_i κ K hκ
      obtain ⟨_, a1, a2⟩ := ha nofun
      step with asked_at as ⟨i, hi⟩
      rw [a1] at hi
      step as ⟨j, hj⟩
      step with showing_spec W row 1#usize κ (by simp) hκ as ⟨s, hs⟩
      have : s.val.length = 1 + 32 * keepers c.record.profile := by rw [← bytes_length, hs, showBytes_length]
      step with entry_spec W _ _ _ s.deref q1.owed (by omega) (by simp; omega) as ⟨v, hv⟩
      step with asked_at as ⟨i', hi'⟩
      exact ⟨by rw [hv, deref_val, hs, hj, hi, e1, hL]; simp [view.SHOW], by rw [a1] at hi'; simp [Array.make, nats, hi', a2, hA, hK]⟩
    · refine spec_bind (entry_spec W _ _ _ _ q1.owed (by omega) (by simp)) fun v hv => (spec_ok _).2 ?_
      exact ⟨by rw [hv, e1, hL]; simp [view.CLOSE]; rfl, by simp [Array.repeat, nats, hA, hK, lp]⟩
  rintro ⟨v, fr⟩ ⟨hv, hfr⟩
  obtain ⟨i0, i1, efr⟩ := List.length_eq_two.1 (show fr.val.length = 2 from fr.property)
  simp only [efr, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfr
  have q1f : q1.free.val = [fa, fk, fc] := by rw [eq1, hq]; exact ef
  have la : fa.val.length = x.attempts.length := by simp [← ea, items]
  have lk : fk.val.length = x.kits.length := by simp [← ek, items]
  simp only [uncurry_apply_pair]
  step as ⟨j0, hj0⟩
  step as ⟨u0, bk0, hu0, hb0⟩
  refine spec_bind (part_spec W r.positions.deref 0#usize j0 u0 _ (by rw [deref_val]; exact e2) (by simp) sz (by simp [hu0, q1f]; omega)
    (by simp [alloc.slice.Slice.into_vec])) fun ⟨w0, s0⟩ ⟨hw0, hs0⟩ => ?_
  simp only [uncurry_apply_pair]
  step as ⟨j1, hj1⟩
  step as ⟨u1, bk1, hu1, hb1⟩
  have ls0 : s0.val.length ≤ 17 := by
    have := congrArg List.length hs0; simp [items, alloc.slice.Slice.into_vec] at this; omega
  step with part_spec W r.positions.deref 1#usize j1 u1 s0 (by rw [deref_val]; exact e2) (by simp) sz (by simp [hu1, hb0, q1f]; omega)
    (by omega) as ⟨w1, s1, hw1, hs1⟩
  have ej0 : j0.val = a := by simp [hj0, efr, hfr.1]
  have ej1 : j1.val = k := by simp [hj1, efr, hfr.2]
  have sp : items s1 = spentOf f a k := by
    rw [hs1, hs0, ej0, ej1]; simp [items, alloc.slice.Slice.into_vec, Array.make, e1, spentOf, side_zero, side_one]
  have ol : Owed c.record.profile last := by
    rw [hL]; cases K
    exacts [owed_entry (o.coin_rid h.named) (by simp) rfl, owed_entry (o.coin_rid h.named) (by simp) (showBytes_length ..)]
  have fr := freed_frame o a k ol
  have c1 : Core { c with pools := back { q1 with free := bk1 w1, owed := v } } (freed c.record b f a k last) := by
    rw [freed, ← e0]
    refine h.pool hx' _ _ (y := { q1 with free := bk1 w1, owed := v }) (by rw [hb]; simp) ⟨by rw [eq1, hq]; exact px.1, by rw [eq1, hq]; exact px.2.1, ?_, ?_⟩
    · simp [hb1, hb0, q1f, hw0, hw1, hu0, hu1, ej0, ej1, ea, ek, ec, side_zero, side_one]
    · simp [hv, ho1]
  refine spec_bind (spends_spec c1 s1 (fun y hy => ?_) ?_ (fun y hy => ?_) fun s hs => ?_) fun c2 ⟨g2, t2⟩ => ?_
  · simp only [sp, spentOf, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hy
    rcases hy with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [o.kinds.1]; omega
    · rw [(o.kinds.2 t (List.mem_of_mem_take ht)).1]; omega
    · rw [(o.kinds.2 t (List.mem_of_mem_take ht)).2]; omega
  · have := congrArg List.length sp; simp [items, spentOf] at this; omega
  · have := m.1 y (List.mem_append_right _ hy); omega
  · rw [sp, fr.ledger.left_ge hs, List.countP_map]; exact Nat.le_add_left ..
  rw [sp] at g2
  have ll : last.length ≤ 301 := by simpa using owed_le row (l := [last]) (by simpa using ol)
  refine spec_mono (sweep_spec W g2 r.pool (x := _) (by rw [e0]; exact inPool_get hx _) (by have := m.2.2.1; simp [counted, freed, Board.inPool]; omega) ?_)
    fun c3 ⟨g3, t3⟩ => ⟨by rw [e0] at g3; exact g3, t2.trans t3⟩
  have := congrArg List.length ho1
  simp only [List.flatten_append, List.length_append, bytes_length, List.flatten_singleton] at this ⊢
  omega
theorem abandon_spec (W : Words64) (h : At c b) (s : Small b) : Coordinator.abandon c ⦃ (Moved c · (b.abandon c.record)) ⦄ := by
  unfold Coordinator.abandon Board.abandon
  have hr := h.run
  rcases e : b.run with _ | f <;> rcases e' : c.run with _ | r <;> rw [e, e'] at hr <;> cases hr <;> simp only [core.option.Option.take, Option.elim]
  · exact (spec_ok _).2 (by rw [show ({ c with run := none } : Coordinator) = c by rw [← e']]; exact moved_refl h)
  · rename_i hl
    have c0 : Core { c with run := none } { b with run := none } := ⟨h.fixed, h.plain, h.pools, h.batches, .none⟩
    have o := h.fit.out e
    have m := small_room s
    exact spec_mono (end_spec W c0 o (ending hl) (m.mono (by omega)) none .none (absurd rfl)) fun _ g => g.moved (ends_fit o c0.named none)

end Refine.OutsideTables.Desk.Proof
