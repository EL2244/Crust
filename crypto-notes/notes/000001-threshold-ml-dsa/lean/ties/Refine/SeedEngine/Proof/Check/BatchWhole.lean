import Refine.SeedEngine.Proof.Check.BatchBase
/-! # A line of whole values -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}

theorem point_whole {P : Plan} {s x} (hs : Stands P s x) {a : Wire} {c : ℕ} (ha : IsWire P a.val C.whole c) :
    store.Store.point s a ⦃ d => IsVec (deg P) (deg P) C.whole c d (x.points a.val) ⦄ :=
  spec_mono (point_is hs a ha.1) fun _ e => by rwa [ha.2.1, ha.2.2] at e
theorem public_whole {P : Plan} {s x} (hs : Stands P s x) {a : Public} {c : ℕ} (ha : IsShown P a.val C.whole c) :
    store.Store.public s a ⦃ d => IsVec (deg P) 1 C.whole c d (x.publics a.val) ⦄ :=
  spec_mono (public_is hs a ha.1 ha.2.2.2) fun _ e => by rwa [ha.2.1, ha.2.2.1] at e
theorem head_spec {w : Slice T} {wl : List R} (hw : Are good el w.val wl) (c : Usize) (hc : c.val ≤ w.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) w { «end» := c }
      ⦃ r => Are good el r.val (wl.take c.val) ∧ r.val.length = c.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := c } w hc) fun r e => ⟨?_, e.2⟩
  rw [e.1]; simpa [List.slice] using hw.take c.val
theorem dot_take (a b : List R) (c : ℕ) : SeedEngine.dot (a.take c) b = ∑ i ∈ range c, a.getD i 0 * b.getD i 0 := by
  rw [dot_getD _ _ (n := c) (by simp)]
  exact sum_congr rfl fun i hi => by rw [getD_take, if_pos (mem_range.1 hi)]
theorem dot_takes (a b : List R) (c : ℕ) : SeedEngine.dot (a.take c) (b.take c) = ∑ i ∈ range c, a.getD i 0 * b.getD i 0 := by
  rw [dot_take]
  exact sum_congr rfl fun i hi => by rw [getD_take, if_pos (mem_range.1 hi)]
theorem map_getD {l : List R} {c : ℕ} (h : l.length = c) : (List.range c).map (fun i => l.getD i 0) = l :=
  ext_getD (by simp [h]) fun k hk => by rw [getD_range_map, if_pos (by simpa using hk)]

section Calls
variable {I : check.Whole T} (h : WholeLaws C good el I)
include h
/-- The first sum less the weighted values of a vector. -/
theorem less_spec {n m planes : ℕ} (w sums : Slice T) (c : Usize) {wl g} (hw : Are good el w.val wl) (hc : c.val ≤ w.val.length)
    (hg : Tally good el sums.val n g) (h1 : 1 ≤ n) {get : Result store.Data} {v : Vec}
    (hd : get ⦃ d => IsVec m planes C.whole c.val d v ⦄) (t : v.There) :
    (do
      let t ← Slice.index_usize sums 0#usize
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) w { «end» := c }
      let d ← get
      let s1 ← I.of d
      let t1 ← I.dot s s1
      let t2 ← I.minus t t1
      Slice.update sums 0#usize t2) ⦃ r => Tally good el r.val n fun a =>
        g a + if 0 = a then -∑ i ∈ range c.val, wl.getD i 0 * (C.values v).getD i 0 else 0 ⦄ := by
  refine spec_bind (hg.read 0#usize h1) fun a ha => ?_
  refine spec_bind (head_spec hw c hc) fun s ⟨hs, ls⟩ => ?_
  refine spec_bind hd fun d hd => ?_
  refine spec_bind (h.of _ _ _ _ _ hd t) fun s1 ⟨hs1, ls1⟩ => ?_
  refine spec_bind (h.dot' hs hs1 (ls.trans ls1.symm)) fun t1 ht1 => ?_
  refine spec_bind (h.minus' ha ht1) fun t2 ht2 => ?_
  rw [dot_take, sub_eq_add_neg] at ht2
  exact hg.write 0#usize h1 ht2

variable {P : Plan} {s x} (hs : Stands P s x)
include hs
theorem lefts_spec (W : Words64) (w : Slice T) (c : Usize) {wl ul} (hw : Are good el w.val wl) (hc : c.val ≤ w.val.length) {a : Wire}
    (ha : IsWire P a.val C.whole c.val) (t : (x.points a.val).There) (u : alloc.vec.Vec T) (hu : Are good el u.val ul)
    (lu : u.val.length + c.val < 2 ^ 60) :
    check.add_whole_loop0_loop0 I { start := 0#usize, «end» := c } s w u a ⦃ r => r.val.length = u.val.length + c.val ∧
      Are good el r.val (ul ++ (List.range c.val).map fun i => wl.getD i 0 * (C.values (x.points a.val)).getD i 0) ⦄ := by
  have := umax W
  unfold check.add_whole_loop0_loop0
  refine index_loop _ (fun k r => r.val.length = u.val.length + k ∧
    Are good el r.val (ul ++ (List.range k).map fun i => wl.getD i 0 * (C.values (x.points a.val)).getD i 0)) _ _ _ _ (by simp)
    ⟨by simp, by simpa using hu⟩ ?_ ?_
  · rintro i it it' r hi e ⟨lr, hr⟩
    simp only [check.add_whole_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_is hw i (by omega)) fun b hb => ?_
    refine spec_bind (point_whole hs ha) fun d hd => ?_
    refine spec_bind (h.of _ _ _ _ _ hd t) fun s1 ⟨hs1, ls1⟩ => ?_
    refine spec_bind (slice_is hs1 i (by omega)) fun b1 hb1 => ?_
    refine spec_bind (h.times' hb hb1) fun b2 hb2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec r b2 (by omega)) fun r' er => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [er, List.length_append, lr]; rfl, ?_⟩
    rw [er, List.range_succ, List.map_append, ← List.append_assoc]
    exact hr.push hb2
  · rintro it it' r e hr
    simp only [check.add_whole_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem whole_products (W : Words64) {n : ℕ} (L : Line) (hL : Whole C P x n L) (w : Slice T) (u v : alloc.vec.Vec T) {wl ul vl}
    (hw : Are good el w.val wl) (hc : L.count.val ≤ w.val.length) (hu : Are good el u.val ul) (hv : Are good el v.val vl)
    (lu : u.val.length + L.count.val * L.form.products.val.length < 2 ^ 60)
    (lv : v.val.length + L.count.val * L.form.products.val.length < 2 ^ 60) :
    check.add_whole_loop0 I { start := 0#usize, «end» := alloc.vec.Vec.len L.form.products } s L.count L.form.products w u v ⦃ u' v' =>
      Are good el u'.val (ul ++ lefts C x.points (L, wl)) ∧ Are good el v'.val (vl ++ rights C x.points (L, wl)) ⦄ := by
  have := umax W
  have ne : L.ring ≠ C.small := fun e => hL.ring.2 (e.symm.trans hL.ring.1)
  unfold check.add_whole_loop0
  refine index_loop _ (fun k r => (r.1.val.length = u.val.length + L.count.val * k ∧ r.2.val.length = v.val.length + L.count.val * k) ∧
    Are good el r.1.val (ul ++ (L.form.products.val.take k).flatMap fun p =>
      (List.range L.count.val).map fun i => wl.getD i 0 * (C.values (x.points p.1.val)).getD i 0) ∧
    Are good el r.2.val (vl ++ (L.form.products.val.take k).flatMap fun p =>
      (List.range L.count.val).map fun i => (C.values (x.points p.2.val)).getD i 0)) _ _ _ _ (by simp)
    ⟨by simp, by simpa using hu, by simpa using hv⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨⟨la, lb⟩, ha, hb⟩
    have hi : i.val < L.form.products.val.length := by simpa using hi
    have le : L.count.val * (i.val + 1) ≤ L.count.val * L.form.products.val.length := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at le
    dsimp only at la lb ha hb
    simp only [check.add_whole_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ i hi) ?_
    rintro ⟨p, q⟩ ep
    obtain ⟨⟨p1, p2⟩, q1, q2⟩ := hL.products _ (ep ▸ List.getElem_mem hi)
    refine spec_bind (lefts_spec h hs W w L.count hw hc p1 p2 a ha (by omega)) fun a' ⟨la', ha'⟩ => ?_
    refine spec_bind (point_whole hs q1) fun d hd => ?_
    refine spec_bind (h.of _ _ _ _ _ hd q2) fun s1 ⟨hs1, ls1⟩ => ?_
    refine spec_bind (extend_spec' _ h.clone b s1 (by omega)) fun b' eb => ?_
    refine (spec_ok _).2 ⟨_, rfl, ⟨by dsimp only; rw [la', la, Nat.mul_succ, Nat.add_assoc],
      by dsimp only; rw [eb, List.length_append, lb, ls1, Nat.mul_succ, Nat.add_assoc]⟩, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem hi, ← ep, List.flatMap_append, ← List.append_assoc]
      simpa using ha'
    · rw [List.take_succ_eq_append_getElem hi, ← ep, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton,
        map_getD (hs1.length.symm.trans ls1)]
      exact eb ▸ hb.append hs1
  · rintro it it' ⟨a, b⟩ e ⟨-, ha, hb⟩
    simp only [check.add_whole_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [vec_len_val, List.take_length] at ha hb
    simp only [lefts, rights, width, rowWeight, entry, if_neg ne]
    exact ⟨ha, hb⟩

theorem slots_spec {n c : ℕ} (w sums : Slice T) (b : Usize) {wl g} (hw : Are good el w.val wl) (hg : Tally good el sums.val n g) {a : Wire}
    (ha : IsWire P a.val C.whole c) (t : (x.points a.val).There) (h1 : 1 ≤ b.val) (hb : b.val = 1 ∨ (b.val ≤ n ∧ b.val ≤ c ∧ 1 ≤ w.val.length)) :
    check.add_whole_loop1 I { start := 1#usize, «end» := b } s a w sums ⦃ r => Tally good el r.val n fun j =>
      g j + if 1 ≤ j ∧ j < b.val then wl.getD 0 0 * (C.values (x.points a.val)).getD j 0 else 0 ⦄ := by
  unfold check.add_whole_loop1
  refine index_loop _ (fun k r => 1 ≤ k ∧ Tally good el r.val n fun j =>
    g j + if 1 ≤ j ∧ j < k then wl.getD 0 0 * (C.values (x.points a.val)).getD j 0 else 0) _ _ _ _ h1
    ⟨by simp, hg.congr fun j _ => by rw [if_neg (by simp; omega), add_zero]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, hr⟩
    simp only [check.add_whole_loop1.body, e, bind_tc_ok]
    refine spec_bind (hr.read i (by omega)) fun t0 h0 => ?_
    refine spec_bind (slice_is hw 0#usize (by simp; omega)) fun t1 ht1 => ?_
    refine spec_bind (point_whole hs ha) fun d hd => ?_
    refine spec_bind (h.of _ _ _ _ _ hd t) fun s1 ⟨hs1, ls1⟩ => ?_
    refine spec_bind (slice_is hs1 i (by omega)) fun t2 ht2 => ?_
    refine spec_bind (h.times' ht1 ht2) fun t3 ht3 => ?_
    refine spec_bind (h.plus' h0 ht3) fun t4 ht4 => ?_
    refine spec_bind (hr.write i (by omega) ht4) fun r' hr' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by omega, hr'.congr fun j _ => ?_⟩
    by_cases k : i.val = j
    · subst k; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), add_zero]; rfl
    · rw [if_neg k, add_zero]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨-, hr⟩
    simp only [check.add_whole_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
end Calls

theorem loop2_eq : @check.add_whole_loop2 = @check.add_whole_loop0 := rfl

/-- The same where the vector may be missing from the line. -/
theorem less_opt {I : check.Whole T} (h : WholeLaws C good el I) {n m planes : ℕ} (w sums : Slice T) (c : Usize) {wl g}
    (hw : Are good el w.val wl) (hc : c.val ≤ w.val.length) (hg : Tally good el sums.val n g) (h1 : 1 ≤ n) (o : Option Usize)
    (get : Usize → Result store.Data) (v : ℕ → Vec) (hd : ∀ a ∈ o, get a ⦃ d => IsVec m planes C.whole c.val d (v a.val) ⦄ ∧ (v a.val).There) :
    (match o with
      | none => ok sums
      | some a => do
        let t ← Slice.index_usize sums 0#usize
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) w { «end» := c }
        let d ← get a
        let s1 ← I.of d
        let t1 ← I.dot s s1
        let t2 ← I.minus t t1
        Slice.update sums 0#usize t2) ⦃ r => Tally good el r.val n fun j =>
      g j + if 0 = j then -∑ i ∈ range c.val, wl.getD i 0 * o.elim 0 (fun a => (C.values (v a.val)).getD i 0) else 0 ⦄ := by
  cases o with
  | none => exact (spec_ok _).2 (hg.congr fun j _ => by simp)
  | some a => exact less_spec h w sums c hw hc hg h1 (hd a rfl).1 (hd a rfl).2

theorem add_whole_spec (W : Words64) {I : check.Whole T} (h : WholeLaws C good el I) {P : Plan} {s x} (hs : Stands P s x) {n : ℕ} (L : Line)
    (hL : Whole C P x n L) (w sums : Slice T) (u v : alloc.vec.Vec T) {wl g ul vl} (hw : Are good el w.val wl)
    (hc : L.count.val ≤ w.val.length) (hg : Tally good el sums.val n g) (h1 : 1 ≤ n) (hu : Are good el u.val ul) (hv : Are good el v.val vl)
    (lu : u.val.length + L.count.val * L.form.products.val.length < 2 ^ 60)
    (lv : v.val.length + L.count.val * L.form.products.val.length < 2 ^ 60) :
    check.add_whole I s L w sums u v ⦃ r u' v' => Tally good el r.val n (fun a => g a + linearIn C x a (L, wl)) ∧
      Are good el u'.val (ul ++ lefts C x.points (L, wl)) ∧ Are good el v'.val (vl ++ rights C x.points (L, wl)) ⦄ := by
  have ne : L.ring ≠ C.small := fun e => hL.ring.2 (e.symm.trans hL.ring.1)
  have wire := fun (r : Slice T) g' (hr : Tally good el r.val n g') => less_opt h w r L.count hw hc hr h1 L.wire (store.Store.point s) x.points
    fun a ha => ⟨point_whole hs (hL.wire a ha).1, (hL.wire a ha).2⟩
  have shown := fun (r : Slice T) g' (hr : Tally good el r.val n g') => less_opt h w r L.count hw hc hr h1 L.public (store.Store.public s) x.publics
    fun a ha => ⟨public_whole hs (hL.shown a ha).1, (hL.shown a ha).2⟩
  have prods := whole_products h hs W L hL w u v hw hc hu hv lu lv
  unfold check.add_whole
  cases e : L.form.linear with
  | none =>
    refine spec_bind (wire _ _ hg) fun r1 h1' => spec_bind (shown _ _ h1') fun r2 h2 => spec_bind prods ?_
    rintro ⟨u', v'⟩ ⟨hu', hv'⟩
    refine (spec_ok _).2 ⟨h2.congr fun j _ => ?_, hu', hv'⟩
    simp only [linearIn, plain, rowWeight, entry, if_neg ne, e, Option.elim_none]
    rcases hL.slot with ⟨e1, -, e2, e3⟩ | ⟨a, e1, e2⟩
    · simp [e1, e2, e3]
    · simp only [e1, e2, mul_sub, sum_sub_distrib, mul_zero, sum_const_zero]
      split <;> ring
  | some a =>
    obtain ⟨t, c, ha, lc, ln⟩ := hL.linear a e
    refine spec_bind (hg.read 0#usize h1) fun t0 h0 => ?_
    refine spec_bind (head_spec hw _ hc) fun s0 ⟨hs0, ls0⟩ => ?_
    refine spec_bind (point_whole hs ha) fun d hd => ?_
    refine spec_bind (h.of _ _ _ _ _ hd t) fun s1 ⟨hs1, ls1⟩ => ?_
    refine spec_bind (head_spec hs1 _ (by omega)) fun s2 ⟨hs2, ls2⟩ => ?_
    refine spec_bind (h.dot' hs0 hs2 (ls0.trans ls2.symm)) fun t1 ht1 => ?_
    refine spec_bind (h.plus' h0 ht1) fun t2 ht2 => ?_
    refine spec_bind (Slice.index_mut_usize_spec sums 0#usize (by have := hg.1; simp; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    rw [dot_takes] at ht2
    have hset := hg.set ht2
    rw [← Slice.set_val_eq] at hset
    have tail : ∀ b : Usize, (b.val = if L.slot = none then n else 1) → (do
        let sums2 ← check.add_whole_loop1 I { start := 1#usize, «end» := b } s a w (sums.set 0#usize t2)
        let sums3 ← (match L.wire with
          | none => ok sums2
          | some a => do
            let t ← Slice.index_usize sums2 0#usize
            let s0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) w { «end» := L.count }
            let d ← store.Store.point s a
            let s1 ← I.of d
            let t1 ← I.dot s0 s1
            let t2 ← I.minus t t1
            Slice.update sums2 0#usize t2)
        let sums4 ← (match L.public with
          | none => ok sums3
          | some a => do
            let t ← Slice.index_usize sums3 0#usize
            let s0 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) w { «end» := L.count }
            let d ← store.Store.public s a
            let s1 ← I.of d
            let t1 ← I.dot s0 s1
            let t2 ← I.minus t t1
            Slice.update sums3 0#usize t2)
        let (x1, y1) ← check.add_whole_loop0 I { start := 0#usize, «end» := alloc.vec.Vec.len L.form.products } s L.count
          L.form.products w u v
        ok (sums4, x1, y1)) ⦃ r u' v' => Tally good el r.val n (fun a => g a + linearIn C x a (L, wl)) ∧
      Are good el u'.val (ul ++ lefts C x.points (L, wl)) ∧ Are good el v'.val (vl ++ rights C x.points (L, wl)) ⦄ := by
      intro b hb
      have hb' : 1 ≤ b.val ∧ (b.val = 1 ∨ (b.val ≤ n ∧ b.val ≤ c ∧ 1 ≤ w.val.length)) := by
        rcases hL.slot with ⟨e1, e2, -⟩ | ⟨a, e1, -⟩
        · have := ln e1
          rw [if_pos e1] at hb; omega
        · rw [if_neg (by simp [e1])] at hb; omega
      refine spec_bind (slots_spec h hs w _ b hw hset ha t hb'.1 hb'.2) fun r0 hr0 => ?_
      refine spec_bind (wire _ _ hr0) fun r1 h1' => spec_bind (shown _ _ h1') fun r2 h2 => spec_bind prods ?_
      rintro ⟨u', v'⟩ ⟨hu', hv'⟩
      refine (spec_ok _).2 ⟨h2.congr fun j hj => ?_, hu', hv'⟩
      simp only [linearIn, plain, rowWeight, entry, if_neg ne, e, Option.elim_some]
      rcases hL.slot with ⟨e1, e4, e2, e3⟩ | ⟨a, e1, e2⟩
      · rw [if_pos e1] at hb
        rcases Nat.eq_zero_or_pos j with rfl | k
        · simp [e1, e2, e3, e4]
        · simp [e1, e2, e3, k.ne, hb, hj, Nat.one_le_iff_ne_zero, k.ne']
      · rw [if_neg (by simp [e1])] at hb
        simp only [e1, e2, mul_sub, sum_sub_distrib, hb]
        rw [if_neg (show ¬ (1 ≤ j ∧ j < 1) by omega)]
        show _ + (if 0 = j then _ else _) + _ + _ + _ = _
        split <;> ring
    cases e' : L.slot with
    | none =>
      have := tail (sums.set 0#usize t2).len (by rw [if_pos e', Slice.len_val]; exact hset.1)
      simp only [core.option.Option.is_none, Option.isNone_none, if_true, bind_tc_ok, loop2_eq]
      exact this
    | some k =>
      have := tail 1#usize (by rw [if_neg (by simp [e'])]; rfl)
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, bind_tc_ok, loop2_eq]
      exact this

end Refine.SeedEngine.Batch.Check.Proof
