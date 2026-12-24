import Refine.Aggregate.Proof.Opening.Fold
import Refine.Aggregate.Proof.Opening.Rows
open Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Math.Rows aggregate_verify.outer.opening aggregate_verify.outer.params

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)

noncomputable def absMerged (m : Merged) : E2 × E2 × E2 := (toE2 m.g, toE2 m.z, toE2 m.y)
noncomputable def reweigh (r : E2) (c : ℕ) (e : E2 × E2 × E2) : E2 × E2 × E2 := (e.1 * (1 + r + r * e.2.2 ^ 2 ^ c), e.2)

theorem state_set {α : Type} (f : α → α) (l : List α) {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).map f ++ l.drop (i + 1) = ((l.take i).map f ++ l.drop i).set i (f l[i]) := by
  have hl : ((l.take i).map f).length = i := by simp [h.le]
  rw [List.set_append_right _ _ hl.le, hl, Nat.sub_self, List.take_add_one, List.getElem?_eq_getElem h,
    List.drop_eq_getElem_cons h, List.set_cons_zero, List.map_append, List.append_assoc]
  rfl

@[step] theorem State_fold_spec (s : State) (c : Usize) (a : Array S2 4#usize) (r β : S2) {st : St E2 5}
    (h : StRel s st) (hl : st.ro.length < 2 ^ 16) :
    State.fold s c a r β ⦃ s' => s'.batched = s.batched ∧ StRel s'
      (st.fold c.val (toE2 a.val[0]!, toE2 a.val[1]!, toE2 a.val[2]!, toE2 a.val[3]!) (toE2 r) (toE2 β) st.pt) ⦄ := by
  unfold State.fold State.fold_loop0 State.fold_loop1
  refine spec_bind (Field.two_idx_spec a 0#usize (by simp)) fun c0 a0 => ?_
  refine spec_bind (Field.two_idx_spec a 1#usize (by simp)) fun c2 a1 => ?_
  refine spec_bind (Field.two_idx_spec a 2#usize (by simp)) fun e0 a2 => ?_
  refine spec_bind (Field.two_idx_spec a 3#usize (by simp)) fun e1 a3 => ?_
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  step as ⟨x5, h5⟩
  step as ⟨x6, h6⟩
  step as ⟨x7, h7⟩
  step as ⟨x8, h8⟩
  step as ⟨x9, h9⟩
  refine spec_bind (Field.range_loop _ s.merged.val.length
    (fun j (v : Vec Merged) => v.val.map absMerged =
      ((s.merged.val.map absMerged).take j).map (reweigh (toE2 r) c.val) ++ (s.merged.val.map absMerged).drop j)
    (fun v : Vec Merged => v.val.map absMerged = (s.merged.val.map absMerged).map (reweigh (toE2 r) c.val))
    _ _ (by simp) (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi eq hv
    have hl : v.val.length = s.merged.val.length := by
      have := congrArg List.length hv
      simp at this; omega
    have hi' : i.val < (s.merged.val.map absMerged).length := by simpa using hi
    have hat : absMerged (v.val[i.val]'(by omega)) = (s.merged.val.map absMerged)[i.val] := by
      rw [← List.getElem_map absMerged (h := by simpa using hl ▸ hi)]
      simp only [hv]
      rw [List.getElem_append_right (by simp)]
      simp [min_eq_left hi.le]
    unfold State.fold_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi v i (by omega)) fun m hm => ?_
    step as ⟨y0, k0⟩
    refine spec_bind (fold_vi v i (by omega)) fun m1 hm1 => ?_
    step as ⟨y1, k1⟩
    step as ⟨y2, k2⟩
    step as ⟨y3, k3⟩
    step as ⟨y4, k4⟩
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v i (by show _ < v.val.length; omega))
      fun ⟨m2, back⟩ ⟨hm2, hb⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb, alloc.vec.Vec.set_val_eq, List.map_set, hv, state_set _ _ hi', ← hat]
    refine congrArg (List.set _ _) ?_
    simp only [absMerged, reweigh, k4, k3, k2, k1, k0, hm, hm1, hm2, toE2_ONE]
  · intro it v eq hv
    unfold State.fold_loop0.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨v, rfl, ?_⟩
    rw [hv, List.take_of_length_le (by simp), List.drop_of_length_le (by simp), List.append_nil]
  refine spec_bind (Field.range_loop _ 5
    (fun j (x : Points × Served) => x.1 = s.ahead ∧ ∀ i : Fin 5, i.val < j →
      toE2 x.2.values.val[i.val]! = (1 + toE2 r) * (st.hv i).1 + (toE2 r + toE2 β * (st.pt i).1) * (st.hv i).2)
    (fun x : Points × Served => x.1 = s.ahead ∧ ∀ i : Fin 5,
      toE2 x.2.values.val[i.val]! = (1 + toE2 r) * (st.hv i).1 + (toE2 r + toE2 β * (st.pt i).1) * (st.hv i).2)
    _ _ (by simp [SAMPLES]) (by simp) ⟨rfl, by simp⟩ ?_ ?_) fun x hx => ?_
  · rintro i it it' ⟨p, sv⟩ hi eq ⟨rfl, hv⟩
    unfold State.fold_loop1.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (Field.two_idx_spec _ i hi) fun q0 g0 => ?_
    refine spec_bind (Field.two_idx_spec _ 0#usize (by simp)) fun z g1 => ?_
    refine spec_bind (Field.two_idx_spec _ i hi) fun q1 g2 => ?_
    refine spec_bind (Field.two_idx_spec _ 0#usize (by simp)) fun b1 g3 => ?_
    refine spec_bind (Field.two_idx_spec _ 1#usize (by simp)) fun b2 g4 => ?_
    step as ⟨y0, k0⟩
    step as ⟨y1, k1⟩
    step as ⟨y2, k2⟩
    step as ⟨y3, k3⟩
    step as ⟨y4, k4⟩
    step as ⟨y5, k5⟩
    refine spec_bind (Array.update_spec sv.values i y5 (by simpa using hi)) fun a' ha' => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_⟩
    have h5 : sv.values.val.length = 5 := by simp
    dsimp only at hv ⊢
    rw [ha', Array.set_val_eq]
    by_cases e : j.val = i.val
    · rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
        k5, k4, k3, k2, k1, k0, toE2_ONE, ← h.hv, ← h.pt, g4, g3, g2, g1, g0]
      simp only [pairs5, e]
      rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getElem!_eq_getElem?_getD]
      exact hv j (by omega)
  · rintro it ⟨p, sv⟩ eq ⟨e, hv⟩
    unfold State.fold_loop1.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e, fun i => hv i i.2⟩
  obtain ⟨p, sv⟩ := x
  obtain ⟨rfl, hx⟩ := hx
  have hd : s.drawn.val.length < 2 ^ 16 := by simpa [h.ro] using hl
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := fold_max; omega)) fun v1 hv1 => (spec_ok _).2 ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, h.pt, h.hv, h.pt, hx⟩
  · simp only [St.fold, newClaim, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0, a0, a1, a2, a3, h.claim]
    rfl
  · simp only [St.fold, hv1, h.ro, l2, List.map_append, List.reverse_append]
    rfl
  · simp only [St.fold, h.mer]
    exact hv.symm

@[step] theorem State_merge_spec (s : State) (coins : Slice S2) {st : St E2 5} (h : StRel s st)
    (hc : coins.val.length = 5) (hl : st.mer.length < 2 ^ 16) :
    State.merge s coins ⦃ s' => s'.batched = s.batched ∧
      StRel s' (st.merge fun i => pt (l2 coins.val) i.val) ⦄ := by
  unfold State.merge State.merge_loop
  step as ⟨vs, e0⟩
  step as ⟨d, e1⟩
  step as ⟨cl, e2⟩
  have hml : s.merged.val.length < 2 ^ 16 := by simpa [h.mer] using hl
  refine spec_bind (Field.range_loop _ 5
    (fun j (x : Vec Merged × Points) => x.2 = s.served.points ∧ x.1.val.map absMerged =
      st.mer ++ (List.ofFn fun i : Fin 5 => (pt (l2 coins.val) i.val, st.old i)).take j)
    (fun x : Vec Merged × Points => x.2 = s.served.points ∧ x.1.val.map absMerged =
      st.mer ++ List.ofFn fun i : Fin 5 => (pt (l2 coins.val) i.val, st.old i))
    _ _ (by simp [SAMPLES]) (by simp) ⟨rfl, by rw [h.mer]; exact (List.append_nil _).symm⟩ ?_ ?_) fun x hx => ?_
  · rintro i it it' ⟨v, p⟩ hi eq ⟨rfl, hv⟩
    dsimp only at hv
    have hvl : v.val.length < 2 ^ 16 + 5 := by
      have := congrArg List.length hv
      simp only [List.length_map, List.length_append, List.length_take, List.length_ofFn] at this
      omega
    unfold State.merge_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine spec_bind (Field.two_idx_spec _ i hi) fun q0 g0 => ?_
    refine spec_bind (Field.two_idx_spec _ 0#usize (by simp)) fun z g1 => ?_
    refine spec_bind (Field.two_idx_spec _ i hi) fun q1 g0' => ?_
    obtain rfl : q0 = q1 := g0.trans g0'.symm
    refine spec_bind (Field.two_idx_spec _ 1#usize (by simp)) fun y g2 => ?_
    refine spec_bind (fold_si coins i (by omega)) fun g g3 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := fold_max; omega)) fun v1 hv1 => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    dsimp only
    rw [hv1, List.map_append, hv, List.take_add_one, List.getElem?_eq_getElem (by simpa using hi),
      List.getElem_ofFn, List.append_assoc, ← h.old]
    simp only [absMerged, List.map_cons, List.map_nil, Option.toList_some, pairs5, g3, g2, g1, g0]
    rw [← fold_pt toE2 coins.val i.val (by omega)]
    rfl
  · rintro it ⟨v, p⟩ eq ⟨e, hv⟩
    unfold State.merge_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e, by rwa [List.take_of_length_le (by simp)] at hv⟩
  obtain ⟨v, p⟩ := x
  obtain ⟨rfl, hx⟩ := hx
  refine (spec_ok _).2 ⟨rfl, ?_, h.ro, hx.symm, h.pt, h.hv, h.old, h.V⟩
  simp only [St.merge]
  rw [e2, e1, h.claim, dotL_eq_sum_fin _ _ (n := 5) (by simp [hc])]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : vs.val = s.served.values.val := by rw [e0]; exact Array.val_to_slice _
  rw [← h.V i, hv, fold_pt toE2 s.served.values.val i.val (by rw [s.served.values.property]; exact i.2),
    Field.s2_arr_at]
  rfl

@[step] theorem State_close_spec (s : State) (n : Usize) (o : Slice S2) {st : St E2 5} (h : StRel s st)
    (hn : n.val ≤ 30) (ho : o.val.length ≤ 2 ^ n.val) :
    State.close s n o ⦃ samples s' => s'.batched = s.batched ∧
      StRel s' (st.close n.val o.val.length (pt (l2 o.val))) ∧
      absSamples samples.val = (batchOf (K := K) n.val st.mer []).samples ⦄ := by
  unfold State.close State.close_loop
  have hp : 2 ^ n.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hn
  have hp' : 2 ^ n.val ≤ 2 ^ (n.val + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine spec_bind (Field.range_loop _ s.merged.val.length
    (fun j (x : S2 × Vec (S2 × Vec S2)) => toE2 x.1 = st.claim + ((s.merged.val.take j).map fun m =>
      toE2 m.g * above n.val o.val.length (pt (l2 o.val)) (toE2 m.z)).sum ∧
      absSamples x.2.val = (s.merged.val.take j).map fun m => (toE2 m.g, sbList (toE2 m.z) (n.val + 1)))
    (fun x : S2 × Vec (S2 × Vec S2) => toE2 x.1 = st.claim + (s.merged.val.map fun m =>
      toE2 m.g * above n.val o.val.length (pt (l2 o.val)) (toE2 m.z)).sum ∧
      absSamples x.2.val = s.merged.val.map fun m => (toE2 m.g, sbList (toE2 m.z) (n.val + 1)))
    _ _ (by simp) (by simp) ⟨by simp [h.claim], by simp [absSamples, alloc.vec.Vec.with_capacity]⟩ ?_ ?_)
    fun x hx => ?_
  · rintro i it it' ⟨cl, v⟩ hi eq ⟨hc, hv⟩
    dsimp only at hc hv
    have hmx := s.merged.property
    have hvl : v.val.length = i.val := by
      have := congrArg List.length hv
      simp only [absSamples, List.length_map, List.length_take] at this
      omega
    unfold State.close_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi s.merged i (hi)) fun m hm => ?_
    refine spec_bind (fold_vi s.merged i (hi)) fun m1 hm1 => ?_
    refine spec_bind (factors_spec m1.z n (by omega)) fun fs e1 => ?_
    have hfl : fs.val.length = n.val + 1 := by simpa using congrArg List.length e1
    refine spec_bind (over_at_spec o _ (by omega) (by rw [fold_deref]; omega)) fun w e2 => ?_
    step as ⟨y, e3⟩
    step as ⟨cl', e4⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := fold_max; omega)) fun v1 hv1 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [fold_deref, e1, overAt_eq_above _ _ (by simp; omega), List.length_map] at e2
      rw [sum_take_succ _ _ hi, e4, hc, e3, e2, hm, hm1, add_assoc]
      rfl
    · dsimp only
      rw [hv1, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, ← hv, ← hm1]
      simp only [absSamples, List.map_append, List.map_cons, List.map_nil, Option.toList_some, e1, hm, hm1]
  · rintro it ⟨cl, v⟩ eq hx
    unfold State.close_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [List.take_length] using hx⟩
  obtain ⟨cl, v⟩ := x
  refine (spec_ok _).2 ⟨rfl, ⟨?_, h.ro, rfl, h.pt, h.hv, h.old, h.V⟩, ?_⟩
  · simp only [St.close, h.mer, List.map_map, Function.comp_def]
    exact hx.1
  · simp only [batchOf, h.mer, List.map_map, Function.comp_def]
    exact hx.2

@[step] theorem query_values_spec (first : Bool) (l : Level) (f : Fold) (o : Slice S2) (q : Queries)
    (rows : Slice U64) {cols i before : ℕ} {lv : Lv} {cf : List (E2 × E2)} (hl : LvFits cols i before l lv)
    (hi : first = true ↔ i = 0) (hf : FoldRel lv.k f cf) (ho : o.val.length = lv.k)
    (hd : ln q.distinct.val = (ln q.xs.val).toFinset.sort (· ≤ ·)) (hc : q.coins.val.length = q.xs.val.length)
    (hr : rows.val.length = q.distinct.val.length * l.words.val) :
    query_values first l f o q rows ⦃ values qs =>
      l2 values.val = (ln q.xs.val).map (fun x => above (before - lv.k) lv.k (pt (l2 o.val)) (Aggregate.Reader.cm x) +
        ∑ j ∈ Finset.range (2 ^ lv.k), cj lv.k cf (Aggregate.Reader.cm x) j *
          rowAt cols i (((Math.Rows.blocks l.words.val (ln q.distinct.val) (wds rows.val)).lookup x).getD []) j) ∧
      absQueries qs.val = (batchOf (before - lv.k) [] ((l2 q.coins.val).zip ((ln q.xs.val).map Fields.cm))).queries ⦄ := by
  unfold query_values query_values_loop
  obtain ⟨hfr, hfb, rfl⟩ := hf
  obtain ⟨k1, k8, kb, kd, -⟩ := hl.range
  have hn := hl.n
  have hk : lv.k ≤ 2 ^ (before - lv.k + 1) :=
    k8.trans ((by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  generalize hF : (fun x => above (before - lv.k) lv.k (pt (l2 o.val)) (Aggregate.Reader.cm x) +
    ∑ j ∈ Finset.range (2 ^ lv.k), cj lv.k (Math.Opening.pairsOf (l2 f.r.val) (l2 f.beta.val)) (Aggregate.Reader.cm x) j *
      rowAt cols i (((Math.Rows.blocks l.words.val (ln q.distinct.val) (wds rows.val)).lookup x).getD []) j) = F
  simp only [batchOf]
  generalize hZ : (l2 q.coins.val).zip ((ln q.xs.val).map Fields.cm) = Z
  have hZl : Z.length = q.xs.val.length := by rw [← hZ]; simp [hc]
  refine Field.range_loop _ q.xs.val.length
    (fun j (x : Vec S2 × Vec (S2 × Vec U64)) => l2 x.1.val = ((ln q.xs.val).take j).map F ∧
      absQueries x.2.val = (Z.take j).map fun e => (e.1, sbList e.2 (before - lv.k + 1)))
    _ _ _ (by simp) (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], by simp [absQueries, alloc.vec.Vec.with_capacity]⟩
    ?_ ?_
  · rintro h it it' ⟨vs, qs⟩ hh eq ⟨hv, hq⟩
    dsimp only at hv hq
    have hmx := q.xs.property
    have hvl : vs.val.length = h.val := by
      have := congrArg List.length hv
      simp only [List.length_map, List.length_take] at this
      omega
    have hql : qs.val.length = h.val := by
      have := congrArg List.length hq
      simp only [absQueries, List.length_map, List.length_take] at this
      omega
    unfold query_values_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (fold_vi q.xs h (hh)) fun x hx => ?_
    refine spec_bind (row_factors_spec x l.n (by omega)) fun a ea => ?_
    have hal : a.val.length = before - lv.k + 1 := by simpa [hn] using congrArg List.length ea
    refine spec_bind (fold_vi q.xs h (hh)) fun x' hx' => ?_
    obtain rfl : x' = x := hx'.trans hx.symm
    have hm : x'.val ∈ ln q.distinct.val := by
      rw [hd, mem_sorted]
      exact List.mem_map_of_mem (hx ▸ List.getElem_mem hh)
    refine spec_bind (place_spec _ x' (by rw [fold_deref, hd]; exact sorted_rising _) (by rwa [fold_deref])) fun j ⟨j1, j2⟩ => ?_
    rw [fold_deref] at j1 j2
    have hb : j.val * l.words.val + l.words.val ≤ rows.val.length := by
      rw [hr, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j1
    have hrm : rows.val.length ≤ Usize.max := rows.property
    refine spec_bind (Usize.mul_spec (x := j) (y := l.words) (by omega)) fun fr e1 => ?_
    refine spec_bind (Usize.add_spec (x := fr) (y := l.words) (by omega)) fun up e2 => ?_
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨fr, up⟩ rows
      (by show fr.val ≤ up.val; omega) (by show up.val ≤ rows.val.length; omega)) fun s1 ⟨e3, e4⟩ => ?_
    have e4 : s1.val.length = l.words.val := by
      have : s1.val.length = up.val - fr.val := e4
      omega
    have e3 : wds s1.val = ((wds rows.val).drop (j.val * l.words.val)).take l.words.val := by
      rw [e3, e2, e1]; simp [wds, List.slice, List.map_take, List.map_drop]
    refine spec_bind (row_elements_spec s1 first) fun row e5 => ?_
    have e5 := e5 cols i hi (fun h0 => by rw [e4, hl.words, if_pos h0])
      (fun h0 => by rw [e4, hl.words, if_neg h0]; exact Dvd.intro _ rfl)
    refine spec_bind (fold_vi a 0#usize (by show 0 < _; omega)) fun z e6 => ?_
    refine spec_bind (Fold_of_spec f z row (hfr.trans hfb.symm) (by omega)) fun s2 e7 => ?_
    refine spec_bind (over_spec o _ (by omega) ((lowBits_le _).2.trans (by rw [fold_deref]; omega))
      (by rw [fold_deref]; omega)) fun s4 e8 => ?_
    step as ⟨s5, e9⟩
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := fold_max; omega)) fun v1 hv1 => ?_
    refine spec_bind (fold_vi q.coins h (by omega)) fun g eg => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := fold_max; omega)) fun q1 hq1 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      have hval : toE2 s5 = F x'.val := by
        have := queryValue_eq (r := l2 f.r.val) (β := l2 f.beta.val) (o := l2 o.val) (k := lv.k)
          (n := before - lv.k) (by simpa using hfr) (by simpa using hfb) (by simpa using ho) hk (Fields.cm x'.val)
          (l2 row.val)
        have e6 : Math.Field.pt (lk a.val) 0 = toK z := by rw [fold_pt toK a.val 0 (by omega), e6]; rfl
        rw [fold_deref] at e8
        rw [queryValue, ← hn, ← ea, e6, ← e7, ← e8, ← e9, hn] at this
        rw [this, ← hF]
        dsimp only
        rw [lookup_blocks _ _ hm, Option.getD_some, ← j2, ← e3, ← e5]
        rfl
      rw [hv1, List.take_add_one, List.getElem?_eq_getElem (by simpa using hh), List.map_append, ← hv,
        List.getElem_map, ← hx]
      simp only [l2, List.map_append, List.map_cons, List.map_nil, Option.toList_some, hval]
    · dsimp only
      rw [hq1, List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_append, ← hq]
      subst hZ
      simp only [absQueries, List.map_append, List.map_cons, List.map_nil, Option.toList_some, List.getElem_zip,
        List.getElem_map, ea, hn, eg, hx]
  · rintro it ⟨vs, qs⟩ eq ⟨hv, hq⟩
    unfold query_values_loop.body
    dsimp only; rw [eq]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at hv
    rw [List.take_of_length_le hZl.le] at hq
    exact ⟨hv, hq⟩

end Refine.Aggregate.Opening
