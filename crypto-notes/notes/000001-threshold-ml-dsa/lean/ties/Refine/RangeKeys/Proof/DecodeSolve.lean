import Refine.RangeKeys.Proof.DecodeLoops
/-! # Sums, marks and elimination in decode.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow Refine.Mldsa

theorem inner_cut (a b : Vals) (s n : ℕ) (h : s + n ≤ a.length) (h' : a.length ≤ b.length) :
    inner (cut a s n) (cut b s n) = ∑ k ∈ Finset.range n, a[s + k]! * b[s + k]! := by
  rw [Spec.inner, cut_length, min_eq_left (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [getElem!_pos (cut a s n) k (by simp; omega), getElem!_pos (cut b s n) k (by simp; omega),
    getElem!_pos a _ (by omega), getElem!_pos b _ (by omega)]
  simp [cut]

@[step] theorem fold_spec (row w : Slice U32) (hr : Red row.val) (hw : Red w.val) (hl : row.val.length ≤ w.val.length) :
    decode.fold row w ⦃ r => r.val < q ∧ (r.val : Fq) = inner (fq row.val) (fq w.val) ⦄ := by
  unfold decode.fold decode.fold_loop
  refine loop.spec_decr_nat (fun s : U32 × Usize => row.val.length - s.2.val) (fun s => s.2.val ≤ row.val.length ∧
    s.1.val < q ∧ (s.1.val : Fq) = ∑ k ∈ Finset.range s.2.val, (fq row.val)[k]! * (fq w.val)[k]!) _ _ _ ?_
    ⟨by simp, by decide, by simp⟩
  rintro ⟨t, a⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold decode.fold_loop.body
  dsimp only
  split
  · rename_i c
    have c' : a.val < row.val.length := by scalar_tac
    step as ⟨n, hn⟩
    have he : (if n > 1024#usize then a + 1024#usize else ok row.len) ⦃ (e : Usize) =>
        a.val < e.val ∧ e.val ≤ row.val.length ∧ e.val - a.val ≤ 1024 ⦄ := by
      split
      · step as ⟨e, he⟩
        scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    apply spec_bind he
    rintro e ⟨e1, e2, e3⟩
    step as ⟨s, hs, _⟩
    step as ⟨s', hs', _⟩
    rw [slice_eq_cut] at hs hs'
    apply spec_bind (inner_spec s s' (hs ▸ hr.cut _ _) (hs' ▸ hw.cut _ _) (by rw [hs, hs']; simp; omega)
      (by rw [hs]; simp; omega))
    rintro u ⟨u0, u1⟩
    step with add_spec as ⟨v, v0, v1⟩
    refine ⟨e2, v0, ?_, by omega⟩
    rw [hs, hs', fq_cut, fq_cut, inner_cut _ _ _ _ (by simp; omega) (by simpa using hl)] at u1
    rw [show e.val = a.val + (e.val - a.val) by omega, Finset.sum_range_add, ← h3, ← u1]
    exact v1
  · rename_i c
    have c' : a.val = row.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨h2, by rw [h3, c', Spec.inner, fq_length]⟩

@[step] theorem left_out_spec (x : Slice U32) (kept : Slice Usize) (hx : ∀ p ∈ x.val, p.val < 256)
    (hk : ∀ k ∈ kept.val, k.val < x.val.length) : decode.left_out x kept ⦃ r =>
      nats r.val = pick (nats x.val) ((List.range x.val.length).filter (· ∉ nats kept.val)) ⦄ := by
  unfold decode.left_out decode.left_out_loop0 decode.left_out_loop1
  step as ⟨m0, h0⟩
  have hm : loop (fun (p : Span × alloc.vec.Vec Bool) => decode.left_out_loop0.body kept p.1 p.2) (⟨0#usize, kept.len⟩, m0)
      ⦃ m => m.val.length = x.val.length ∧ ∀ j < x.val.length, (m.val[j]! = true ↔ j ∈ nats kept.val) ⦄ := by
    refine index_loop _ (fun k (m : alloc.vec.Vec Bool) => m.val.length = x.val.length ∧
      ∀ j < x.val.length, (m.val[j]! = true ↔ j ∈ (nats kept.val).take k)) _ _ _ _ (by simp)
      ⟨by simp [h0], fun j hj => by simp [h0, hj]⟩ ?_ ?_
    · rintro i it it' m hi e ⟨m1, m2⟩
      unfold decode.left_out_loop0.body
      simp only [e, bind_tc_ok]
      have hi' : i.val < kept.val.length := by simpa using hi
      step as ⟨k, hk'⟩
      have : k.val < x.val.length := hk k (hk' ▸ List.getElem_mem _)
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, m1], fun j hj => ?_⟩
      rw [List.take_add_one, List.mem_append, ← m2 j hj, hb, List.getElem?_eq_getElem (by simpa using hi')]
      have : (nats kept.val)[i.val]'(by simpa using hi') = k.val := by simp [nats, hk']
      rw [this]
      by_cases c : j = k.val
      · simp [*]
      · simp [c, List.getElem?_set_ne (Ne.symm c)]
    · rintro it it' m e h
      unfold decode.left_out_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨m, rfl, by simpa [List.take_of_length_le] using h⟩
  apply spec_bind hm
  rintro m ⟨m1, m2⟩
  refine spec_mono (filter_loop _ (·.val) (· ∉ nats kept.val) (fun j => (nats x.val)[j]!) x.len ?_ ?_) ?_
  · intro i it it' o hi e hl
    unfold decode.left_out_loop1.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < x.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by scalar_tac
    step as ⟨b, hb⟩
    have hb' : b = true ↔ i.val ∈ nats kept.val := by rw [← m2 _ hi', hb, getElem!_pos m.val i.val (by omega)]
    split
    · rename_i c
      exact (spec_ok _).2 ⟨o, rfl, .inr ⟨by simpa using hb'.1 c, rfl⟩⟩
    · rename_i c
      step as ⟨p, hp⟩
      have : p.val < 256 := hx p (hp ▸ List.getElem_mem _)
      step as ⟨u, hu⟩
      step as ⟨o', ho'⟩
      refine ⟨o', rfl, .inl ⟨by simpa using fun h => c (hb'.2 h), u, ho', ?_⟩⟩
      rw [nats_get, getElem!_pos x.val i.val hi', ← hp, hu]
      scalar_tac
  · intro it it' o e
    unfold decode.left_out_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r h
    simpa only [nats_map, Slice.len_val, pick] using h

theorem rowsOf_get (l : List (alloc.vec.Vec U32)) (i : ℕ) : (rowsOf l)[i]! = fq (l[i]!).val := by
  by_cases h : i < l.length
  · simp [rowsOf, h]
  · simp [rowsOf, h]; rfl
@[simp] theorem rowsOf_length (l : List (alloc.vec.Vec U32)) : (rowsOf l).length = l.length := by simp [rowsOf]
theorem AllRed.get {l : List (alloc.vec.Vec U32)} (h : AllRed l) (i : ℕ) : Red (l[i]!).val := by
  by_cases c : i < l.length
  · simpa [c] using h _ (List.getElem_mem c)
  · simp only [getElem!_neg l i c]; exact Red.nil
theorem clone32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
/-- All rows have n values below q. -/
def Rows (n : ℕ) (l : List (alloc.vec.Vec U32)) : Prop := ∀ v ∈ l, Red v.val ∧ v.val.length = n
theorem Rows.set {n l} (h : Rows n l) (i : ℕ) {v : alloc.vec.Vec U32} (hv : Red v.val ∧ v.val.length = n) :
    Rows n (l.set i v) := fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h y) (· ▸ hv)

@[step] theorem pivot_row_spec (rows : Slice (alloc.vec.Vec U32)) (top col : Usize) (n : ℕ) (hr : Rows n rows.val)
    (hc : col.val < n) (ht : top.val ≤ rows.val.length) :
    decode.pivot_row rows top col ⦃ r => r.val = (pivotRow (rowsOf rows.val) top.val col.val).getD rows.val.length ⦄ := by
  unfold decode.pivot_row decode.pivot_row_loop
  let p : ℕ → Bool := fun r => top.val ≤ r ∧ ((rowsOf rows.val)[r]!)[col.val]! ≠ 0
  refine index_loop _ (fun k (r : Usize) => top.val ≤ k ∧ r.val = ((List.range k).find? p).getD rows.val.length)
    _ _ _ _ (by simpa using ht) ⟨le_rfl, ?_⟩ ?_ ?_
  · rw [List.find?_eq_none.2 fun x hx => by simp [p] at hx ⊢; omega]; simp
  · rintro i it it' r hi e ⟨h1, h2⟩
    unfold decode.pivot_row_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < rows.val.length := by simpa using hi
    rw [List.range_succ, List.find?_append]
    show WP.spec (if r = rows.len then _ else _) _
    cases hf : (List.range i.val).find? p with
    | some j =>
      have hj : j < i.val := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      rw [hf] at h2
      rw [if_neg (by simp at h2; scalar_tac)]
      exact (spec_ok _).2 ⟨r, rfl, by omega, by simpa using h2⟩
    | none =>
      rw [hf] at h2
      rw [if_pos (by simp at h2; scalar_tac)]
      step as ⟨v, hv⟩
      obtain ⟨v0, v1⟩ := hr v (hv ▸ List.getElem_mem _)
      step as ⟨a, ha⟩
      have ha' : ((rowsOf rows.val)[i.val]!)[col.val]! = (a.val : Fq) := by
        rw [rowsOf_get, fq_get, getElem!_pos rows.val i.val hi', ← hv, getElem!_pos v.val col.val (by omega), ha]
      have z : (a.val : Fq) = 0 ↔ a.val = 0 := by
        simpa using cast_inj (v0 a (ha ▸ List.getElem_mem _)) (y := 0) (by decide)
      have hp : p i.val = decide (a.val ≠ 0) := by simp only [p, ha', h1, true_and, ne_eq, z]
      split
      · rename_i c
        exact (spec_ok _).2 ⟨i, rfl, by omega, by simp at c; simp [hp, c]⟩
      · rename_i c
        exact (spec_ok _).2 ⟨r, rfl, by omega, by simp at c; simpa [hp, c] using h2⟩
  · rintro it it' r e ⟨h1, h2⟩
    unfold decode.pivot_row_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by simpa only [pivotRow, rowsOf_length, Slice.len_val] using h2⟩

theorem rowsOf_set (l : List (alloc.vec.Vec U32)) (i : ℕ) (v : alloc.vec.Vec U32) :
    rowsOf (l.set i v) = (rowsOf l).set i (fq v.val) := by simp [rowsOf, List.map_set]

theorem eliminate_loop_spec (rows : Slice (alloc.vec.Vec U32)) (col : Usize) (pivot : alloc.vec.Vec U32) (n : ℕ)
    (hr : Rows n rows.val) (hp : Red pivot.val) (hl : pivot.val.length = n) (hc : col.val < n) :
    decode.eliminate_loop ⟨0#usize, rows.len⟩ rows col pivot ⦃ r => Rows n r.val ∧ rowsOf r.val =
      (rowsOf rows.val).map fun row => List.zipWith (fun a p => a - row[col.val]! * p) row (fq pivot.val) ⦄ := by
  unfold decode.eliminate_loop
  let c : Vals → Vals := fun row => List.zipWith (fun a p => a - row[col.val]! * p) row (fq pivot.val)
  refine index_loop _ (fun k (s : Slice (alloc.vec.Vec U32)) => Rows n s.val ∧ s.val.length = rows.val.length ∧
    ∀ j < rows.val.length, (rowsOf s.val)[j]! = if j < k then c (rowsOf rows.val)[j]! else (rowsOf rows.val)[j]!)
    _ _ _ _ (by simp) ⟨hr, rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2, h3⟩
    unfold decode.eliminate_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < rows.val.length := by simpa using hi
    step as ⟨v, hv⟩
    obtain ⟨v0, v1⟩ := h1 v (hv ▸ List.getElem_mem _)
    apply spec_bind (cleared_spec _ _ col (by simpa using v0) (by simpa using hp) (by simp; omega) (by simp; omega))
    rintro u ⟨u0, u1⟩
    simp only [deref_val] at u1
    have lu : u.val.length = n := by simpa [v1, hl] using congrArg List.length u1
    step as ⟨w, back, hw, hb⟩
    have : i.val < (back w).length := by simp [hb]; omega
    step as ⟨s', hs'⟩
    have e' : s'.val = s.val.set i.val u := by simp [hs', hb]
    refine ⟨_, rfl, e' ▸ h1.set _ ⟨u0, lu⟩, by simp [e', h2], fun j hj => ?_⟩
    have hv' : fq v.val = (rowsOf rows.val)[i.val]! := by
      have := h3 _ hi'
      rwa [if_neg (by omega), rowsOf_get, getElem!_pos s.val i.val (by omega), ← hv] at this
    rw [e', rowsOf_set]
    by_cases d : j = i.val
    · subst d
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (by omega), u1, hv']
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d), ← List.getElem!_eq_getElem?_getD, h3 j hj]
      exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨h1, h2, h3⟩
    unfold decode.eliminate_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, h1, ?_⟩
    rw [map_eq_range, ← List.map_id (rowsOf s.val), map_eq_range, rowsOf_length, rowsOf_length, h2]
    exact List.map_congr_left fun j hj => by
      rw [id, h3 j (List.mem_range.1 hj), if_pos (by simpa using hj)]

@[step] theorem eliminate_spec (rows : Slice (alloc.vec.Vec U32)) (top r col : Usize) (n : ℕ) (hr : Rows n rows.val)
    (hc : col.val < n) (ht : top.val < rows.val.length) (hf : r.val < rows.val.length) :
    decode.eliminate rows top r col ⦃ s => Rows n s.val ∧ s.val.length = rows.val.length ∧
      rowsOf s.val = eliminate (rowsOf rows.val) top.val r.val col.val ⦄ := by
  unfold decode.eliminate
  step as ⟨v, hv⟩
  step as ⟨v', hv'⟩
  obtain rfl : v' = v := hv'.trans hv.symm
  obtain ⟨v0, v1⟩ := hr v' (hv ▸ List.getElem_mem _)
  step as ⟨a, ha⟩
  apply spec_bind (inverse_spec a (v0 a (ha ▸ List.getElem_mem _)))
  rintro b ⟨b0, b1⟩
  apply spec_bind (scaled_spec _ b (by simpa using v0) b0)
  rintro p ⟨p0, p1⟩
  simp only [deref_val] at p1
  have lp : p.val.length = n := by simpa [v1] using congrArg List.length p1
  step as ⟨t, ht'⟩
  rw [clone32]
  simp only [bind_tc_ok]
  step as ⟨w, back, hw, hb⟩
  have : r.val < (back w).length := by simp [hb]; omega
  step as ⟨s2, h2⟩
  have e2 : s2.val = rows.val.set r.val t := by simp [h2, hb]
  apply spec_bind (eliminate_loop_spec s2 col p n (e2 ▸ hr.set _ (hr t (ht' ▸ List.getElem_mem _))) p0 lp hc)
  rintro s3 ⟨r3, e3⟩
  have l3 : s3.val.length = rows.val.length := by simpa [e2] using congrArg List.length e3
  step as ⟨w', back', hw', hb'⟩
  have : top.val < (back' w').length := by simp [hb']; omega
  step as ⟨s4, h4⟩
  have e4 : s4.val = s3.val.set top.val p := by simp [h4, hb']
  refine ⟨e4 ▸ r3.set _ ⟨p0, lp⟩, by simp [e4, l3], ?_⟩
  have hp : fq p.val = (rowsOf rows.val)[r.val]!.map (· * (((rowsOf rows.val)[r.val]!)[col.val]!)⁻¹) := by
    rw [rowsOf_get, fq_get, getElem!_pos rows.val r.val hf, ← hv, getElem!_pos v'.val col.val (by omega), ← ha, ← b1, p1]
  rw [e4, rowsOf_set, e3, e2, rowsOf_set, eliminate, ← hp, rowsOf_get rows.val top.val, getElem!_pos rows.val top.val ht, ht']

theorem pivotRow_some {rows : List Vals} {top col r : ℕ} (h : pivotRow rows top col = some r) :
    top ≤ r ∧ r < rows.length ∧ (rows[r]!)[col]! ≠ 0 := by
  have h1 := List.find?_some h
  have h2 := List.mem_range.1 (List.mem_of_find?_eq_some h)
  simp only [decide_eq_true_eq] at h1
  exact ⟨h1.1, h2, h1.2⟩

theorem solve_loop0_spec (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (m : Usize) (hr : Rows (m.val + 1) rows.val) :
    decode.solve_loop0 ⟨0#usize, m⟩ rows (alloc.vec.Vec.new Usize) ⦃ s pv =>
      (rowsOf s.val, nats pv.val) = reduced (rowsOf rows.val) m.val ∧ Rows (m.val + 1) s.val ∧
      pv.val.length ≤ s.val.length ∧ (nats pv.val).Pairwise (· < ·) ∧ ∀ c ∈ nats pv.val, c < m.val ⦄ := by
  unfold decode.solve_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec Usize) =>
    (rowsOf x.1.val, nats x.2.val) = reduced (rowsOf rows.val) k ∧ Rows (m.val + 1) x.1.val ∧
      x.2.val.length ≤ x.1.val.length ∧ (nats x.2.val).Pairwise (· < ·) ∧ ∀ c ∈ nats x.2.val, c < k) _ _ _ _ (by simp)
    ⟨rfl, hr, by simp, by simp [nats], by simp [nats]⟩ ?_ ?_
  · rintro i it it' ⟨s, pv⟩ hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    unfold decode.solve_loop0.body
    simp only [e, bind_tc_ok]
    apply spec_bind (pivot_row_spec _ _ i (m.val + 1) (by simpa using h2) (by omega) (by simpa using h3))
    intro r hr'
    simp only [deref_val, vec_len_val] at hr'
    rw [reduced, ← h1]
    dsimp only
    rw [nats_length]
    cases hp : pivotRow (rowsOf s.val) pv.val.length i.val with
    | none =>
      rw [hp] at hr'
      rw [if_neg (by simp at hr'; scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h2, h3, h4, fun c hc => (h5 c hc).trans (by omega)⟩
    | some j =>
      obtain ⟨p1, p2, -⟩ := pivotRow_some hp
      rw [hp] at hr'
      simp only [Option.getD_some, rowsOf_length] at hr' p2
      rw [if_pos (by scalar_tac)]
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      have sv : s.slice.val = s.val := rfl
      apply spec_bind (eliminate_spec _ _ r i (m.val + 1) h2 (by omega) (by simp [sv]; omega) (by rw [sv]; omega))
      rintro s' ⟨e1, e2, e3⟩
      have : pv.val.length < Usize.max := by scalar_tac
      step as ⟨pv', hpv⟩
      rw [sv] at e2 e3
      refine ⟨(⟨s'⟩, pv'), rfl, by simpa [hr'] using e3, by simp [hpv, nats], e1, by simp [hpv, e2]; omega, ?_, ?_⟩
      · rw [hpv, nats_append, List.pairwise_append]
        exact ⟨h4, by simp [nats], fun a ha b hb => by simp [nats] at hb; exact hb ▸ h5 a ha⟩
      · intro c hc
        rw [hpv, nats_append, List.mem_append] at hc
        rcases hc with hc | hc
        · exact (h5 c hc).trans (by omega)
        · simp [nats] at hc; omega
  · rintro it it' ⟨s, pv⟩ e h
    unfold decode.solve_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem solve_core (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (m : Usize) (hr : Rows (m.val + 1) rows.val) :
    decode.solve rows m ⦃ r => Red r.val ∧ fq r.val = solve (rowsOf rows.val) m.val ⦄ := by
  unfold decode.solve
  apply spec_bind (solve_loop0_spec rows m hr)
  rintro ⟨s, pv⟩ ⟨h1, h2, h3, h4, h5⟩
  step as ⟨z, hz⟩
  unfold decode.solve_loop1
  have nd : (nats pv.val).Nodup := h4.imp Nat.ne_of_lt
  refine index_loop _ (fun k (u : alloc.vec.Vec U32) => Red u.val ∧ u.val.length = m.val ∧ ∀ c < m.val, (fq u.val)[c]! =
    if c ∈ (nats pv.val).take k then ((rowsOf s.val)[(nats pv.val).idxOf c]!)[m.val]! else 0) _ _ _ _ (by simp)
    ⟨by simp [hz, Red], by simp [hz], fun c hc => by simp [hz, fq, hc]⟩ ?_ ?_
  · rintro i it it' u hi e ⟨u0, u1, u2⟩
    unfold decode.solve_loop1.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < pv.val.length := by simpa using hi
    step as ⟨v, hv⟩
    obtain ⟨v0, v1⟩ := h2 v (hv ▸ List.getElem_mem _)
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    have ek : (nats pv.val)[i.val]'(by simpa using hi') = k.val := by simp [nats, hk]
    have : k.val < m.val := h5 _ (ek ▸ List.getElem_mem _)
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simpa [hb] using u0.set _ (v0 a (ha ▸ List.getElem_mem _)), by simp [hb, u1], fun c hc => ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi'), ek]
    by_cases d : c = k.val
    · subst d
      rw [if_pos (by simp), ← ek, nd.idxOf_getElem, rowsOf_get, getElem!_pos s.val i.val (by omega), ← hv, fq_get, fq_get,
        getElem!_pos v.val m.val (by omega), ← ha, ek]
      simp [hb, u1, this]
    · have := u2 c hc
      rw [fq_get] at this ⊢
      simp only [Option.toList_some, List.mem_append, List.mem_singleton, d, or_false, ← this]
      simp [hb, List.getElem?_set_ne (Ne.symm d)]
  · rintro it it' u e ⟨u0, u1, u2⟩
    unfold decode.solve_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, u0, ?_⟩
    rw [solve, ← h1, ← List.map_id (fq u.val), map_eq_range, fq_length, u1]
    exact List.map_congr_left fun c hc => by
      rw [id, u2 c (List.mem_range.1 hc), List.take_of_length_le (by simp)]

end Refine.RangeKeys
