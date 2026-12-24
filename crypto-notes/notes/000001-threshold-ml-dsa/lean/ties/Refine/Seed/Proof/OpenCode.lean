import Refine.Seed.Statement.Open
import Refine.Seed.Proof.Vectors
import Refine.Seed.Proof.Pack
import Refine.Seed.Proof.Decodable

/-! # The decoder and the openings on the code -/

namespace Refine.Seed.Proof.Open

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve Refine.Seed Rust Finset

/-! ## Words and values -/

theorem fv_val {x : U16} (h : x.val < 3329) : (fv x).val = x.val := by
  rw [fv, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem fv_inj {x y : U16} (hx : x.val < 3329) (hy : y.val < 3329) : fv x = fv y ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq (by rw [← fv_val hx, h, fv_val hy]), fun h => h ▸ rfl⟩

theorem holds {r : List U16} {l : List F} : nats r = residues l ↔ Reduced r ∧ fvs r = l := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, ?_⟩
    · have : x.val ∈ residues l := h ▸ List.mem_map_of_mem hx
      obtain ⟨y, -, hy⟩ := List.mem_map.1 this
      exact hy ▸ ZMod.val_lt y
    · have := congrArg (List.map fun n : ℕ => (n : F)) h
      simp [nats, residues, List.map_map, Function.comp_def] at this
      exact this
  · rintro ⟨h, rfl⟩
    simp only [nats, residues, fvs, List.map_map]
    exact List.map_congr_left fun x hx => (fv_val (h x hx)).symm

theorem fvs_length (l : List U16) : (fvs l).length = l.length := List.length_map _

theorem fvs_getD (l : List U16) (c : ℕ) : (fvs l).getD c 0 = fv l[c]! := by
  by_cases h : c < l.length
  · simp [fvs, List.getD_eq_getElem?_getD, h]
  · rw [getElem!_neg l c h, List.getD_eq_default _ _ (by simpa [fvs] using h)]; rfl

theorem holds_of (r : List U16) (l : List F) (hl : r.length = l.length)
    (h : ∀ j < r.length, r[j]!.val < 3329 ∧ fv r[j]! = l.getD j 0) : nats r = residues l :=
  holds.2 ⟨reduced_of _ fun j hj => (h j hj).1, fvs_eq _ _ hl fun j hj => by
    rw [(h j hj).2, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl⟩

theorem holds_length {r : List U16} {l : List F} (h : nats r = residues l) : r.length = l.length := by
  simpa [nats, residues] using congrArg List.length h

theorem row_getD (m : List (alloc.vec.Vec U16)) (i : ℕ) (h : i < m.length) : (rowVals m).getD i [] = fvs m[i]!.val := by
  simp [rowVals, List.getD_eq_getElem?_getD, h]

theorem cell_eq (m : List (alloc.vec.Vec U16)) (i c : ℕ) (h : i < m.length) : cell (rowVals m) i c = fv m[i]!.val[c]! := by
  rw [cell, row_getD m i h, fvs_getD]

theorem mapIdx_getD {α β : Type} (l : List α) (f : ℕ → α → β) (j : ℕ) (a : α) (b : β) (h : j < l.length) :
    (l.mapIdx f).getD j b = f j (l.getD j a) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem mem_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h

/-! ## Loops -/

/-- A loop on a..b that writes place i at turn i, and reads it as it stood at the start. -/
theorem write_loop {σ T : Type} [Inhabited T] (val : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (P : ℕ → T → Prop) (s : σ) (a b : Usize) (hb : b.val ≤ (val s).length)
    (hs : ∀ (i : Usize) it it' (x : σ), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      (val x).length = (val s).length → (val x)[i.val]! = (val s)[i.val]! →
      body (it, x) ⦃ r => ∃ v x', P i.val v ∧ r = cont (it', x') ∧ val x' = (val x).set i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (val r).length = (val s).length ∧ (∀ j, a.val ≤ j → j < b.val → P j (val r)[j]!) ∧
      ∀ j, j < a.val ∨ b.val ≤ j → (val r)[j]! = (val s)[j]! ⦄ := by
  refine span_loop stepsSize body (fun k x => (val x).length = (val s).length ∧ (∀ j, a.val ≤ j → j < k → P j (val x)[j]!) ∧
    ∀ j, j < a.val ∨ k ≤ j → (val x)[j]! = (val s)[j]!) _ a b s ⟨rfl, fun j h h' => by omega, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x ha hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x ha hi e h0 (h2 _ (.inr le_rfl))) ?_
    rintro _ ⟨v, x', hv, rfl, hx⟩
    have hl : i.val < (val x).length := by omega
    refine .inl ⟨_, rfl, by rw [hx, List.length_set, h0], fun j hj hj' => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [hx, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j hj (by omega)
        simpa [hx, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [hx, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, h2⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, fun j hj hj' => h1 j hj (by omega), fun j hj => h2 j (by omega)⟩

/-- A loop on 0..n that pushes one item at each turn. -/
theorem push_loop {T β : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (φ : T → β) (g : ℕ → β) (n : Usize) (s : alloc.vec.Vec T) (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = i.val →
      body (it, x) ⦃ r => ∃ v x', φ v = g i.val ∧ r = cont (it', x') ∧ x'.val = x.val ++ [v] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.map φ = (List.range n.val).map g ⦄ := by
  refine index_loop body (fun k x => x.val.map φ = (List.range k).map g) _ _ _ s (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e (by simpa using congrArg List.length h)) ?_
    rintro _ ⟨v, x', hv, rfl, hx⟩
    exact ⟨_, rfl, by rw [hx, List.map_append, h, List.range_succ, List.map_append, List.map_singleton, hv]; rfl⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', h⟩

/-- A loop on a..b that stops at the first place that passes a test. -/
theorem find_loop (body : Span → Result (ControlFlow Span (Option Usize))) (p : ℕ → Bool) (a b : Usize)
    (hs : ∀ (i : Usize) it it', a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') →
      body it ⦃ r => r = if p i.val then done (some i) else cont it' ⦄)
    (hd : ∀ it it', nextOf it = ok (none, it') → body it ⦃ r => r = done none ⦄) :
    loop body ⟨a, b⟩ ⦃ r => r.map (·.val) = (List.range' a.val (b.val - a.val)).find? p ⦄ := by
  refine span_scan stepsSize body (fun k => ∀ j, a.val ≤ j → j < k → p j = false) _ a b (fun j h h' => by omega) ?_ ?_
  · intro i it it' ha hi e h
    refine spec_mono (hs i it it' ha hi e) ?_
    rintro _ rfl
    split
    · refine .inr ⟨_, rfl, ?_⟩
      symm
      rw [Option.map_some, List.find?_range'_eq_some]
      exact ⟨‹_›, by simp only [List.mem_range'_1]; omega, fun j h1 h2 => by simp [h j h1 h2]⟩
    · refine .inl ⟨rfl, fun j h1 h2 => ?_⟩
      by_cases c : j = i.val
      · subst c; simpa using ‹¬ p i.val = true›
      · exact h j h1 (by omega)
  · intro it it' e h
    refine spec_mono (hd it it' e) ?_
    rintro _ rfl
    refine ⟨_, rfl, ?_⟩
    symm
    rw [Option.map_none, List.find?_range'_eq_none]
    exact fun j h1 h2 => by simp [h j h1 (by omega)]

/-! ## The steps of elimination -/

@[step] theorem points_spec (xs : Slice U16) (act : Slice Usize) (h : Places act.val xs.val) :
    decode.points xs act ⦃ r => r.val = act.val.map fun i => xs.val[i.val]! ⦄ := by
  unfold decode.points decode.points_loop
  refine spec_mono (push_loop _ id (fun k => xs.val[act.val[k]!.val]!) act.len _ (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) ?_
  · intro i it it' x hi e hx
    unfold decode.points_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < act.length := by simpa using hi
    have := h.1
    step as ⟨a, ha⟩
    have ea : a = act.val[i.val]! := by rw [ha]; simp_lists
    have : a.val < xs.length := ea ▸ h.2 _ (mem_at hi')
    step as ⟨b, hb⟩
    step as ⟨y, hy⟩
    exact ⟨b, y, by rw [hb, ← ea]; simp_lists, rfl, hy⟩
  · intro it it' x e
    unfold decode.points_loop.body
    simp only [e, bind_tc_ok]
    step*
  · intro r hr
    rw [List.map_id] at hr
    rw [hr]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have : j < act.val.length := by simpa using h2
    simp [this]

@[step] theorem first_difference_spec (a b : Slice U16) (h : a.length ≤ b.length) : decode.first_difference a b ⦃ r =>
    r.map (·.val) = (List.range a.length).find? fun i => a.val[i]! ≠ b.val[i]! ⦄ := by
  unfold decode.first_difference decode.first_difference_loop
  refine spec_mono (find_loop _ (fun i => a.val[i]! ≠ b.val[i]!) _ _ ?_ ?_) fun r hr => by
    simpa [List.range_eq_range'] using hr
  · intro i it it' _ hi e
    unfold decode.first_difference_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < a.length := by simpa using hi
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have eu : u = a.val[i.val]! := by rw [hu]; simp_lists
    have ev : v = b.val[i.val]! := by rw [hv]; simp_lists
    rw [← eu, ← ev]
    by_cases c : u = v <;> simp [c]
  · intro it it' e
    unfold decode.first_difference_loop.body
    simp only [e, bind_tc_ok]
    step*

@[step] theorem pivot_spec (m : Slice (alloc.vec.Vec U16)) (r c : Usize) (h : ∀ v ∈ m.val, c.val < v.length ∧ Reduced v.val) :
    decode.pivot m r c ⦃ o => o.map (·.val) = pivotAt (rowVals m.val) r.val c.val ⦄ := by
  unfold decode.pivot decode.pivot_loop
  refine spec_mono (find_loop _ (fun i => cell (rowVals m.val) i c.val ≠ 0) _ _ ?_ ?_) fun r hr => by
    simpa [pivotAt, rowVals] using hr
  · intro i it it' _ hi e
    unfold decode.pivot_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < m.length := by simpa using hi
    step as ⟨v, hv⟩
    have ev : v = m.val[i.val]! := by rw [hv]; simp_lists
    obtain ⟨h1, h2⟩ := h v (ev ▸ mem_at hi')
    step as ⟨u, hu⟩
    have eu : u = v.val[c.val]! := by rw [hu]; simp_lists
    have : cell (rowVals m.val) i.val c.val = 0 ↔ u = 0#u16 := by
      rw [cell_eq _ _ _ hi', ← ev, ← eu]
      exact fv_inj (y := 0#u16) (eu ▸ Reduced.at h2 _) (by decide)
    by_cases k : u = 0#u16 <;> simp [k, this]
  · intro it it' e
    unfold decode.pivot_loop.body
    simp only [e, bind_tc_ok]
    step*

@[step] theorem scale_spec (row : Slice U16) (a : U16) (c : Usize) (h : Reduced row.val) :
    decode.scale row a c ⦃ r => nats r.val = residues (scaleFrom (fvs row.val) (fv a) c.val) ⦄ := by
  unfold decode.scale decode.scale_loop
  refine spec_mono (write_loop Slice.val _ (fun j v => v.val < 3329 ∧ fv v = fv row.val[j]! * fv a) row c row.len
    (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e h0 h1
    unfold decode.scale_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < row.val.length := by simpa using hi
    step as ⟨u, hu⟩
    have eu : u = row.val[i.val]! := by rw [hu, ← h1]; simp_lists
    step as ⟨v, hv0, hv⟩
    step as ⟨s, hs⟩
    exact ⟨v, s, hv0, by rw [hv, eu], rfl, by rw [hs]; simp⟩
  · intro it it' x e
    unfold decode.scale_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h0, h1, h2⟩
    refine holds_of _ _ (by simp [scaleFrom, fvs, h0]) fun j hj => ?_
    rw [scaleFrom, mapIdx_getD _ _ _ 0 _ (by rw [fvs_length]; omega), fvs_getD]
    split
    · exact h1 j ‹_› (by simp; omega)
    · rw [h2 j (by omega)]; exact ⟨Reduced.at h j, rfl⟩

@[step] theorem subtract_spec (row : Slice U16) (a : U16) (top : Slice U16) (c : Usize) (h : Reduced row.val)
    (ht : top.length ≤ row.length) : decode.subtract row a top c ⦃ r =>
      nats r.val = residues (subtractFrom (fvs row.val) (fv a) (fvs top.val) c.val) ⦄ := by
  unfold decode.subtract decode.subtract_loop
  refine spec_mono (write_loop Slice.val _ (fun j v => v.val < 3329 ∧ fv v = fv row.val[j]! - fv a * fv top.val[j]!) row c
    top.len (by simpa using ht) ?_ ?_) ?_
  · intro i it it' x _ hi e h0 h1
    unfold decode.subtract_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < top.val.length := by simpa using hi
    have ht' : top.val.length ≤ row.val.length := ht
    step as ⟨u, hu⟩
    have eu : u = row.val[i.val]! := by rw [hu, ← h1]; simp_lists
    step as ⟨t, ht⟩
    have et : t = top.val[i.val]! := by rw [ht]; simp_lists
    step as ⟨w, hw0, hw⟩
    step as ⟨v, hv0, hv⟩
    step as ⟨s, hs⟩
    exact ⟨v, s, hv0, by rw [hv, hw, eu, et], rfl, by rw [hs]; simp⟩
  · intro it it' x e
    unfold decode.subtract_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h0, h1, h2⟩
    refine holds_of _ _ (by simp [subtractFrom, fvs, h0]) fun j hj => ?_
    rw [subtractFrom, mapIdx_getD _ _ _ 0 _ (by rw [fvs_length]; omega), fvs_getD]
    split
    · by_cases k : j < top.val.length
      · rw [fvs_getD]; exact h1 j ‹_› (by simpa using k)
      · rw [h2 j (.inr (by simpa using k)), List.getD_eq_default _ _ (by rw [fvs_length]; omega)]
        exact ⟨Reduced.at h j, by simp⟩
    · rw [h2 j (by omega)]; exact ⟨Reduced.at h j, rfl⟩

@[step] theorem clear_spec (m : Slice (alloc.vec.Vec U16)) (r : Usize) (top : Slice U16) (c : Usize)
    (h : ∀ v ∈ m.val, c.val < v.length ∧ top.length ≤ v.length ∧ Reduced v.val) :
    decode.clear m r top c ⦃ o => o.val.map (fun v => nats v.val) =
      (clearRows (rowVals m.val) r.val (fvs top.val) c.val).map residues ⦄ := by
  unfold decode.clear decode.clear_loop
  refine spec_mono (write_loop Slice.val _ (fun j v => nats v.val =
    residues ((clearRows (rowVals m.val) r.val (fvs top.val) c.val).getD j [])) m _ m.len (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e h0 h1
    unfold decode.clear_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < m.val.length := by simpa using hi
    obtain ⟨k1, k2, k3⟩ := h _ (mem_at hi')
    rw [clearRows, mapIdx_getD _ _ _ [] _ (by simpa [rowVals] using hi'), row_getD _ _ hi']
    simp only [uncurry_apply_pair]
    by_cases q : (i != r) = true
    · have ne : i.val ≠ r.val := by scalar_tac
      rw [if_neg ne, if_pos q]
      step as ⟨v, hv⟩
      have ev : v = m.val[i.val]! := by rw [hv, ← h1]; simp_lists
      rw [← ev] at k1 k2 k3 ⊢
      step as ⟨u, hu⟩
      have eu : u = v.val[c.val]! := by rw [hu]; simp_lists
      step as ⟨v1, back, hv1, hb⟩
      have ev1 : v1 = v := by rw [hv1, hv]
      subst ev1
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      apply spec_bind (subtract_spec v1.slice u top c k3 k2)
      intro s hs
      exact (spec_ok _).2 ⟨⟨s⟩, _, by rw [fvs_getD, ← eu]; exact hs, rfl, by rw [hb]; simp⟩
    · have q' : i.val = r.val := by scalar_tac
      rw [if_pos q', if_neg q]
      refine (spec_ok _).2 ⟨_, _, holds.2 ⟨k3, rfl⟩, rfl, ?_⟩
      rw [← h1, getElem!_pos x.val _ (by omega), List.set_getElem_self]
  · intro it it' x e
    unfold decode.clear_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro o ⟨h0, h1, -⟩
    apply List.ext_getElem (by simp [clearRows, rowVals, h0])
    intro j j1 j2
    have hj : j < o.val.length := by simpa using j1
    have := h1 j (by simp) (by simp; omega)
    rw [getElem!_pos o.val j hj, List.getD_eq_getElem _ _ (by simpa using j2)] at this
    simpa using this

@[simp] theorem slice_val {T : Type} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl

theorem clone16 (v : alloc.vec.Vec U16) : alloc.vec.CloneVec.clone core.clone.CloneU16 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU16.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem swap_val {T : Type} [Inhabited T] (s : Slice T) (a b : Usize) (ha : a.val < s.val.length) (hb : b.val < s.val.length) :
    core.slice.Slice.swap s a b ⦃ r => r.val = (s.val.set a.val s.val[b.val]!).set b.val s.val[a.val]! ⦄ := by
  unfold core.slice.Slice.swap
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  simp [h2, h1, hx, hy, ha, hb]

theorem at_of {r : List U16} {l : List F} (h : nats r = residues l) (j : ℕ) : r[j]!.val < 3329 ∧ fv r[j]! = l.getD j 0 :=
  ⟨Reduced.at (holds.1 h).1 j, by rw [← (holds.1 h).2, fvs_getD]⟩

theorem holds_concat {r : List U16} {l : List F} (h : nats r = residues l) {v : U16} {a : F} (hv : v.val < 3329)
    (ha : fv v = a) : nats (r ++ [v]) = residues (l ++ [a]) := by
  rw [nats_concat, h, ← ha]; simp [residues, fv_val hv]

theorem rows_hold {o : List (alloc.vec.Vec U16)} {M : List (List F)} (h : o.map (fun v => nats v.val) = M.map residues) :
    (∀ v ∈ o, Reduced v.val) ∧ rowVals o = M := by
  have hl : o.length = M.length := by simpa using congrArg List.length h
  have hj (j : ℕ) (h1 : j < o.length) : nats o[j].val = residues (M[j]'(hl ▸ h1)) := by
    have := List.getElem_of_eq h (i := j) (by simpa using h1)
    simpa using this
  refine ⟨fun v hv => ?_, List.ext_getElem (by simpa [rowVals] using hl) fun j h1 h2 => ?_⟩
  · obtain ⟨j, h1, rfl⟩ := List.getElem_of_mem hv
    exact (holds.1 (hj j h1)).1
  · simpa [rowVals] using (holds.1 (hj j (by omega))).2

theorem clear_lengths {M : List (List F)} {n : ℕ} (h : ∀ row ∈ M, row.length = n) (r : ℕ) (top : List F) (c : ℕ) :
    ∀ row ∈ clearRows M r top c, row.length = n := by
  intro row hr
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hr
  have := h _ (List.getElem_mem hi)
  split
  · exact this
  · simpa [subtractFrom] using this

theorem eliminate_loop (m : alloc.vec.Vec (alloc.vec.Vec U16)) (n : Usize)
    (h : ∀ v ∈ m.val, v.length = n.val + 1 ∧ Reduced v.val) :
    decode.solve_loop0 ⟨0#usize, n⟩ m (alloc.vec.Vec.new Usize) ⦃ r =>
      (rowVals r.1.val, nats r.2.val) = (List.range n.val).foldl eliminate (rowVals m.val, []) ∧
      (∀ v ∈ r.1.val, v.length = n.val + 1 ∧ Reduced v.val) ∧ r.2.val.length ≤ r.1.val.length ∧ (nats r.2.val).Nodup ∧
      ∀ p ∈ nats r.2.val, p < n.val ⦄ := by
  unfold decode.solve_loop0
  refine spec_mono (fold_loop _ (fun x : alloc.vec.Vec (alloc.vec.Vec U16) × alloc.vec.Vec Usize => (rowVals x.1.val, nats x.2.val))
    eliminate (fun k x => (∀ v ∈ x.1.val, v.length = n.val + 1 ∧ Reduced v.val) ∧ x.2.val.length ≤ x.1.val.length ∧
      (nats x.2.val).Nodup ∧ ∀ p ∈ nats x.2.val, p < k) _ n _ (by simp) ⟨h, by simp, by simp [nats], by simp [nats]⟩ ?_ ?_)
    fun r hr => by simpa [List.range_eq_range', nats] using hr
  · rintro c it it' ⟨A, pv⟩ _ hc e ⟨j1, j2, j3, j4⟩
    dsimp only at j1 j2 j3 j4
    unfold decode.solve_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (pivot_spec (alloc.vec.Vec.deref A) pv.len c
      (by rw [deref_val]; exact fun v hv => ⟨by have := (j1 v hv).1; omega, (j1 v hv).2⟩))
    intro o ho
    rw [deref_val, vec_len_val, ← nats_length] at ho
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, ?_, j1, j2, j3, fun p hp => by have := j4 p hp; omega⟩
      simp only [eliminate, ← ho, Option.map_none]
    | some i =>
      have hmax : A.val.length ≤ Usize.max := by scalar_tac
      have hp : pivotAt (rowVals A.val) pv.val.length c.val = some i.val := by rw [← nats_length]; exact ho.symm
      have hm := List.mem_of_find?_eq_some ho.symm
      simp only [List.mem_range'_1, nats_length, rowVals, List.length_map] at hm
      have hi : i.val < A.val.length := by omega
      have hr : pv.val.length < A.val.length := by omega
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      apply spec_bind (swap_val A.slice pv.len i (by simpa using hr) hi)
      intro s2 hs2
      generalize hm1 : (⟨s2⟩ : alloc.vec.Vec (alloc.vec.Vec U16)) = m1
      have e1 : m1.val = (A.val.set pv.val.length A.val[i.val]!).set i.val A.val[pv.val.length]! := by
        rw [← hm1]; simpa using hs2
      have l1 : m1.val.length = A.val.length := by simp [e1]
      have r1 : m1.val[pv.val.length]! = A.val[i.val]! := by
        rw [e1]
        by_cases q : i.val = pv.val.length
        · simp [q, hr]
        · simp [hr, hi, List.getElem_set_ne q]
      obtain ⟨k1, k2⟩ := j1 _ (mem_at hi)
      step as ⟨v, hv⟩
      have ev : v = A.val[i.val]! := by rw [← r1, hv]; simp_lists
      rw [← ev] at k1 k2
      step as ⟨u, hu⟩
      have eu : u = v.val[c.val]! := by rw [hu]; simp_lists
      step as ⟨a, _, ha⟩
      step as ⟨v1, back, hv1, hb⟩
      have ev1 : v1 = v := by rw [hv1, hv]
      subst ev1
      apply spec_bind (scale_spec v1.slice a c k2)
      intro s4 hs4
      obtain ⟨t1, t2⟩ := holds.1 hs4
      have t3 : s4.val.length = n.val + 1 := by rw [holds_length hs4, ← k1]; simp [scaleFrom, fvs]
      generalize hm2 : back ⟨s4⟩ = m2
      have e2 : m2.val = m1.val.set pv.val.length ⟨s4⟩ := by rw [← hm2, hb]; simp
      have l2 : m2.val.length = A.val.length := by simp [e2, l1]
      step as ⟨v3, hv3⟩
      have ev3 : v3 = ⟨s4⟩ := by simp [hv3, e2]
      subst ev3
      have ok2 : ∀ w ∈ m2.val, w.length = n.val + 1 ∧ Reduced w.val := by
        intro w hw
        rw [e2] at hw
        rcases List.mem_or_eq_of_mem_set hw with hw | rfl
        · rw [e1] at hw
          rcases List.mem_or_eq_of_mem_set hw with hw | rfl
          · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
            exacts [j1 _ hw, j1 _ (mem_at hi)]
          · exact j1 _ (mem_at hr)
        · exact ⟨t3, t1⟩
      simp only [clone16, bind_tc_ok]
      apply spec_bind (clear_spec m2.slice pv.len (alloc.vec.Vec.deref ⟨s4⟩) c fun w hw => by
        obtain ⟨a1, a2⟩ := ok2 w hw
        exact ⟨by omega, by show (alloc.vec.Vec.deref _).val.length ≤ _; rw [deref_val]; exact (t3.trans a1.symm).le, a2⟩)
      intro s7 hs7
      obtain ⟨w1, w2⟩ := rows_hold hs7
      step as ⟨pv1, hpv⟩
      have e3 : rowVals m2.val = ((rowVals A.val).set i.val ((rowVals A.val).getD pv.val.length [])).set pv.val.length
          (fvs s4.val) := by
        rw [row_getD _ _ hr, e2, e1]
        simp only [rowVals, List.map_set, vec_mk_val]
        by_cases q : i.val = pv.val.length
        · simp [q]
        · rw [List.set_comm _ _ (Ne.symm q), List.set_set]
      refine ⟨_, rfl, ?_, fun w hw => ⟨?_, w1 w hw⟩, ?_, ?_, ?_⟩
      · simp only [eliminate, hp, nats_length, hpv, nats_concat, vec_mk_val]
        rw [w2, row_getD _ _ hi, cell_eq _ _ _ hi, ← ev, ← eu, ← ha]
        simp only [deref_val, vec_mk_val, vec_len_val, slice_val] at t2 ⊢
        rw [e3, t2]
      · have : fvs w.val ∈ rowVals s7.val := List.mem_map_of_mem hw
        rw [w2] at this
        simpa [fvs] using clear_lengths (n := n.val + 1) (fun row hrow => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hrow
          simpa [fvs] using (ok2 z hz).1) _ _ _ _ this
      · have : s7.val.length = m2.val.length := by simpa [rowVals, clearRows] using congrArg List.length w2
        simp only [hpv, vec_mk_val, List.length_append, List.length_singleton]; omega
      · rw [hpv, nats_concat]
        exact List.Nodup.append j3 (by simp) (by simpa using fun hc' => (j4 _ hc').false)
      · rw [hpv, nats_concat]
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · have := j4 p hp; omega
        · simp at hp; omega
  · rintro it it' ⟨A, pv⟩ e
    unfold decode.solve_loop0.body
    simp only [e, bind_tc_ok]
    step*

theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i]!.val := by
  simp [nats, h]

@[step] theorem solve_spec (m : alloc.vec.Vec (alloc.vec.Vec U16)) (n : Usize)
    (h : ∀ v ∈ m.val, v.length = n.val + 1 ∧ Reduced v.val) :
    decode.solve m n ⦃ r => nats r.val = residues (solveRows (rowVals m.val) n.val) ⦄ := by
  unfold decode.solve
  apply spec_bind (eliminate_loop m n h)
  rintro ⟨A, pv⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5 ⊢
  step as ⟨z, hz, lz⟩
  unfold decode.solve_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec U16) => y.val.length = n.val ∧
    (∀ t < k, y.val[pv.val[t]!.val]! = A.val[t]!.val[n.val]!) ∧ ∀ j, (∀ t < k, pv.val[t]!.val ≠ j) → y.val[j]! = 0#u16)
    _ _ _ _ (by simp) ⟨lz, by simp, fun j _ => ?_⟩ ?_ ?_
  · rw [hz]
    by_cases q : j < n.val
    · simp [q]
    · rw [getElem!_neg _ _ (by simpa using q)]; rfl
  · rintro k it it' y hk e ⟨g1, g2, g3⟩
    unfold decode.solve_loop1.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < pv.val.length := by simpa using hk
    step as ⟨v, hv⟩
    have ev : v = A.val[k.val]! := by rw [hv]; simp_lists
    have k1 := (h2 v (ev ▸ mem_at (by omega))).1
    step as ⟨u, hu⟩
    have eu : u = v.val[n.val]! := by rw [hu]; simp_lists
    step as ⟨p, hp⟩
    have ep : p = pv.val[k.val]! := by rw [hp]; simp_lists
    have k2 : p.val < n.val := h5 _ (List.mem_map_of_mem (ep ▸ mem_at hk'))
    step as ⟨w, back, hw, hb⟩
    have ey : (back u).val = y.val.set p.val u := by rw [hb]; simp
    refine ⟨_, rfl, by simp [ey, g1], fun t ht => ?_, fun j hj => ?_⟩
    · by_cases q : t = k.val
      · rw [q, ← ep, ← ev, ← eu, ey]; simp_lists
      · have : pv.val[t]!.val ≠ p.val := by
          rw [ep, ← nats_at _ _ (by omega), ← nats_at _ _ hk', getElem!_pos (nats pv.val) t (by rw [nats_length]; omega),
            getElem!_pos (nats pv.val) k.val (by rw [nats_length]; omega)]
          exact fun c => q ((List.Nodup.getElem_inj_iff h4).1 c)
        rw [← g2 t (by omega), ey]; simp_lists
    · have : p.val ≠ j := ep ▸ hj _ (by omega)
      rw [← g3 j fun t ht => hj t (by omega), ey]; simp_lists
  · rintro it it' y e ⟨g1, g2, g3⟩
    unfold decode.solve_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holds_of _ _ (by simp [solveRows, g1]) fun j hj => ?_⟩
    simp only [solveRows, ← h1]
    rw [List.getD_eq_getElem _ _ (by simpa [← g1] using hj), List.getElem_map, List.getElem_range]
    cases q : (nats pv.val).idxOf? j with
    | none =>
      rw [g3 j fun t ht c => ?_]
      · exact ⟨by decide, rfl⟩
      · have ht' : t < pv.val.length := by simpa using ht
        exact List.idxOf?_eq_none_iff.1 q (c ▸ List.mem_map_of_mem (mem_at ht'))
    | some t =>
      obtain ⟨ht, et, -⟩ := List.idxOf?_eq_some_iff.1 q
      have ht' : t < pv.val.length := by simpa [nats] using ht
      have : pv.val[t]!.val = j := by rw [← et, ← nats_at _ _ ht', getElem!_pos (nats pv.val) t ht]
      rw [← this, g2 t (by simpa using ht'), Option.map_some, Option.getD_some, cell_eq _ _ _ (by omega)]
      exact ⟨Reduced.at (h2 _ (mem_at (by omega))).2 _, rfl⟩

@[step] theorem equation_spec (d e : Usize) (x y : U16) (h : d.val + 2 * e.val + 2 ≤ Usize.max) :
    decode.equation d e x y ⦃ r => nats r.val = residues (equationOf d.val e.val (fv x) (fv y)) ⦄ := by
  unfold decode.equation
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨n, hn⟩
  have hn' : n.val = d.val + e.val + 1 := by omega
  have l0 : decode.equation_loop0 ⟨0#usize, n⟩ x (alloc.vec.Vec.with_capacity U16 i2) 1#u16 ⦃ r =>
      nats r.val = residues ((List.range n.val).map (fv x ^ ·)) ⦄ := by
    unfold decode.equation_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec U16 × U16) => nats s.1.val = residues ((List.range k).map (fv x ^ ·)) ∧
      s.2.val < 3329 ∧ fv s.2 = fv x ^ k) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity, nats, residues], by simp, by simp [fv]⟩ ?_ ?_
    · rintro k it it' ⟨r, p⟩ hk q ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      unfold decode.equation_loop0.body
      simp only [q, bind_tc_ok]
      have : r.val.length = k.val := by simpa using holds_length g1
      step as ⟨r1, hr1⟩
      step as ⟨p1, hp0, hp1⟩
      exact ⟨_, rfl, by rw [hr1, List.range_succ, List.map_append]; exact holds_concat g1 g2 g3, hp0, by rw [hp1, g3, pow_succ]⟩
    · rintro it it' ⟨r, p⟩ q g
      unfold decode.equation_loop0.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g.1⟩
  apply spec_bind l0
  intro r1 h1
  have read {r : List U16} {B : List F} (hr : nats r = residues ((List.range n.val).map (fv x ^ ·) ++ B)) (k : ℕ)
      (hk : k < n.val) : fv r[k]! = fv x ^ k := by
    rw [(at_of hr k).2, List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]; simp
  have l1 : decode.equation_loop1 ⟨0#usize, e⟩ y r1 ⦃ r => nats r.val =
      residues ((List.range n.val).map (fv x ^ ·) ++ (List.range e.val).map fun k => -(fv y * fv x ^ k)) ⦄ := by
    unfold decode.equation_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec U16) => nats r.val =
      residues ((List.range n.val).map (fv x ^ ·) ++ (List.range k).map fun k => -(fv y * fv x ^ k))) _ _ _ _ (by simp)
      (by simpa using h1) ?_ ?_
    · intro k it it' r hk q g
      unfold decode.equation_loop1.body
      simp only [q, bind_tc_ok]
      have : r.val.length = n.val + k.val := by simpa using holds_length g
      step as ⟨u, hu⟩
      have eu : u = r.val[k.val]! := by rw [hu]; simp_lists
      step as ⟨v, hv0, hv⟩
      step as ⟨w, hw0, hw⟩
      step as ⟨r2, hr2⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr2, List.range_succ, List.map_append, ← List.append_assoc]
      exact holds_concat g hw0 (by rw [hw, hv, eu, read g _ (by omega)]; simp [fv])
    · intro it it' r q g
      unfold decode.equation_loop1.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  apply spec_bind l1
  intro r2 h2
  have : r2.val.length = n.val + e.val := by simpa using holds_length h2
  step as ⟨u, hu⟩
  have eu : u = r2.val[e.val]! := by rw [hu]; simp_lists
  step as ⟨v, hv0, hv⟩
  step as ⟨r3, hr3⟩
  rw [hr3, equationOf, ← hn']
  exact holds_concat h2 hv0 (by rw [hv, eu, read h2 _ (by omega)])

@[step] theorem locator_spec (d e : Usize) (sol : Slice U16) (x : U16) (h : d.val + 2 * e.val < sol.length) :
    decode.locator d e sol x ⦃ r => r.val = (locatorAt d.val e.val (fvs sol.val) (fv x)).val ⦄ := by
  unfold decode.locator decode.locator_loop
  have hmax : sol.length ≤ Usize.max := by scalar_tac
  refine index_loop _ (fun k (v : U16) => v.val < 3329 ∧
    fv v = (List.range k).foldl (fun v k => v * fv x + (fvs sol.val).getD (d.val + 2 * e.val - k) 0) 1) _ _ _ _ (by simp)
    ⟨by simp, by simp [fv]⟩ ?_ ?_
  · rintro k it it' v hk q ⟨g1, g2⟩
    unfold decode.locator_loop.body
    simp only [q, bind_tc_ok]
    step as ⟨a, _, ha⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨u, hu⟩
    have eu : u = sol.val[d.val + 2 * e.val - k.val]! := by rw [hu, show d.val + 2 * e.val - k.val = i3.val by omega]; simp_lists
    step as ⟨w, hw0, hw⟩
    exact ⟨_, rfl, hw0, by rw [List.range_succ, List.foldl_concat, ← g2, hw, ha, eu, fvs_getD]⟩
  · rintro it it' v q ⟨g1, g2⟩
    unfold decode.locator_loop.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [locatorAt, ← g2, fv_val g1]⟩

/-! ## Interpolation, and the decoder -/

theorem zip_sum {α β : Type} [Inhabited α] [Inhabited β] (f : α → β → F) (A : List α) (B : List β) (h : A.length = B.length) :
    (List.zipWith f A B).sum = ∑ k ∈ range B.length, f A[k]! B[k]! := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => f A[k]! B[k]!), ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp [h])
  intro j h1 h2
  have hB : j < B.length := by simpa using h2
  have hA : j < A.length := by omega
  simp [hA]

theorem Sent.mono {xs : List U16} {rows : List (alloc.vec.Vec U16)} {n k : ℕ} (h : Sent xs rows n) (hk : k ≤ n) :
    Sent xs rows k := ⟨h.1, h.2.1, h.2.2.1, fun r hr => ⟨hk.trans (h.2.2.2 r hr).1, (h.2.2.2 r hr).2⟩⟩

theorem Sent.le_max {xs : List U16} {rows : List (alloc.vec.Vec U16)} {n i : ℕ} (h : Sent xs rows n) (hi : i < xs.length) :
    n ≤ Usize.max := by
  have h1 := (h.2.2.2 _ (mem_at (i := i) (by rw [h.2.1]; exact hi))).1
  have : rows[i]!.length ≤ Usize.max := by scalar_tac
  omega

theorem points_vals (xs : List U16) (act : List Usize) :
    fvs (act.map fun i => xs[i.val]!) = (nats act).map ((fvs xs).getD · 0) := by
  simp only [fvs, nats, List.map_map]
  exact List.map_congr_left fun i _ => (fvs_getD xs i.val).symm

theorem points_reduced {xs : List U16} (h : Reduced xs) (act : List Usize) : Reduced (act.map fun i => xs[i.val]!) := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Reduced.at h _

/-- The weighted sum of the rows of base, under Lagrange's weights, holds the values at x of the polynomials. -/
theorem interp_spec {xs : List U16} (rows : Slice (alloc.vec.Vec U16)) (base : Slice Usize) (w : Slice U16) (a n : Usize)
    (x : F) (hs : Sent xs rows.val (a.val + n.val)) (hb : ∀ i ∈ base.val, i.val < xs.length) (hl : base.val.length ≤ 387)
    (hm : a.val + n.val ≤ Usize.max) (hw : Reduced w.val)
    (ew : fvs w.val = lagrange ((nats base.val).map ((fvs xs).getD · 0)) x) :
    field.combine w rows base a n ⦃ r => nats r.val =
      residues ((List.range' a.val n.val).map (interp (fvs xs) (rowVals rows.val) (nats base.val) x)) ⦄ := by
  have lw : w.val.length = base.val.length := by simpa [fvs, lagrange, nats] using congrArg List.length ew
  have row (k : ℕ) (hk : k < base.val.length) : base.val[k]!.val < rows.val.length := hs.2.1 ▸ hb _ (mem_at hk)
  refine spec_mono (combine_at w rows base a n hl lw.ge hw hm fun k hk => ?_) fun r ⟨r0, r1⟩ => ?_
  · obtain ⟨h1, h2⟩ := hs.2.2.2 _ (mem_at (row k hk))
    exact ⟨row k hk, h1, fun i _ => Reduced.at h2 _⟩
  · refine holds_of _ _ (by simpa using r0) fun j hj => ?_
    have hj' : j < n.val := r0 ▸ hj
    refine ⟨by rw [r1 j hj']; exact Nat.mod_lt _ (by norm_num), ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_range', fv, r1 j hj',
      ZMod.natCast_mod, Nat.cast_sum, interp, ← ew, zip_sum _ _ _ (by rw [fvs_length, nats_length, lw]), nats_length]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [nats_at _ _ hk', cell_eq _ _ _ (row k hk'), term, Nat.cast_mul, one_mul,
      show (fvs w.val)[k]! = fv w.val[k]! by simp [fvs, lw, hk']]
    rfl

theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp), find_congr fun x hx => h x (by simp [hx])]

theorem take_succ_nats (l : List Usize) (k : ℕ) (h : k < l.length) : (nats l).take (k + 1) = (nats l).take k ++ [l[k]!.val] := by
  rw [List.take_succ_eq_append_getElem (by rwa [nats_length]), ← nats_at _ _ h, getElem!_pos (nats l) k (by rwa [nats_length])]

theorem nats_take {ty : UScalarTy} (l : List (UScalar ty)) (k : ℕ) : nats (l.take k) = (nats l).take k := List.map_take

@[step] theorem misfit_spec (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (a n : Usize)
    (hd : d.val < act.length) (h387 : d.val < 387) (hs : Sent xs.val rows.val (a.val + n.val)) (hp : Places act.val xs.val) :
    decode.misfit d xs rows act a n ⦃ r =>
      r.map (·.val) = misfitAt d.val (fvs xs.val) (rowVals rows.val) (nats act.val) a.val n.val ⦄ := by
  unfold decode.misfit
  have hm : a.val + n.val ≤ Usize.max := Sent.le_max hs (hp.2 _ (mem_at hd))
  have := hp.1
  step as ⟨i, hi⟩
  step as ⟨base, hb, lb⟩
  rw [hi] at hb lb
  replace hb : base.val = act.val.take (d.val + 1) := by simpa [List.slice] using hb
  have pb : Places base.val xs.val := ⟨by have : base.val.length = d.val + 1 := lb; scalar_tac,
    fun j hj => hp.2 j (List.mem_of_mem_take (hb ▸ hj))⟩
  step as ⟨bx, hbx⟩
  step as ⟨i1, hi1⟩
  have l : decode.misfit_loop ⟨i1, act.len⟩ xs rows act a n base bx none ⦃ r => (∀ c ∈ r, c.val < n.val) ∧
      r.map (a.val + ·.val) = misfitAt d.val (fvs xs.val) (rowVals rows.val) (nats act.val) a.val n.val ⦄ := by
    unfold decode.misfit_loop misfitAt
    rw [← nats_take, ← hb]
    generalize hg : (fun s => (List.range' a.val n.val).find? fun c => interp (fvs xs.val) (rowVals rows.val) (nats base.val)
      ((fvs xs.val).getD s 0) c ≠ cell (rowVals rows.val) s c) = g
    refine index_loop _ (fun k (r : Option Usize) => d.val + 1 ≤ k ∧ (∀ c ∈ r, c.val < n.val) ∧
      r.map (a.val + ·.val) = (((nats act.val).take k).drop (d.val + 1)).findSome? g) _ _ _ _ (by scalar_tac)
      ⟨by omega, by simp, by simp [hi1]⟩ ?_ ?_
    · rintro k it it' o hk e ⟨g0, g1, g2⟩
      unfold decode.misfit_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      have hk' : k.val < act.val.length := by simpa using hk
      have step_eq : (((nats act.val).take (k.val + 1)).drop (d.val + 1)).findSome? g =
          (o.map (a.val + ·.val)).or (g act.val[k.val]!.val) := by
        rw [take_succ_nats _ _ hk', List.drop_append_of_le_length (by simp [nats]; omega), List.findSome?_append, g2]
        simp
      cases o with
      | some c => exact (spec_ok _).2 ⟨_, rfl, by omega, g1, by rw [step_eq]; rfl⟩
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        step as ⟨s, hs'⟩
        have es : s = act.val[k.val]! := by rw [hs']; simp_lists
        have ls : s.val < xs.val.length := es ▸ hp.2 _ (mem_at hk')
        have ls' : s.val < rows.val.length := hs.2.1 ▸ ls
        step as ⟨x, hx⟩
        have ex : x = xs.val[s.val]! := by rw [hx]; simp_lists
        apply spec_bind (weights_spec _ x (by rw [deref_val, hbx]; exact points_reduced hs.1 _))
        rintro w ⟨w0, w1⟩
        rw [deref_val, hbx, points_vals] at w1
        apply spec_bind (interp_spec rows base _ a n (fv x) hs pb.2 (by have : base.val.length = d.val + 1 := lb; omega) hm
          (by rwa [deref_val]) (by rwa [deref_val]))
        intro y hy
        have ly : y.val.length = n.val := by simpa using holds_length hy
        step as ⟨s', hs''⟩
        obtain rfl : s' = s := by rw [hs', hs'']
        step as ⟨v, hv⟩
        have ev : v = rows.val[s'.val]! := by rw [hv]; simp_lists
        obtain ⟨v0, v1⟩ := hs.2.2.2 v (ev ▸ mem_at ls')
        step as ⟨t, ht, lt⟩
        apply spec_bind (first_difference_spec _ t (by show (alloc.vec.Vec.deref y).val.length ≤ _; rw [deref_val]; scalar_tac))
        intro o ho
        rw [show (alloc.vec.Vec.deref y).length = n.val by show (alloc.vec.Vec.deref y).val.length = _; rw [deref_val, ly],
          deref_val] at ho
        refine (spec_ok _).2 ⟨_, rfl, by omega, fun c hc => ?_, ?_⟩
        · obtain rfl : o = some c := hc
          simpa using List.mem_of_find?_eq_some ho.symm
        · rw [step_eq, ← es, ← hg, Option.map_none, Option.none_or]
          beta_reduce
          rw [List.range'_eq_map_range, List.find?_map,
            show (fun c : Usize => a.val + c.val) = (a.val + ·) ∘ (·.val) from rfl, ← Option.map_map, ho]
          congr 1
          refine find_congr fun j hj => ?_
          have hj' : j < n.val := by simpa using hj
          obtain ⟨y0, y1⟩ := at_of hy j
          rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_range', one_mul] at y1
          have et : t.val[j]! = v.val[a.val + j]! := by rw [ht]; simp_lists
          simp only [Function.comp, fvs_getD, ← ex, ← y1, cell_eq _ _ _ ls', ← ev, et, ne_eq,
            fv_inj y0 (Reduced.at v1 _)]
    · rintro it it' o e ⟨-, g1, g2⟩
      unfold decode.misfit_loop.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, g1, ?_⟩
      rw [g2, List.take_of_length_le (by simp [nats])]
  apply spec_bind l
  rintro o ⟨o0, o1⟩
  cases o with
  | none => exact (spec_ok _).2 o1
  | some c =>
    have := o0 c rfl
    dsimp only
    step as ⟨z, hz⟩
    rw [← o1]; simp [hz]

theorem map_at {β : Type} (l : List Usize) (g : ℕ → β) : (List.range l.length).map (fun k => g l[k]!.val) = (nats l).map g := by
  apply List.ext_getElem (by simp [nats])
  intro j h1 h2
  have : j < l.length := by simpa using h1
  simp [nats, this]

@[step] theorem trusted_spec (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (c : Usize)
    (hd : d.val < act.length) (hs : Sent xs.val rows.val (c.val + 1)) (hp : Places act.val xs.val) :
    decode.trusted d xs rows act c ⦃ r =>
      nats r.val = trustedAt d.val (fvs xs.val) (rowVals rows.val) (nats act.val) c.val ⦄ := by
  unfold decode.trusted
  have hp1 := hp.1
  have hd' : d.val < act.val.length := hd
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨e, he⟩
  have ee : e.val = ((nats act.val).length - d.val - 1) / 2 := by rw [nats_length]; scalar_tac
  have be : d.val + 2 * e.val + 1 ≤ act.val.length := by rw [nats_length] at ee; omega
  have l0 : decode.trusted_loop0 ⟨0#usize, act.len⟩ d xs rows act c e (alloc.vec.Vec.with_capacity _ act.len) ⦃ r =>
      r.val.map (fun v => nats v.val) = ((nats act.val).map fun i =>
        equationOf d.val e.val ((fvs xs.val).getD i 0) (cell (rowVals rows.val) i c.val)).map residues ⦄ := by
    unfold decode.trusted_loop0
    refine spec_mono (push_loop _ (fun v => nats v.val) (fun k => residues (equationOf d.val e.val
      ((fvs xs.val).getD act.val[k]!.val 0) (cell (rowVals rows.val) act.val[k]!.val c.val))) act.len _
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun r hr => ?_
    · intro k it it' x hk q hx
      unfold decode.trusted_loop0.body
      simp only [q, bind_tc_ok]
      have hk' : k.val < act.val.length := by simpa using hk
      step as ⟨s, hs'⟩
      have es : s = act.val[k.val]! := by rw [hs']; simp_lists
      have ls : s.val < xs.val.length := es ▸ hp.2 _ (mem_at hk')
      have ls' : s.val < rows.val.length := hs.2.1 ▸ ls
      step as ⟨u, hu⟩
      have eu : u = xs.val[s.val]! := by rw [hu]; simp_lists
      step as ⟨s', hs''⟩
      obtain rfl : s' = s := by rw [hs', hs'']
      step as ⟨v, hv⟩
      have ev : v = rows.val[s'.val]! := by rw [hv]; simp_lists
      obtain ⟨v0, v1⟩ := hs.2.2.2 v (ev ▸ mem_at ls')
      step as ⟨y, hy⟩
      have ey : y = v.val[c.val]! := by rw [hy]; simp_lists
      step as ⟨z, hz⟩
      step as ⟨x', hx'⟩
      exact ⟨z, x', by rw [hz, ← es, fvs_getD, cell_eq _ _ _ ls', ← ev, ← ey, ← eu], rfl, hx'⟩
    · intro it it' x q
      unfold decode.trusted_loop0.body
      simp only [q, bind_tc_ok]
      step*
    · rw [hr, List.map_map, Slice.len_val]
      exact map_at act.val fun i => residues (equationOf d.val e.val ((fvs xs.val).getD i 0) (cell (rowVals rows.val) i c.val))
  apply spec_bind l0
  intro sys hsys
  obtain ⟨s0, s1⟩ := rows_hold hsys
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨n, hn⟩
  have en : n.val = d.val + 2 * e.val + 1 := by omega
  apply spec_bind (solve_spec sys n fun v hv => ⟨?_, s0 v hv⟩)
  · intro sol hsol
    have lsol : sol.val.length = d.val + 2 * e.val + 1 := by simpa [solveRows, en] using holds_length hsol
    rw [s1, en] at hsol
    unfold decode.trusted_loop1 trustedAt
    simp only [← ee, ← (holds.1 hsol).2]
    generalize hg : (fun i => decide (locatorAt d.val e.val (fvs sol.val) ((fvs xs.val).getD i 0) ≠ 0)) = g
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (((nats act.val).take k).filter g).take (d.val + 1))
      _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro k it it' b hk q g1
      unfold decode.trusted_loop1.body
      simp only [q, bind_tc_ok, uncurry_apply_pair]
      have hk' : k.val < act.val.length := by simpa using hk
      step as ⟨s, hs'⟩
      have es : s = act.val[k.val]! := by rw [hs']; simp_lists
      have ls : s.val < xs.val.length := es ▸ hp.2 _ (mem_at hk')
      step as ⟨u, hu⟩
      have eu : u = xs.val[s.val]! := by rw [hu]; simp_lists
      apply spec_bind (locator_spec d e _ u (by show _ < (alloc.vec.Vec.deref sol).val.length; rw [deref_val]; omega))
      intro z hz
      have gz : g s.val = (z != 0#u16) := by
        rw [← hg, Bool.eq_iff_iff, decide_eq_true_iff, fvs_getD, ← eu, ne_eq, ← ZMod.val_eq_zero, ← deref_val sol, ← hz]
        scalar_tac
      have lb := congrArg List.length g1
      rw [nats_length, List.length_take] at lb
      rw [take_succ_nats _ _ hk', List.filter_append, ← es, List.filter_singleton, gz]
      split
      · rename_i z0
        rw [z0, cond_true]
        split
        · have : b.val.length ≤ d.val := by scalar_tac
          step as ⟨s', hs''⟩
          obtain rfl : s' = s := by rw [hs', hs'']
          step as ⟨b1, hb1⟩
          refine ⟨_, rfl, ?_⟩
          rw [hb1, nats_concat, g1, List.take_of_length_le (l := List.filter g _) (by omega),
            List.take_of_length_le (l := _ ++ _) (by simp only [List.length_append, List.length_singleton]; omega)]
        · have : ¬ b.val.length ≤ d.val := by scalar_tac
          exact (spec_ok _).2 ⟨_, rfl, by rw [g1, List.take_append_of_le_length (by omega)]⟩
      · rename_i z0
        rw [Bool.eq_false_iff.2 z0, cond_false, List.append_nil]
        exact (spec_ok _).2 ⟨_, rfl, g1⟩
    · intro it it' b q g1
      unfold decode.trusted_loop1.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [g1, List.take_of_length_le (l := nats act.val) (by simp [nats])]⟩
  · have : fvs v.val ∈ rowVals sys.val := List.mem_map_of_mem hv
    rw [s1] at this
    obtain ⟨i, -, hi⟩ := List.mem_map.1 this
    have := congrArg List.length hi
    simp [equationOf, fvs] at this
    scalar_tac

theorem places_of {b act : List Usize} {xs : List U16} (hp : Places act xs) (h : (nats b).Sublist (nats act)) : Places b xs := by
  refine ⟨by have := h.length_le; have := hp.1; simp only [nats_length] at *; omega, fun i hi => ?_⟩
  obtain ⟨j, hj, e⟩ := List.mem_map.1 (h.subset (List.mem_map_of_mem (f := (·.val)) hi))
  exact e ▸ hp.2 j hj

@[step] theorem survivors_spec (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (c : Usize)
    (hd : d.val < act.length) (h387 : d.val < 387) (hs : Sent xs.val rows.val (c.val + 1)) (hp : Places act.val xs.val) :
    decode.survivors d xs rows act c ⦃ r => r.map (fun v => nats v.val) =
      let kept := keptAt d.val (fvs xs.val) (rowVals rows.val) (nats act.val) c.val
      if kept.length < act.length then some kept else none ⦄ := by
  unfold decode.survivors
  have hm : c.val + 1 ≤ Usize.max := Sent.le_max hs (hp.2 _ (mem_at hd))
  have hp1 := hp.1
  step as ⟨base, hb⟩
  have pb : Places base.val xs.val := places_of hp (hb ▸ (List.take_sublist ..).trans List.filter_sublist)
  have lb : base.val.length ≤ 387 := by
    have := congrArg List.length hb
    simp only [nats_length, trustedAt, List.length_take] at this
    omega
  apply spec_bind (points_spec xs _ (by rwa [deref_val]))
  intro bx hbx
  rw [deref_val] at hbx
  have l : decode.survivors_loop ⟨0#usize, act.len⟩ xs rows act c base bx (alloc.vec.Vec.new Usize) ⦃ r =>
      nats r.val = keptAt d.val (fvs xs.val) (rowVals rows.val) (nats act.val) c.val ⦄ := by
    unfold decode.survivors_loop keptAt
    rw [← hb]
    generalize hg : (fun i => decide (interp (fvs xs.val) (rowVals rows.val) (nats base.val) ((fvs xs.val).getD i 0) c.val =
      cell (rowVals rows.val) i c.val)) = g
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = ((nats act.val).take k).filter g)
      _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro k it it' b hk q g1
      unfold decode.survivors_loop.body
      simp only [q, bind_tc_ok, uncurry_apply_pair]
      have hk' : k.val < act.val.length := by simpa using hk
      have lb' : b.val.length ≤ k.val := by
        have := congrArg List.length g1
        have := List.length_filter_le g ((nats act.val).take k.val)
        simp only [nats_length, List.length_take] at *
        omega
      step as ⟨s, hs'⟩
      have es : s = act.val[k.val]! := by rw [hs']; simp_lists
      have ls : s.val < xs.val.length := es ▸ hp.2 _ (mem_at hk')
      have ls' : s.val < rows.val.length := hs.2.1 ▸ ls
      step as ⟨x, hx⟩
      have ex : x = xs.val[s.val]! := by rw [hx]; simp_lists
      apply spec_bind (weights_spec _ x (by rw [deref_val, hbx]; exact points_reduced hs.1 _))
      rintro w ⟨w0, w1⟩
      rw [deref_val, hbx, points_vals] at w1
      apply spec_bind (interp_spec rows (alloc.vec.Vec.deref base) _ c 1#usize (fv x) hs (by rw [deref_val]; exact pb.2)
        (by rwa [deref_val]) hm (by rwa [deref_val]) (by rwa [deref_val, deref_val]))
      intro y hy
      rw [deref_val] at hy
      have ly : y.val.length = 1 := by simpa using holds_length hy
      step as ⟨u, hu⟩
      have eu : u = y.val[0]! := by rw [hu]; simp_lists
      obtain ⟨y0, y1⟩ := at_of hy 0
      rw [← eu] at y0 y1
      step as ⟨s', hs''⟩
      obtain rfl : s' = s := by rw [hs', hs'']
      step as ⟨v, hv⟩
      have ev : v = rows.val[s'.val]! := by rw [hv]; simp_lists
      obtain ⟨v0, v1⟩ := hs.2.2.2 v (ev ▸ mem_at ls')
      step as ⟨t, ht⟩
      have et : t = v.val[c.val]! := by rw [ht]; simp_lists
      have gz : g s'.val = decide (u = t) := by
        rw [← hg, decide_eq_decide, fvs_getD, ← ex, cell_eq _ _ _ ls', ← ev, ← et, ← fv_inj y0 (et ▸ Reduced.at v1 _), y1]
        simp
      rw [take_succ_nats _ _ hk', List.filter_append, ← es, List.filter_singleton, gz]
      split
      · rename_i z0
        step as ⟨s2, hs2⟩
        obtain rfl : s2 = s' := by rw [hs', hs2]
        step as ⟨b1, hb1⟩
        exact ⟨_, rfl, by rw [hb1, nats_concat, g1, decide_eq_true z0, cond_true]⟩
      · rename_i z0
        exact (spec_ok _).2 ⟨_, rfl, by rw [g1, decide_eq_false z0, cond_false, List.append_nil]⟩
    · intro it it' b q g1
      unfold decode.survivors_loop.body
      simp only [q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [g1, List.take_of_length_le (l := nats act.val) (by simp [nats])]⟩
  apply spec_bind l
  intro kept hk
  simp only [← hk, nats_length]
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)

theorem misfit_lt {d : ℕ} {xs : List F} {rows : List (List F)} {act : List ℕ} {a n c : ℕ}
    (h : misfitAt d xs rows act a n = some c) : c < a + n := by
  obtain ⟨s, -, hs⟩ := List.exists_of_findSome?_eq_some h
  exact (List.mem_range'_1.1 (List.mem_of_find?_eq_some hs)).2

theorem nodup_fvs {xs : List U16} (h : Reduced xs) : (fvs xs).Nodup ↔ xs.Nodup :=
  ⟨List.Nodup.of_map _, List.Nodup.map_on fun x hx y hy e => (fv_inj (h x hx) (h y hy)).1 e⟩

/-- The tests at the head of the decoder pass exactly on input of its form. -/
theorem agree_tests (d need : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (len : Usize)
    (P : Option (alloc.vec.Vec Usize) → Prop) (no : ¬ Decodable d.val need.val xs.val rows.val len.val → P none)
    (yes : Decodable d.val need.val xs.val rows.val len.val →
      (do let act ← field.first xs.len; decode.agree_loop d need xs rows len act 0#usize) ⦃ P ⦄) :
    decode.agree d need xs rows len ⦃ P ⦄ := by
  have most : decode.MOST.val = 387 := by unfold decode.MOST; rfl
  unfold decode.agree
  split
  · exact (spec_ok _).2 (no fun h => absurd h.1 (by scalar_tac))
  split
  · exact (spec_ok _).2 (no fun h => absurd h.2.1 (by scalar_tac))
  dsimp only
  split
  · exact (spec_ok _).2 (no fun h => absurd h.2.2.1.2.1 (by scalar_tac))
  apply spec_bind (reduced_spec xs)
  intro b hb
  split
  case isFalse c => exact (spec_ok _).2 (no fun h => c (hb.2 h.2.2.1.1))
  have red := hb.1 ‹_›
  apply spec_bind (distinct_spec xs)
  intro b1 hb1
  split
  case isFalse c => exact (spec_ok _).2 (no fun h => c (hb1.2 ((nodup_fvs red).1 h.2.2.2)))
  have nd := (nodup_fvs red).2 (hb1.1 ‹_›)
  apply spec_bind (full_spec rows len)
  intro b2 hb2
  split
  case isFalse c => exact (spec_ok _).2 (no fun h => c (hb2.2 h.2.2.1.2.2.2))
  have few : xs.val.length ≤ 3329 := by simpa [fvs_length] using nd.length_le_card
  have := usize_big
  exact yes ⟨by scalar_tac, by scalar_tac, ⟨red, by scalar_tac, by omega, hb2.1 ‹_›⟩, nd⟩

theorem agree_refuses (d need : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (len : Usize)
    (h : ¬ Decodable d.val need.val xs.val rows.val len.val) : decode.agree d need xs rows len ⦃ r => r = none ⦄ :=
  agree_tests d need xs rows len _ (fun _ => rfl) fun c => absurd c h

theorem agree_at (d need : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (len : Usize)
    (h : Decodable d.val need.val xs.val rows.val len.val) :
    decode.agree d need xs rows len ⦃ r => (∀ v ∈ r, need.val ≤ v.val.length ∧ Places v.val xs.val) ∧
      r.map (fun v => nats v.val) = agreed d.val need.val (fvs xs.val) (rowVals rows.val) len.val ⦄ := by
  refine agree_tests d need xs rows len _ (fun c => absurd h c) fun _ => ?_
  obtain ⟨hd, h387, hs, -⟩ := h
  step as ⟨act0, h0⟩
  unfold decode.agree_loop agreed
  rw [fvs_length]
  generalize hT : agreeFrom d.val need.val (fvs xs.val) (rowVals rows.val) len.val (List.range xs.val.length) 0 = T
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec Usize × Usize => x.1.val.length + (len.val - x.2.val))
    (fun x => Places x.1.val xs.val ∧ agreeFrom d.val need.val (fvs xs.val) (rowVals rows.val) len.val (nats x.1.val) x.2.val = T)
    _ _ _ ?_ ⟨⟨?_, fun i hi => ?_⟩, ?_⟩
  · rintro ⟨act, a⟩ ⟨hp, hA⟩
    dsimp only at hp hA
    unfold decode.agree_loop.body
    dsimp only
    rw [agreeFrom, nats_length] at hA
    split
    · have hn : need.val ≤ act.val.length := by scalar_tac
      rw [if_neg (by omega)] at hA
      split
      · have ha : a.val < len.val := by scalar_tac
        rw [if_pos ha] at hA
        step as ⟨i, hi⟩
        have hm : (if i < decode.BLOCK then len - a else ok decode.BLOCK) ⦃ m => m.val = min (len.val - a.val) 4096 ⦄ := by
          unfold decode.BLOCK
          split
          · step*
          · simp only [spec_ok]; scalar_tac
        apply spec_bind hm
        intro n hn'
        rw [← hn'] at hA
        apply spec_bind (misfit_spec d xs rows (alloc.vec.Vec.deref act) a n
          (by show _ < (alloc.vec.Vec.deref act).val.length; rw [deref_val]; omega) h387 (Sent.mono hs (by omega))
          (by rwa [deref_val]))
        intro o ho
        rw [deref_val] at ho
        rw [← ho] at hA
        cases o with
        | none =>
          dsimp only
          step as ⟨a', ha'⟩
          exact ⟨hp, by rw [ha']; exact hA, by omega⟩
        | some c =>
          have hc : c.val < a.val + n.val := misfit_lt ho.symm
          dsimp only
          apply spec_bind (survivors_spec d xs rows (alloc.vec.Vec.deref act) c
            (by show _ < (alloc.vec.Vec.deref act).val.length; rw [deref_val]; omega) h387 (Sent.mono hs (by omega))
            (by rwa [deref_val]))
          intro o1 ho1
          simp only [Slice.length, deref_val] at ho1
          simp only [Option.map_some] at hA
          split at hA
          · rw [if_pos ‹_›] at ho1
            obtain ⟨k, rfl, hk⟩ := Option.map_eq_some_iff.1 ho1
            simp only [branch_some, bind_tc_ok]
            refine (spec_ok _).2 ⟨places_of hp (by rw [hk]; exact List.filter_sublist), by rw [hk]; exact hA, ?_⟩
            have := congrArg List.length hk
            rw [nats_length] at this
            dsimp only; omega
          · rw [if_neg ‹_›] at ho1
            obtain rfl := Option.map_eq_none_iff.1 ho1
            simp only [branch_none, from_residual_eq, bind_tc_ok]
            exact (spec_ok _).2 ⟨by simp, hA⟩
      · have ha : ¬ a.val < len.val := by scalar_tac
        rw [if_neg ha] at hA
        exact (spec_ok _).2 ⟨by simpa using ⟨hn, hp⟩, hA⟩
    · have hn : ¬ need.val ≤ act.val.length := by scalar_tac
      rw [if_pos (by omega)] at hA
      exact (spec_ok _).2 ⟨by simp, hA⟩
  · have := congrArg List.length h0
    have := hs.2.2.1
    simp at *; omega
  · have : i.val ∈ List.range xs.len.val := h0 ▸ List.mem_map_of_mem hi
    simpa using this
  · rw [← hT]; congr 1

@[step] theorem value_at_spec (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize)
    (len : Usize) (x : U16) (hd : d.val < act.length) (h387 : d.val < 387) (hs : Sent xs.val rows.val len.val)
    (hp : Places act.val xs.val) : decode.value_at d xs rows act len x ⦃ r => nats r.val =
      residues (valueAt d.val (fvs xs.val) (rowVals rows.val) (nats act.val) len.val (fv x)) ⦄ := by
  unfold decode.value_at
  have := hp.1
  step as ⟨i, hi⟩
  step as ⟨base, hb, lb⟩
  rw [hi] at hb lb
  replace hb : base.val = act.val.take (d.val + 1) := by simpa [List.slice] using hb
  have pb : Places base.val xs.val := ⟨by have : base.val.length = d.val + 1 := lb; scalar_tac,
    fun j hj => hp.2 j (List.mem_of_mem_take (hb ▸ hj))⟩
  step as ⟨bx, hbx⟩
  apply spec_bind (weights_spec _ x (by rw [deref_val, hbx]; exact points_reduced hs.1 _))
  rintro w ⟨w0, w1⟩
  rw [deref_val, hbx, points_vals] at w1
  refine spec_mono (interp_spec rows base _ 0#usize len (fv x) (by simpa using hs) pb.2
    (by have : base.val.length = d.val + 1 := lb; omega) (by scalar_tac) (by rwa [deref_val]) (by rwa [deref_val])) fun r hr => ?_
  rw [hr, valueAt, ← nats_take, ← hb, List.range_eq_range']; rfl

/-! ## Vectors from a delivery -/

theorem gathered_append (b : List U8) (n : ℕ) (l m : List (U16 × log.Span)) :
    gathered b n (l ++ m) = gathered b n l ++ gathered b n m := List.filterMap_append

theorem add_at (p : open.Points) (l : List (U16 × List ℕ)) (j : U16) (b : Slice U8) (s : log.Span)
    (hp : PointsAre p p.len.val l) (hl : l.length < Usize.max) (hn : packedLen p.len.val ≤ Usize.max) (hs : Within b.val s) :
    open.Points.add p j b s ⦃ q => PointsAre q p.len.val (l ++ gathered b.val p.len.val [(j, s)]) ⦄ := by
  unfold open.Points.add
  obtain ⟨-, h1, h2⟩ := hp
  obtain ⟨w0, w1⟩ := hs
  have l1 : p.xs.val.length = l.length := by simp [h1]
  have l2 : p.rows.val.length = l.length := by simpa using congrArg List.length h2
  step as ⟨t, ht, lt⟩
  step as ⟨o, ho⟩
  rw [show nats t.val = spanOf b.val s by rw [ht, spanOf, List.drop_take]; rfl] at ho
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, by simp [gathered, ← ho, h1], by simp [gathered, ← ho, h2]⟩
  | some row =>
    dsimp only
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    exact ⟨rfl, by simp [gathered, ← ho, h1, hv], by simp [gathered, ← ho, h2, hv1]⟩

theorem add_next {p : open.Points} {len : ℕ} {b : Slice U8} {l : List (U16 × log.Span)} (j : U16) (s : log.Span)
    (hp : PointsAre p len (gathered b.val len l)) (hl : l.length < Usize.max) (hn : packedLen len ≤ Usize.max)
    (hs : Within b.val s) : open.Points.add p j b s ⦃ q => PointsAre q len (gathered b.val len (l ++ [(j, s)])) ⦄ := by
  obtain rfl := hp.1
  rw [gathered_append]
  exact add_at p _ j b s hp ((List.length_filterMap_le ..).trans_lt hl) hn hs

theorem of_bodies_at (posts : Slice log.Post) (b : Slice U8) (len : Usize) (hn : packedLen len.val ≤ Usize.max)
    (hs : ∀ q ∈ posts.val, Within b.val q.body) : open.Points.of_bodies posts b len ⦃ p =>
      PointsAre p len.val (gathered b.val len.val (posts.val.map fun q => (q.sender, q.body))) ⦄ := by
  unfold open.Points.of_bodies open.Points.of_bodies_loop
  have hmax : posts.val.length ≤ Usize.max := by scalar_tac
  refine index_loop _ (fun k p => PointsAre p len.val (gathered b.val len.val ((posts.val.take k).map fun q => (q.sender, q.body))))
    _ _ _ _ (by simp) ⟨rfl, by simp [gathered], by simp [gathered]⟩ ?_ ?_
  · intro k it it' p hk e g
    unfold open.Points.of_bodies_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < posts.val.length := by simpa using hk
    step as ⟨q, hq⟩
    step as ⟨q1, hq1⟩
    obtain rfl : q1 = q := by rw [hq, hq1]
    apply spec_bind (add_next q1.sender q1.body g (by simp; omega) hn (hs _ (hq ▸ List.getElem_mem _)))
    intro p' hp'
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_succ_eq_append_getElem hk', List.map_append, ← hq]⟩
  · intro it it' p e g
    unfold open.Points.of_bodies_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

theorem of_parts_at (posts : Slice log.Post) (b : Slice U8) (len : Usize) (hn : packedLen len.val ≤ Usize.max)
    (hs : ∀ q ∈ posts.val, ∀ s ∈ q.part, Within b.val s) : open.Points.of_parts posts b len ⦃ p =>
      PointsAre p len.val (gathered b.val len.val (posts.val.filterMap fun q => q.part.map (q.sender, ·))) ⦄ := by
  unfold open.Points.of_parts open.Points.of_parts_loop
  have hmax : posts.val.length ≤ Usize.max := by scalar_tac
  refine index_loop _ (fun k p => PointsAre p len.val
    (gathered b.val len.val ((posts.val.take k).filterMap fun q => q.part.map (q.sender, ·))))
    _ _ _ _ (by simp) ⟨rfl, by simp [gathered], by simp [gathered]⟩ ?_ ?_
  · intro k it it' p hk e g
    unfold open.Points.of_parts_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < posts.val.length := by simpa using hk
    step as ⟨q, hq⟩
    rw [List.take_succ_eq_append_getElem hk', List.filterMap_append, ← hq]
    split
    · rename_i z
      exact (spec_ok _).2 ⟨_, rfl, by simpa [z] using g⟩
    · rename_i s z
      step as ⟨q1, hq1⟩
      obtain rfl : q1 = q := by rw [hq, hq1]
      apply spec_bind (add_next q1.sender s g ((List.length_filterMap_le ..).trans_lt (by simp; omega)) hn
        (hs _ (hq ▸ List.getElem_mem _) s z))
      intro p' hp'
      exact (spec_ok _).2 ⟨_, rfl, by simpa [z] using hp'⟩
  · intro it it' p e g
    unfold open.Points.of_parts_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

/-! ## Openings -/

open Classical in
theorem open_at (p : open.Points) (d need : Usize) : open.Points.open p d need ⦃ r => r.map (fun v => nats v.val) =
      if Decodable d.val need.val p.xs.val p.rows.val p.len.val then
        (agreed d.val need.val (fvs p.xs.val) (rowVals p.rows.val) p.len.val).map fun act =>
          residues (valueAt d.val (fvs p.xs.val) (rowVals p.rows.val) act p.len.val 0)
      else none ⦄ := by
  unfold open.Points.open
  split
  case isFalse c =>
    apply spec_bind (agree_refuses d need _ _ p.len (by simpa only [deref_val] using c))
    rintro _ rfl
    simp
  rename_i h
  obtain ⟨hd, h387, hs, -⟩ := id h
  apply spec_bind (agree_at d need _ _ p.len (by simpa only [deref_val] using h))
  rintro o ⟨o0, o1⟩
  simp only [deref_val] at o0 o1
  rw [← o1]
  cases o with
  | none => simp
  | some act =>
    obtain ⟨a0, a1⟩ := o0 act rfl
    simp only [branch_some, bind_tc_ok]
    apply spec_bind (value_at_spec d _ _ (alloc.vec.Vec.deref act) p.len 0#u16
      (by show _ < (alloc.vec.Vec.deref act).val.length; rw [deref_val]; omega) h387 (by simpa using hs) (by simpa using a1))
    intro v hv
    exact (spec_ok _).2 (by simpa [fv] using hv)

open Classical in
theorem show_at (p : open.Points) (f : Usize) (ys : Slice U16) :
    open.Points.show p f ys ⦃ r => r.map (fun m => m.val.map fun v => nats v.val) =
      if Decodable f.val (2 * f.val + 1) p.xs.val p.rows.val p.len.val then
        (agreed f.val (2 * f.val + 1) (fvs p.xs.val) (rowVals p.rows.val) p.len.val).map fun act =>
          ys.val.map fun y => residues (valueAt f.val (fvs p.xs.val) (rowVals p.rows.val) act p.len.val (fv y))
      else none ⦄ := by
  unfold open.Points.show
  have := usize_big
  have most : decode.MOST.val = 387 := by unfold decode.MOST; rfl
  by_cases h387 : 387 ≤ f.val
  · rw [if_pos (by scalar_tac), if_neg fun c => absurd c.2.1 (by omega)]; simp
  replace h387 : f.val < 387 := by omega
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨need, hn⟩
  split
  case isFalse c =>
    apply spec_bind (agree_refuses f need _ _ p.len (by simpa only [deref_val, hn, hi] using c))
    rintro _ rfl
    simp
  rename_i h
  have hs := h.2.2.1
  apply spec_bind (agree_at f need _ _ p.len (by simpa only [deref_val, hn, hi] using h))
  rintro o ⟨o0, o1⟩
  simp only [deref_val, hn, hi] at o0 o1
  rw [← o1]
  cases o with
  | none => simp
  | some act =>
    obtain ⟨a0, a1⟩ := o0 act rfl
    simp only [branch_some, bind_tc_ok]
    have hmax : ys.val.length ≤ Usize.max := by scalar_tac
    have l : open.Points.show_loop ⟨0#usize, ys.len⟩ p.xs p.rows p.len f ys act (alloc.vec.Vec.new _) ⦃ r =>
        r.val.map (fun v => nats v.val) = (List.range ys.len.val).map fun k =>
          residues (valueAt f.val (fvs p.xs.val) (rowVals p.rows.val) (nats act.val) p.len.val (fv ys.val[k]!)) ⦄ := by
      unfold open.Points.show_loop
      refine push_loop _ _ _ _ _ (by simp) ?_ ?_
      · intro k it it' x hk e hx
        unfold open.Points.show_loop.body
        simp only [e, bind_tc_ok]
        have hk' : k.val < ys.val.length := by simpa using hk
        step as ⟨y, hy⟩
        have ey : y = ys.val[k.val]! := by rw [hy]; simp_lists
        apply spec_bind (value_at_spec f _ _ (alloc.vec.Vec.deref act) p.len y
          (by show _ < (alloc.vec.Vec.deref act).val.length; rw [deref_val]; omega) h387 (by simpa using hs) (by simpa using a1))
        intro v hv
        step as ⟨x', hx'⟩
        exact ⟨v, x', by simpa only [deref_val, ey] using hv, rfl, hx'⟩
      · intro it it' x e
        unfold open.Points.show_loop.body
        simp only [e, bind_tc_ok]
        step*
    apply spec_bind l
    intro r hr
    refine (spec_ok _).2 ?_
    rw [Option.map_some, Option.map_some, Option.map_some, hr]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have : j < ys.val.length := by simpa using h2
    simp [this]

@[step] theorem slots_spec (f : Usize) (h : f.val < 3329) :
    open.slots f ⦃ r => nats r.val = (List.range (f.val + 1)).map (3328 - ·) ⦄ := by
  unfold open.slots
  have := usize_big
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  unfold open.slots_loop
  rw [← hn]
  refine push_loop _ _ _ _ _ (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' x hk e hx
    unfold open.slots_loop.body
    simp only [e, bind_tc_ok]
    have := P_val
    step as ⟨a, ha⟩
    have : a.val = 3329 := by rw [ha]; scalar_tac
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨u, hu⟩
    step as ⟨x', hx'⟩
    exact ⟨u, x', by rw [hu]; scalar_tac, rfl, hx'⟩
  · intro it it' x e
    unfold open.slots_loop.body
    simp only [e, bind_tc_ok]
    step*

theorem slots_vals {r : List U16} {f : ℕ} (hf : f < 3329) (h : nats r = (List.range (f + 1)).map (3328 - ·)) :
    Reduced r ∧ fvs r = (List.range (f + 1)).map fun k : ℕ => -((k : F) + 1) := by
  refine holds.1 (h.trans ?_)
  rw [residues, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k ≤ 3328 := by have := List.mem_range.1 hk; omega
  have : -((k : F) + 1) = ((3328 - k : ℕ) : F) := by
    rw [Nat.cast_sub hk', eq_sub_iff_add_eq, neg_add, neg_add_cancel_comm]; decide
  rw [Function.comp, this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

open Classical in
theorem list_at (p : open.Points) (f n : Usize)
    (hm : Decodable f.val (2 * f.val + 1) p.xs.val p.rows.val p.len.val → (f.val + 1) * p.len.val ≤ Usize.max) :
    open.Points.list p f n ⦃ r => r.map (fun v => nats v.val) =
      if Decodable f.val (2 * f.val + 1) p.xs.val p.rows.val p.len.val then
        (listed f.val (fvs p.xs.val) (rowVals p.rows.val) p.len.val n.val).map residues
      else none ⦄ := by
  unfold open.Points.list listed
  have := usize_big
  have most : decode.MOST.val = 387 := by unfold decode.MOST; rfl
  by_cases h387 : 387 ≤ f.val
  · rw [if_pos (by scalar_tac), if_neg fun c => absurd c.2.1 (by omega)]; simp
  rw [if_neg (by scalar_tac)]
  step as ⟨ys, hy⟩
  have hv := (slots_vals (by omega) hy).2
  apply spec_bind (show_at p f _)
  intro o ho
  split at ho
  case isFalse c => obtain rfl := Option.map_eq_none_iff.1 ho; simp [c]
  replace hm := hm ‹_›
  rw [if_pos ‹_›]
  generalize agreed f.val (2 * f.val + 1) (fvs p.xs.val) (rowVals p.rows.val) p.len.val = A at ho ⊢
  cases o with
  | none => obtain rfl := Option.map_eq_none_iff.1 ho.symm; simp
  | some rows =>
    obtain ⟨act, rfl, hr⟩ := Option.map_eq_some_iff.1 ho.symm
    generalize hV : valueAt f.val (fvs p.xs.val) (rowVals p.rows.val) act p.len.val = V at hr ⊢
    have lV (x : F) : (V x).length = p.len.val := by simp [← hV, valueAt]
    replace hr : rows.val.map (fun v => nats v.val) = (List.range (f.val + 1)).map fun k : ℕ => residues (V (-((k : F) + 1))) := by
      refine hr.symm.trans ?_
      rw [deref_val, show (fun y : U16 => residues (V (fv y))) = (fun x => residues (V x)) ∘ fv from rfl,
        ← List.map_map, show ys.val.map fv = _ from hv, List.map_map]; rfl
    have lr : rows.val.length = f.val + 1 := by simpa using congrArg List.length hr
    simp only [branch_some, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have l : open.Points.list_loop ⟨0#usize, i2⟩ rows (alloc.vec.Vec.with_capacity U16 i1) ⦃ r =>
        nats r.val = residues ((List.range (f.val + 1)).flatMap fun k : ℕ => V (-((k : F) + 1))) ⦄ := by
      unfold open.Points.list_loop
      refine index_loop _ (fun k (r : alloc.vec.Vec U16) => r.val.length = k * p.len.val ∧
        nats r.val = residues ((List.range k).flatMap fun k : ℕ => V (-((k : F) + 1)))) _ _ _ _ (by simp)
        (by simp [alloc.vec.Vec.with_capacity, nats, residues]) ?_ ?_
      · rintro k it it' x hk e ⟨g0, g1⟩
        unfold open.Points.list_loop.body
        simp only [e, bind_tc_ok]
        step as ⟨v, hv⟩
        have ev : nats v.val = residues (V (-((k.val : F) + 1))) := by
          have := List.getElem_of_eq hr (i := k.val) (by simp; omega)
          simpa [hv] using this
        have lv : v.val.length = p.len.val := (holds_length ev).trans (lV _)
        have : (k.val + 1) * p.len.val ≤ (f.val + 1) * p.len.val := Nat.mul_le_mul_right _ (by omega)
        apply spec_bind (extend_spec' core.clone.CloneU16 (fun _ => rfl) x _ (by rw [deref_val, g0, lv, ← Nat.add_one_mul]; omega))
        intro x' hx'
        rw [deref_val] at hx'
        refine (spec_ok _).2 ⟨_, rfl, by rw [hx', List.length_append, g0, lv, Nat.add_one_mul], ?_⟩
        rw [hx', List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [nats, residues, List.map_append] at g1 ev ⊢
        rw [g1, ev]
      · rintro it it' x e ⟨-, g1⟩
        unfold open.Points.list_loop.body
        simp only [e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hi2 ▸ g1⟩
    apply spec_bind l
    intro r hr'
    step as ⟨t, ht⟩
    rw [Option.map_some, Option.map_some, Option.map_some, ht, nats_take, hr', residues, residues, List.map_take, hV]
    congr 3
    show _ = List.flatMap _ (List.flatMap _ _)
    simp only [List.flatMap_assoc, List.flatMap_singleton]

/-! ## The first round of a long list -/

@[step] theorem columns_spec (f len : Usize) (h : f.val < Usize.max) :
    open.columns f len ⦃ r => r.val = columnsOf f.val len.val ⦄ := by
  unfold open.columns
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi, columnsOf]; rfl

@[step] theorem cut_spec (l : Slice U16) (k w : Usize) (h : k.val * w.val + w.val ≤ Usize.max) :
    open.cut l k w ⦃ r => r.val = (List.range w.val).map fun c => l.val.getD (k.val * w.val + c) 0#u16 ⦄ := by
  unfold open.cut
  step as ⟨z, hz, lz⟩
  unfold open.cut_loop
  refine spec_mono (write_loop alloc.vec.Vec.val _ (fun j v => v = l.val.getD (k.val * w.val + j) 0#u16) z _ w lz.ge ?_ ?_) ?_
  · intro c it it' x _ hc e h0 h1
    unfold open.cut_loop.body
    simp only [e, bind_tc_ok]
    have lx : x.val.length = w.val := h0.trans lz
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨u, hu⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨u, _, ?_, rfl, by rw [hb]; simp⟩
      rw [hu, ← hi3, ← hi4, List.getD_eq_getElem]
    · refine (spec_ok _).2 ⟨_, _, rfl, rfl, ?_⟩
      rw [List.getD_eq_default _ _ (by scalar_tac), show 0#u16 = x.val[c.val]! by rw [h1, hz]; simp [hc],
        getElem!_pos x.val _ (by omega), List.set_getElem_self]
  · intro it it' x e
    unfold open.cut_loop.body
    simp only [e, bind_tc_ok]
    step*
  · rintro r ⟨h0, h1, -⟩
    have lr : r.val.length = w.val := h0.trans lz
    apply List.ext_getElem (by simp [lr])
    intro j j1 j2
    rw [← getElem!_pos r.val j j1, h1 j (by simp) (by omega)]; simp

theorem lagrange_at (xs : List F) (x : F) (k : ℕ) (hk : k < xs.length) : (lagrange xs x)[k]! =
    (∏ l ∈ range xs.length with l ≠ k, (x - xs.getD l 0)) * (∏ l ∈ range xs.length with l ≠ k, (xs.getD k 0 - xs.getD l 0))⁻¹ := by
  rw [lagrange, getElem!_pos (List.ofFn _) k (by rwa [List.length_ofFn]), List.getElem_ofFn,
    ← prod_fin _ k hk fun l => x - xs.getD l 0, ← prod_fin _ k hk fun l => xs.getD k 0 - xs.getD l 0]
  simp [hk]

/-- At the points -1, ..., -(f + 1), Lagrange's weights are the values of the model's basis. -/
theorem lagrange_slots (f : ℕ) (x : F) (k : Fin (f + 1)) :
    (lagrange ((List.range (f + 1)).map fun k : ℕ => -((k : F) + 1)) x)[k.val]! = (_root_.Seed.Dealing.basis f k).eval x := by
  have at_ (l : ℕ) (hl : l < f + 1) : ((List.range (f + 1)).map fun k : ℕ => -((k : F) + 1)).getD l 0 = -((l : F) + 1) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hl)]; simp only [List.getElem_map, List.getElem_range]
  rw [lagrange_at _ _ _ (by simpa using k.isLt), List.length_map, List.length_range, ← prod_inv_distrib, ← prod_mul_distrib,
    _root_.Seed.Dealing.basis, Polynomial.eval_prod, ← filter_ne', ← prod_fin _ k.val k.isLt]
  refine prod_congr rfl fun l _ => ?_
  rw [at_ _ l.isLt, at_ _ k.isLt]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  congr 2 <;> ring

theorem through_slots {f : ℕ} (hf : f < 387) (l : List U16) (hl : Reduced l) (xs : Slice U16)
    (rows : Slice (alloc.vec.Vec U16)) (w : Usize) (x : U16) (hw : w.val = columnsOf f l.length)
    (hx : nats xs.val = (List.range (f + 1)).map (3328 - ·))
    (hr : rows.val.map (·.val) = (List.range (f + 1)).map fun k => (List.range w.val).map fun c => l.getD (k * w.val + c) 0#u16) :
    field.through xs rows w x ⦃ r => nats r.val = residues (sliceFor f (fvs l) (fv x)) ⦄ := by
  unfold field.through
  have := usize_big
  obtain ⟨x0, x1⟩ := slots_vals (by omega) hx
  have lx : xs.val.length = f + 1 := by simpa [nats] using congrArg List.length hx
  have lr : rows.val.length = f + 1 := by simpa using congrArg List.length hr
  have row (k : ℕ) (hk : k < f + 1) : rows.val[k]!.val = (List.range w.val).map fun c => l.getD (k * w.val + c) 0#u16 := by
    have := List.getElem_of_eq hr (i := k) (by simp; omega)
    rw [getElem!_pos rows.val k (by omega)]
    simpa using this
  have hs : Sent xs.val rows.val (0#usize.val + w.val) := by
    refine ⟨x0, by omega, by omega, fun r hr' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
    have := row k (by omega)
    rw [getElem!_pos rows.val k hk] at this
    refine ⟨by simp [alloc.vec.Vec.length, this], fun y hy => ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 (this ▸ hy)
    by_cases q : k * w.val + c < l.length
    · rw [List.getD_eq_getElem _ _ q]; exact hl _ (List.getElem_mem q)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  step as ⟨v, v0, v1⟩
  step as ⟨all, ha⟩
  replace ha : nats all.val = List.range (f + 1) := by rw [← lx]; simpa [nats] using ha
  have e1 : (List.range (f + 1)).map ((fvs xs.val).getD · 0) = fvs xs.val := by
    apply List.ext_getElem (by simp [fvs_length, lx])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]
  refine spec_mono (interp_spec (xs := xs.val) rows _ _ _ w (fv x) hs (fun i hi => ?_)
    (by have := congrArg List.length ha; simp [nats] at this ⊢; omega) (by scalar_tac) (by rwa [deref_val])
    (by rwa [deref_val, deref_val, ha, e1])) fun r h => ?_
  · have : i.val ∈ List.range (f + 1) := ha ▸ List.mem_map_of_mem (deref_val all ▸ hi)
    rw [lx]; exact List.mem_range.1 this
  · rw [h, deref_val, ha, sliceFor, fvs_length, ← hw, List.range_eq_range' (n := w.val)]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' : c < w.val := by simpa using hc
    rw [interp, e1, zip_sum _ _ _ (by simp [lagrange, fvs_length, lx]), List.length_range, ← Fin.sum_univ_eq_sum_range
      fun k => (lagrange (fvs xs.val) (fv x))[k]! * cell (rowVals rows.val) (List.range (f + 1))[k]! c]
    refine sum_congr rfl fun k _ => ?_
    rw [x1, lagrange_slots, show (List.range (f + 1))[k.val]! = k.val by simp [k.isLt], cell_eq _ _ _ (by omega), row _ k.isLt,
      fvs_getD, getElem!_pos (List.map _ _) c (by simpa using hc'), List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    rfl

theorem spread_at (n f : Usize) (readers l : Slice U16) (hf : f.val < 387) (hn : readers.val.Nodup)
    (hx : ∀ x ∈ readers.val, 1 ≤ x.val ∧ x.val ≤ n.val) (hl : Reduced l.val) (hm : packedLen (l.length + f.val) ≤ Usize.max) :
    open.spread n f readers l ⦃ r => r.val.map (fun v => nats v.val) = (List.range' 1 n.val).map fun j =>
      if j ∈ nats readers.val then pack12 (residues (sliceFor f.val (fvs l.val) j)) else [] ⦄ := by
  unfold open.spread
  have := usize_big
  step as ⟨w, hw⟩
  replace hw : w.val = columnsOf f.val l.val.length := by simpa using hw
  have hw1 : (f.val + 1) * w.val ≤ l.val.length + f.val := hw ▸ Nat.mul_div_le ..
  have hw2 : w.val ≤ l.val.length + f.val := hw ▸ Nat.div_le_self ..
  replace hm : packedLen (l.val.length + f.val) ≤ Usize.max := hm
  unfold packedLen at hm
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have l0 : open.spread_loop0 ⟨0#usize, i2⟩ l w (alloc.vec.Vec.with_capacity _ i1) ⦃ r => r.val.map (·.val) =
      (List.range i2.val).map fun k => (List.range w.val).map fun c => l.val.getD (k * w.val + c) 0#u16 ⦄ := by
    unfold open.spread_loop0
    refine push_loop _ _ _ _ _ (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' x hk e hx
      unfold open.spread_loop0.body
      simp only [e, bind_tc_ok]
      have : (k.val + 1) * w.val ≤ (f.val + 1) * w.val := Nat.mul_le_mul_right _ (by omega)
      apply spec_bind (cut_spec l k w (by rw [← Nat.add_one_mul]; omega))
      intro v hv
      step as ⟨x', hx'⟩
      exact ⟨v, x', hv, rfl, hx'⟩
    · intro it it' x e
      unfold open.spread_loop0.body
      simp only [e, bind_tc_ok]
      step*
  apply spec_bind l0
  intro rows hr
  rw [h2] at hr
  step as ⟨kept, hkept⟩
  step as ⟨xs, hxs⟩
  apply spec_bind (alloc.vec.from_elem_spec _ _ n (vec_clone _))
  rintro parts ⟨hp, lp⟩
  unfold open.spread_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8)) => y.val.length = n.val ∧ ∀ j < n.val, nats y.val[j]!.val =
    if 1 + j ∈ (nats readers.val).take k then pack12 (residues (sliceFor f.val (fvs l.val) (1 + j : ℕ))) else [])
    _ _ _ _ (by simp) ⟨lp, fun j hj => by simp [hp, hj, nats]⟩ ?_ ?_
  · rintro k it it' y hk e ⟨g0, g1⟩
    unfold open.spread_loop1.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < readers.val.length := by simpa using hk
    step as ⟨held, eh⟩
    obtain rfl : held = rows := eh.trans hkept
    step as ⟨x, ex⟩
    obtain ⟨x0, x1⟩ := hx x (ex ▸ List.getElem_mem _)
    apply spec_bind (through_slots hf l.val hl _ _ w x hw (by rwa [deref_val]) (by rwa [deref_val]))
    intro vs hv
    have lv : vs.val.length = w.val := by simpa [sliceFor, fvs_length, ← hw] using holds_length hv
    step as ⟨x', ex'⟩
    obtain rfl : x' = x := by rw [ex, ex']
    step as ⟨a, ha⟩
    have ea : a.val = x'.val := by rw [ha]; simp
    step as ⟨i, hi⟩
    have ei : 1 + i.val = x'.val := by omega
    have tk : (nats readers.val).take (k.val + 1) = (nats readers.val).take k.val ++ [x'.val] := by
      rw [List.take_succ_eq_append_getElem (by rwa [nats_length]), ex]; simp [nats]
    have fresh : x'.val ∉ (nats readers.val).take k.val := by
      have : ((nats readers.val).take (k.val + 1)).Nodup :=
        (hn.map fun _ _ => UScalar.eq_of_val_eq).sublist (List.take_sublist ..)
      rw [tk] at this
      exact fun c => (List.nodup_append.1 this).2.2 _ c _ (by simp) rfl
    step as ⟨v, back, hv0, hb⟩
    have ev : nats v.val = [] := by
      have := g1 i.val (by omega)
      rwa [ei, if_neg fresh, getElem!_pos y.val _ (by omega), ← hv0] at this
    have lv0 : v.val.length = 0 := by simpa [nats] using congrArg List.length ev
    apply spec_bind (pack_spec _ v (by rw [deref_val]; exact fun z hz => ((holds.1 hv).1 z hz).trans (by norm_num))
      (by show v.val.length + packedLen (alloc.vec.Vec.deref vs).val.length ≤ _; rw [deref_val, lv, lv0, packedLen]; omega))
    intro v1 hv1
    rw [ev, deref_val, hv, List.nil_append] at hv1
    have ey : (back v1).val = y.val.set i.val v1 := by rw [hb]; simp
    refine (spec_ok _).2 ⟨_, rfl, by simp [ey, g0], fun j hj => ?_⟩
    rw [tk]
    by_cases q : j = i.val
    · rw [q, ei, if_pos (by simp), show (back v1).val[i.val]! = v1 by rw [ey]; simp_lists, hv1]; rfl
    · rw [show (back v1).val[j]! = y.val[j]! by rw [ey]; simp_lists, g1 j hj]
      simp only [List.mem_append, List.mem_singleton, show 1 + j ≠ x'.val by omega, or_false]
  · rintro it it' y e ⟨g0, g1⟩
    unfold open.spread_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [g0]) fun j j1 j2 => ?_⟩
    have hj : j < y.val.length := by simpa using j1
    have := g1 j (by omega)
    rw [List.take_of_length_le (by simp [nats]), getElem!_pos y.val j hj] at this
    simpa using this

theorem packed_at (v : Slice U16) (hv : ∀ x ∈ v.val, x.val < 4096) (hl : packedLen v.length ≤ Usize.max) :
    open.packed v ⦃ r => nats r.val = pack12 (nats v.val) ⦄ := by
  unfold open.packed
  step as ⟨n, hn⟩
  refine spec_mono (pack_spec v _ hv (by simpa [alloc.vec.Vec.with_capacity] using hl)) fun r h => ?_
  simpa [alloc.vec.Vec.with_capacity, nats] using h

end Refine.Seed.Proof.Open

namespace Refine.Seed.Proof

open Refine.Seed Refine.Seed.Proof.Open

theorem decoder : Decoder := by
  refine ⟨fun d need xs rows len => ?_, value_at_spec⟩
  split
  · exact Aeneas.Std.WP.spec_mono (agree_at d need xs rows len ‹_›) fun _ hr => hr.2
  · exact Aeneas.Std.WP.spec_mono (agree_refuses d need xs rows len ‹_›) fun _ hr => hr ▸ rfl

theorem gathering : Gathering := ⟨add_at, of_bodies_at, of_parts_at⟩

theorem opening : Opening := ⟨open_at, show_at, list_at⟩

theorem spreading : Spreading := ⟨columns_spec, spread_at, packed_at⟩

theorem decoder_steps : DecoderSteps :=
  ⟨points_spec, first_difference_spec, misfit_spec, pivot_spec, scale_spec, subtract_spec, clear_spec, solve_spec,
    equation_spec, locator_spec, trusted_spec, survivors_spec, reduced_spec, distinct_spec, full_spec, slots_spec,
    cut_spec⟩

end Refine.Seed.Proof
