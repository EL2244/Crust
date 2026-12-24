import Refine.RangeKeys.Proof.Share
/-! # Loops that append, and the small functions of decode.rs -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow Refine.Mldsa

/-- A loop that appends one item in each turn. -/
theorem map_loop {T β : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (rd : T → β) (P : T → Prop) (g : ℕ → β) (n : Usize) (s : alloc.vec.Vec T) (h0 : ∀ x ∈ s.val, P x)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') →
      v.val.length = s.val.length + i.val → v.val.map rd = s.val.map rd ++ (List.range i.val).map g → (∀ x ∈ v.val, P x) →
      body (it, v) ⦃ r => ∃ y v', r = cont (it', v') ∧ v'.val = v.val ++ [y] ∧ rd y = g i.val ∧ P y ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.map rd = s.val.map rd ++ (List.range n.val).map g ∧ ∀ x ∈ r.val, P x ⦄ := by
  refine index_loop body (fun k v => v.val.map rd = s.val.map rd ++ (List.range k).map g ∧ ∀ x ∈ v.val, P x) _ _ _ s
    (by simp) ⟨by simp, h0⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hl : v.val.length = s.val.length + i.val := by simpa using congrArg List.length h1
    refine spec_mono (hs i it it' v hi e hl h1 h2) ?_
    rintro _ ⟨y, v', rfl, e1, e2, e3⟩
    refine ⟨_, rfl, by simp [e1, h1, e2, List.range_succ], fun x hx => ?_⟩
    rw [e1] at hx
    exact (List.mem_append.1 hx).elim (h2 x) fun h => (List.mem_singleton.1 h) ▸ e3
  · rintro it it' v e h
    exact spec_mono (hd it it' v e) fun _ h' => ⟨v, h', h⟩

/-- A loop that appends an item in the turns that pass a test. -/
theorem filter_loop {T β : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (rd : T → β) (p : ℕ → Bool) (g : ℕ → β) (n : Usize)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec T), i.val < n.val → nextOf it = ok (some i, it') → v.val.length ≤ i.val →
      body (it, v) ⦃ r => ∃ v', r = cont (it', v') ∧
        ((p i.val = true ∧ ∃ y, v'.val = v.val ++ [y] ∧ rd y = g i.val) ∨ (p i.val = false ∧ v' = v)) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new T) ⦃ r => r.val.map rd = ((List.range n.val).filter p).map g ⦄ := by
  refine index_loop body (fun k v => v.val.map rd = ((List.range k).filter p).map g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e h1
    have hl : v.val.length ≤ i.val := by
      have := congrArg List.length h1
      simp only [List.length_map] at this
      exact this ▸ (List.length_filter_le _ _).trans (by simp)
    refine spec_mono (hs i it it' v hi e hl) ?_
    rintro _ ⟨v', rfl, ⟨c, y, e1, e2⟩ | ⟨c, rfl⟩⟩
    · exact ⟨_, rfl, by simp [e1, h1, e2, List.range_succ, List.filter_append, c]⟩
    · exact ⟨_, rfl, by simp [h1, List.range_succ, List.filter_append, c]⟩
  · intro it it' v e h
    exact spec_mono (hd it it' v e) fun _ h' => ⟨v, h', h⟩

theorem take_eq_range {α : Type} [Inhabited α] (l : List α) {c : ℕ} (h : c ≤ l.length) :
    l.take c = (List.range c).map (l[·]!) := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp at h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, getElem!_pos l i (by omega)]
theorem map_eq_range {α β : Type} [Inhabited α] (l : List α) (f : α → β) :
    l.map f = (List.range l.length).map fun k => f l[k]! := by
  conv_lhs => rw [← List.take_length (l := l), take_eq_range l le_rfl]
  simp
theorem zipWith_eq_range {α β γ : Type} [Inhabited α] [Inhabited β] (f : α → β → γ) (a : List α) (b : List β)
    (h : a.length ≤ b.length) : List.zipWith f a b = (List.range a.length).map fun k => f a[k]! b[k]! := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp at h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, getElem!_pos a i (by omega),
    getElem!_pos b i (by omega)]
theorem fq_pick (l : List U32) (t : List ℕ) : fq (pick l t) = pick (fq l) t := by
  simp only [pick, fq_get]; simp only [fq, List.map_map]; rfl
theorem Red.pick {l : List U32} (h : Red l) (t : List ℕ) : Red (pick l t) := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact h.get k
@[simp] theorem pick_length {α : Type} [Inhabited α] (l : List α) (t : List ℕ) : (pick l t).length = t.length := by simp [pick]
theorem fq_map (l : List U32) : l.map (fun x => (x.val : Fq)) = fq l := rfl

@[step] theorem picked_spec (v : Slice U32) (pl : Slice Usize) (c : Usize) (hc : c.val ≤ pl.val.length)
    (hp : ∀ k ∈ pl.val, k.val < v.val.length) :
    decode.picked v pl c ⦃ r => r.val = pick v.val ((nats pl.val).take c.val) ⦄ := by
  unfold decode.picked decode.picked_loop
  refine spec_mono (map_loop _ id (fun _ => True) (fun k => v.val[(pl.val[k]!).val]!) c _ (by simp) ?_ ?_) ?_
  · intro i it it' o hi e hl _ _
    unfold decode.picked_loop.body
    simp only [e, bind_tc_ok]
    have ho : o.val.length < Usize.max := by simp at hl; scalar_tac
    step as ⟨k, hk⟩
    have hk' : k.val < v.val.length := hp k (hk ▸ List.getElem_mem _)
    step as ⟨a, ha⟩
    step as ⟨o', ho⟩
    refine ⟨a, o', rfl, ho, ?_⟩
    rw [getElem!_pos pl.val i.val (by omega), ← hk, getElem!_pos v.val k.val hk']
    exact ha
  · intro it it' o e
    unfold decode.picked_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h, -⟩
    rw [take_eq_range _ (by simpa using hc)]
    simp only [pick, nats_get, List.map_map, Function.comp_def]
    simpa only [List.map_id, show (alloc.vec.Vec.new U32).val = [] from rfl, List.nil_append] using h

@[step] theorem scaled_spec (row : Slice U32) (s : U32) (hr : Red row.val) (hs : s.val < q) :
    decode.scaled row s ⦃ r => Red r.val ∧ fq r.val = (fq row.val).map (· * (s.val : Fq)) ⦄ := by
  unfold decode.scaled decode.scaled_loop
  refine spec_mono (map_loop _ (fun x : U32 => (x.val : Fq)) (fun x => x.val < q) (fun k => (fq row.val)[k]! * s.val) row.len _
    (by simp) ?_ ?_) ?_
  · intro i it it' o hi e hl _ _
    unfold decode.scaled_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < row.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by simp at hl; scalar_tac
    step as ⟨a, ha⟩
    have ha' : a = row.val[i.val]! := by rw [ha, getElem!_pos row.val i.val hi']
    have ra : a.val < q := ha' ▸ hr.get _
    step with mul_spec as ⟨b, b0, b1⟩
    step as ⟨o', ho⟩
    exact ⟨b, o', rfl, ho, by rw [fq_get, ← ha']; exact b1, b0⟩
  · intro it it' o e
    unfold decode.scaled_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h, h'⟩
    refine ⟨h', ?_⟩
    rw [map_eq_range]
    simpa [fq_map] using h

@[step] theorem cleared_spec (row pivot : Slice U32) (col : Usize) (hr : Red row.val) (hp : Red pivot.val)
    (hc : col.val < row.val.length) (hl : row.val.length ≤ pivot.val.length) :
    decode.cleared row pivot col ⦃ r => Red r.val ∧
      fq r.val = List.zipWith (fun a p => a - (fq row.val)[col.val]! * p) (fq row.val) (fq pivot.val) ⦄ := by
  unfold decode.cleared decode.cleared_loop
  refine spec_mono (map_loop _ (fun x : U32 => (x.val : Fq)) (fun x => x.val < q)
    (fun k => (fq row.val)[k]! - (fq row.val)[col.val]! * (fq pivot.val)[k]!) row.len _ (by simp) ?_ ?_) ?_
  · intro i it it' o hi e hl' _ _
    unfold decode.cleared_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < row.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by simp at hl'; scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc'⟩
    have ha' : a = row.val[i.val]! := by rw [ha, getElem!_pos row.val i.val hi']
    have hb' : b = row.val[col.val]! := by rw [hb, getElem!_pos row.val col.val hc]
    have hc'' : c = pivot.val[i.val]! := by rw [hc', getElem!_pos pivot.val i.val (by omega)]
    have ra : a.val < q := ha' ▸ hr.get _
    have rb : b.val < q := hb' ▸ hr.get _
    have rc : c.val < q := hc'' ▸ hp.get _
    step with mul_spec as ⟨d, d0, d1⟩
    step with sub_spec as ⟨u, u0, u1⟩
    step as ⟨o', ho⟩
    exact ⟨u, o', rfl, ho, by rw [fq_get, fq_get, fq_get, ← ha', ← hb', ← hc'', ← d1]; exact u1, u0⟩
  · intro it it' o e
    unfold decode.cleared_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h, h'⟩
    refine ⟨h', ?_⟩
    rw [zipWith_eq_range _ _ _ (by simpa using hl)]
    simpa [fq_map] using h

theorem evaluate_cons (a : Fq) (l : Vals) (x : Fq) : evaluate (a :: l) x = evaluate l x * x + a := by
  simp [evaluate, Finset.sum_range_succ', Finset.sum_mul, pow_succ, mul_assoc]

@[step] theorem evaluate_spec (p : Slice U32) (x : U32) (hp : Red p.val) (hx : x.val < q) :
    decode.evaluate p x ⦃ r => r.val < q ∧ (r.val : Fq) = evaluate (fq p.val) x.val ⦄ := by
  unfold decode.evaluate decode.evaluate_loop
  refine index_loop _ (fun k (y : U32) => y.val < q ∧ (y.val : Fq) = evaluate ((fq p.val).drop (p.val.length - k)) x.val)
    _ _ _ _ (by simp) ⟨by decide, by simp [evaluate]⟩ ?_ ?_
  · rintro i it it' y hi e ⟨y0, y1⟩
    unfold decode.evaluate_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < p.val.length := by simpa using hi
    step with mul_spec as ⟨a, a0, a1⟩
    step as ⟨n1, hn1⟩
    step as ⟨n2, hn2⟩
    have e2 : n2.val = p.val.length - (i.val + 1) := by simp at hn1; omega
    step as ⟨c, hc⟩
    have hc' : c = p.val[n2.val]! := by rw [hc, getElem!_pos p.val n2.val (by omega)]
    have rc : c.val < q := hc' ▸ hp.get _
    step with add_spec as ⟨u, u0, u1⟩
    refine ⟨u, rfl, u0, ?_⟩
    have hd : (fq p.val).drop (p.val.length - (i.val + 1)) = (c.val : Fq) :: (fq p.val).drop (p.val.length - i.val) := by
      have lt : n2.val < (fq p.val).length := by rw [fq_length]; omega
      rw [← e2, List.drop_eq_getElem_cons lt, hc', ← fq_get, getElem!_pos (fq p.val) n2.val lt,
        show n2.val + 1 = p.val.length - i.val by omega]
    rw [hd, evaluate_cons, ← y1]
    exact u1.trans (by rw [a1])
  · rintro it it' y e ⟨y0, y1⟩
    unfold decode.evaluate_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, y0, by simpa using y1⟩
theorem nats_map {ty : UScalarTy} (l : List (UScalar ty)) : l.map (·.val) = nats l := rfl

@[step] theorem off_roots_spec (p x : Slice U32) (hp : Red p.val) (hx : Red x.val) :
    decode.off_roots p x ⦃ r => nats r.val =
      (List.range x.val.length).filter fun j => evaluate (fq p.val) (fq x.val)[j]! ≠ 0 ⦄ := by
  unfold decode.off_roots decode.off_roots_loop
  refine spec_mono (filter_loop _ (·.val) (fun j => evaluate (fq p.val) (fq x.val)[j]! ≠ 0) id x.len ?_ ?_) ?_
  · intro i it it' o hi e hl
    unfold decode.off_roots_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < x.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by scalar_tac
    step as ⟨a, ha⟩
    have ha' : a = x.val[i.val]! := by rw [ha, getElem!_pos x.val i.val hi']
    have ra : a.val < q := ha' ▸ hx.get _
    step as ⟨b, b0, b1⟩
    rw [fq_get, ← ha', ← b1]
    have z : (b.val : Fq) = 0 ↔ b.val = 0 := by simpa using cast_inj b0 (y := 0) (by decide)
    split
    · rename_i c
      step as ⟨o', ho'⟩
      exact ⟨o', rfl, .inl ⟨by simpa [z] using c, i, ho', rfl⟩⟩
    · rename_i c
      exact (spec_ok _).2 ⟨o, rfl, .inr ⟨by simpa [z] using c, rfl⟩⟩
  · intro it it' o e
    unfold decode.off_roots_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r h
    simpa only [nats_map, List.map_id, Slice.len_val] using h

@[simp] theorem lagrange_length (p : Vals) (x : Fq) : (lagrange p x).length = p.length := by simp [lagrange]

@[step] theorem on_curve_spec (x y : Slice U32) (f : Usize) (t : Slice Usize) (hx : Red x.val) (hy : Red y.val)
    (hl : y.val.length = x.val.length) (hf : f.val ≤ 63) (ht : f.val + 1 ≤ t.val.length)
    (hin : ∀ k ∈ t.val, k.val < x.val.length) :
    decode.on_curve x y f t ⦃ r => nats r.val = onCurve (fq x.val) (fq y.val) f.val (nats t.val) ⦄ := by
  unfold decode.on_curve decode.on_curve_loop
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  step as ⟨n', hn'⟩
  step as ⟨v, hv⟩
  have rb : Red b.val := hb ▸ hx.pick _
  have rv : Red v.val := hv ▸ hy.pick _
  have lb : b.val.length = f.val + 1 := by rw [hb]; simp; omega
  have lv : v.val.length = f.val + 1 := by rw [hv]; simp; omega
  refine spec_mono (filter_loop _ (·.val) (fun j => inner (lagrange (fq b.val) (fq x.val)[j]!) (fq v.val) = (fq y.val)[j]!)
    id x.len ?_ ?_) ?_
  · intro i it it' o hi e hl'
    unfold decode.on_curve_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < x.val.length := by simpa using hi
    have ho : o.val.length < Usize.max := by scalar_tac
    step as ⟨a, ha⟩
    have ha' : a = x.val[i.val]! := by rw [ha, getElem!_pos x.val i.val hi']
    have ra : a.val < q := ha' ▸ hx.get _
    apply spec_bind (lagrange_spec _ a (by simpa using rb) ra)
    rintro w ⟨w0, w1⟩
    have lw : w.val.length = f.val + 1 := by simpa [lb] using congrArg List.length w1
    apply spec_bind (inner_spec _ _ (by simpa using w0) (by simpa using rv) (by simp [lw, lv]) (by simp [lw]; omega))
    rintro s ⟨s0, s1⟩
    step as ⟨c, hc⟩
    have hc' : c = y.val[i.val]! := by rw [hc, getElem!_pos y.val i.val (by omega)]
    have rc : c.val < q := hc' ▸ hy.get _
    simp only [deref_val] at w1 s1
    rw [fq_get, fq_get, ← ha', ← hc', ← w1, ← s1]
    have z := cast_inj s0 rc
    split
    · rename_i c'
      step as ⟨o', ho'⟩
      exact ⟨o', rfl, .inl ⟨by simp [c'], i, ho', rfl⟩⟩
    · rename_i c'
      exact (spec_ok _).2 ⟨o, rfl, .inr ⟨by simpa [z] using fun h => c' (UScalar.eq_of_val_eq h), rfl⟩⟩
  · intro it it' o e
    unfold decode.on_curve_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · intro r h
    simpa only [nats_map, List.map_id, Slice.len_val, hb, hv, fq_pick, hn, hn', onCurve, fq_length] using h

@[step] theorem equation_spec (x y : U32) (f e : Usize) (hx : x.val < q) (hy : y.val < q) (h : e.val + f.val ≤ 1000) :
    decode.equation x y f e ⦃ r => Red r.val ∧ fq r.val = equation x.val y.val f.val e.val ⦄ := by
  unfold decode.equation decode.equation_loop0 decode.equation_loop1
  step as ⟨r0, h0⟩
  step as ⟨n, hn⟩
  have h0' : r0.val = [1#u32] := by simpa using h0
  apply spec_bind (map_loop _ (fun x : U32 => (x.val : Fq)) (fun x => x.val < q) (fun k => (x.val : Fq) ^ (k + 1)) n r0
    (by simp [h0']) ?_ ?_)
  · rintro r1 ⟨e1, p1⟩
    have e1' : fq r1.val = (List.range (e.val + f.val + 1)).map ((x.val : Fq) ^ ·) := by
      rw [← fq_map, e1, h0', hn, List.range_succ_eq_map]; simp [Function.comp_def]
    have l1 : r1.val.length = e.val + f.val + 1 := by simpa using congrArg List.length e1'
    have pw : ∀ (v : List U32) (u : Vals) (k : ℕ), k ≤ e.val + f.val → fq v = fq r1.val ++ u →
        ((v[k]!).val : Fq) = (x.val : Fq) ^ k := fun v u k hk hv => by
      rw [← fq_get, hv, e1', getElem!_pos _ k (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    apply spec_bind (map_loop _ (fun x : U32 => (x.val : Fq)) (fun x => x.val < q)
      (fun k => -((y.val : Fq) * (x.val : Fq) ^ k)) e r1 p1 ?_ ?_)
    · rintro r2 ⟨e2, p2⟩
      have l2 : r2.val.length = e.val + f.val + 1 + e.val := by simpa [l1] using congrArg List.length e2
      step as ⟨a, ha⟩
      have ha' : a = r2.val[e.val]! := by rw [ha, getElem!_pos r2.val e.val (by omega)]
      have ra : a.val < q := ha' ▸ Red.get p2 _
      step with mul_spec as ⟨b, b0, b1⟩
      step as ⟨r3, h3⟩
      refine ⟨h3 ▸ Red.append p2 (by simpa [Red] using b0), ?_⟩
      have := pw r2.val _ e.val (by omega) e2
      rw [h3, fq_append, ← fq_map r2.val, e2, fq_map, e1', equation, ← this, ← ha']
      exact congrArg _ (congrArg (· :: []) b1)
    · intro i it it' o hi en hl h1 h2
      unfold decode.equation_loop1.body
      simp only [en, bind_tc_ok]
      step as ⟨a, ha⟩
      have ha' : a = o.val[i.val]! := by rw [ha, getElem!_pos o.val i.val (by omega)]
      have ra : a.val < q := ha' ▸ Red.get h2 _
      step with mul_spec as ⟨b, b0, b1⟩
      apply spec_bind (sub_spec 0#u32 b (by decide) b0)
      rintro c ⟨c0, c1⟩
      step as ⟨o', ho'⟩
      refine ⟨c, o', rfl, ho', ?_, c0⟩
      rw [← pw o.val _ i.val (by omega) h1, ← ha']
      exact c1.trans (by rw [b1]; simp)
    · intro it it' o en
      unfold decode.equation_loop1.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · intro i it it' o hi en hl h1 h2
    unfold decode.equation_loop0.body
    simp only [en, bind_tc_ok]
    simp only [h0', List.length_singleton] at hl
    step as ⟨a, ha⟩
    have ha' : a = o.val[i.val]! := by rw [ha, getElem!_pos o.val i.val (by omega)]
    have ra : a.val < q := ha' ▸ Red.get h2 _
    step with mul_spec as ⟨b, b0, b1⟩
    step as ⟨o', ho'⟩
    refine ⟨b, o', rfl, ho', ?_, b0⟩
    have : (a.val : Fq) = (x.val : Fq) ^ i.val := by
      have h3 : fq o.val = (List.range (i.val + 1)).map ((x.val : Fq) ^ ·) := by
        rw [← fq_map, h1, h0', List.range_succ_eq_map]; simp [Function.comp_def]
      rw [ha', ← fq_get, h3, getElem!_pos _ i.val (by simp)]; simp
    exact b1.trans (by rw [pow_succ]; exact congrArg (· * _) this)
  · intro it it' o en
    unfold decode.equation_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.RangeKeys
