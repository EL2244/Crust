import Refine.Ogive.Proof.Circuit.Make
/-! # One step: a wire, a random wire, a sum and a gate -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

theorem IsProgram.ops (h : IsProgram x c) : x.ops.val.map opOf = c.ops := congrArg Program.ops h.1
theorem IsProgram.layer (h : IsProgram x c) : nats x.layer.val = c.layer := congrArg Program.layer h.1
theorem IsProgram.rands (h : IsProgram x c) : x.fresh.val = c.rands := congrArg Program.rands h.1
theorem IsProgram.gates (h : IsProgram x c) : nats x.gates.val = c.gates := congrArg Program.gates h.1
theorem IsProgram.masks (h : IsProgram x c) : nats x.masks.val = c.masks := congrArg Program.masks h.1
theorem IsProgram.verdicts (h : IsProgram x c) : nats x.verdicts.val = c.verdicts := congrArg Program.verdicts h.1
theorem IsProgram.size (h : IsProgram x c) : x.ops.val.length = c.ops.length := by rw [← h.ops, List.length_map]

namespace Circ
theorem usize_max (a b : Usize) : core.cmp.Ord.max.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = max a.val b.val ⦄ :=
  spec_mono (core.cmp.Ord.max.trait_default_Usize.spec a b) fun _ h => by rw [h]; simp

theorem push_raw (x : circuit.Program) (op : circuit.Op) (l : Usize) (h : x.ops.val.length < 2 ^ 31) (h' : x.layer.val.length < 2 ^ 31) :
    circuit.Program.push x op l ⦃ r => r.1.val = x.ops.val.length ∧ ∃ v w, r.2 = { x with ops := v, layer := w } ∧
      v.val = x.ops.val ++ [op] ∧ w.val = x.layer.val ++ [l] ⦄ := by
  unfold circuit.Program.push
  refine spec_bind (push_at _ _ h) fun v hv => spec_bind (push_at _ _ h') fun w hw => ?_
  have : (alloc.vec.Vec.len v).val = x.ops.val.length + 1 := by rw [vec_len_val, hv]; simp
  step as ⟨i, hi⟩
  exact ⟨by omega, v, w, rfl, hv, hw⟩
theorem layers_snoc (c : Program) (op l r g) :
    Program.layers { c with ops := c.ops ++ [op], layer := c.layer ++ [l], rands := r, gates := g } = max c.layers l := by
  simp [Program.layers, List.foldl_append]
theorem _root_.Refine.Ogive.Program.Formed.le_layers (h : c.Formed) {y : ℕ} (hy : y < c.ops.length) : c.layer[y]! ≤ c.layers := by
  have := h.layer
  exact (le_foldl_max c.layer 0).2 _ (by rw [getElem!_pos c.layer y (by omega)]; exact List.getElem_mem _)
theorem _root_.Refine.Ogive.Program.Formed.le_gates (h : c.Formed) {y : ℕ} (hy : y < c.ops.length) : c.layer[y]! ≤ c.gates.length := by
  have := h.layer
  exact h.low _ (by rw [getElem!_pos c.layer y (by omega)]; exact List.getElem_mem _)

/-- A step that is no gate, in a layer that exists. -/
theorem plain_spec (h : IsBuilt x c) (hs : c.ops.length < 2048) (f : Usize) (op : circuit.Op) (l : Usize) (hf : c.rands ≤ f.val ∧ f.val ≤ c.rands + 1)
    (hl : l.val ≤ c.layers ∧ l.val ≤ c.gates.length)
    (ho : Reads { c with ops := c.ops ++ [opOf op], layer := c.layer ++ [l.val], rands := f.val, gates := c.gates } c.ops.length (opOf op)) :
    circuit.Program.push { x with fresh := f } op l ⦃ Ran (fun c => Make.wire (opOf op) l.val { c with rands := f.val }) c 1
      fun r b c' => IsWire r b c' ∧ c'.layer[b]! = l.val ⦄ := by
  obtain ⟨h, k⟩ := h
  have e1 := h.size; have e2 := congrArg List.length h.layer; have e3 := k.layer
  simp only [nats_length] at e2
  refine spec_mono (push_raw _ op l (by show x.ops.val.length < _; omega) (by show x.layer.val.length < _; omega)) ?_
  rintro ⟨i, y⟩ ⟨hi, v, w, rfl, hv, hw⟩
  refine ⟨c.ops.length, { c with ops := c.ops ++ [opOf op], layer := c.layer ++ [l.val], rands := f.val, gates := c.gates }, rfl,
    ⟨⟨?_, ?_, h.2.2⟩, k.push _ _ _ _ hf (.inl ⟨rfl, hl.2⟩) ho⟩, grows_push .., ⟨hi.trans e1, by simp⟩, ?_⟩
  · simp only [programOf, hv, hw, List.map_append, nats_append, h.ops, h.layer, h.gates, h.masks, h.verdicts]; rfl
  · rw [layers_snoc, max_eq_left hl.1]; exact h.2.1
  · rw [← e3]; exact snoc_last ..
theorem random_spec (h : IsBuilt x c) (hs : c.ops.length < 2048) :
    circuit.Program.random x ⦃ Ran Make.rand c 1 fun r b c' => IsWire r b c' ∧ c'.layer[b]! = 0 ⦄ := by
  have := h.1.rands; have := h.2.counts; have := usize_big; have e3 := h.2.layer
  unfold circuit.Program.random
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have ej : j.val = c.rands := by omega
  have ei : i.val = c.rands + 1 := by omega
  refine spec_mono (plain_spec h hs i (.Fresh j) 0#usize (by omega) (by simp) ⟨by show j.val < i.val; omega, ?_⟩) ?_
  · show (c.layer ++ [_])[c.ops.length]! = 0
    rw [← e3]; exact snoc_last ..
  · rintro r ⟨b, c', e, k⟩
    refine ⟨b, c', ?_, k⟩
    rw [← e]; simp only [opOf, ej, ei]; rfl
theorem only_spec (h : IsBuilt x c) (hs : c.ops.length < 2048) (y g : Usize) {y' g' : ℕ} (ey : y.val = y') (eg : g.val = g') (hy : y' < c.ops.length)
    (h0 : c.layer[y']! = 0) : circuit.Program.push x (.Only y g) 0#usize ⦃ Ran (Make.wire (.only y' g') 0) c 1 IsWire ⦄ := by
  have e3 := h.2.layer
  subst ey eg
  refine spec_mono (plain_spec h hs x.fresh (.Only y g) 0#usize (by rw [h.1.rands]; omega) (by simp) ⟨hy, ?_⟩) ?_
  · show (c.layer ++ [_])[y.val]! ≤ _
    rw [snoc_left _ _ (by omega), h0]; exact Nat.zero_le _
  · rintro r ⟨b, c', e, k1, k2, k3, -⟩
    refine ⟨b, c', ?_, k1, k2, k3⟩
    rw [← e, h.1.rands]; rfl

theorem fold_take (l : List ℕ) (f : ℕ → ℕ) {i : ℕ} (h : i < l.length) :
    ((l.take (i + 1)).map f).foldl max 0 = max (((l.take i).map f).foldl max 0) (f l[i]!) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l i h, List.map_append, List.foldl_append]; rfl
theorem top_bounds (h : c.Formed) {l : List ℕ} (hl : c.Has l) : (l.map (c.layer[·]!)).foldl max 0 ≤ c.layers ∧
    (l.map (c.layer[·]!)).foldl max 0 ≤ c.gates.length ∧ ∀ y ∈ l, c.layer[y]! ≤ (l.map (c.layer[·]!)).foldl max 0 := by
  refine ⟨(foldl_max_le ..).2 ⟨Nat.zero_le _, ?_⟩, (foldl_max_le ..).2 ⟨Nat.zero_le _, ?_⟩, fun y hy =>
    (le_foldl_max _ 0).2 _ (List.mem_map_of_mem hy)⟩ <;> intro z hz <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  · exact h.le_layers (hl y hy)
  · exact h.le_gates (hl y hy)
theorem words_to_vec (s : Slice Usize) : alloc.slice.Slice.to_vec core.clone.CloneUsize s ⦃ r => r.val = s.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun r h => by rw [h]; rfl
theorem sum_spec (h : IsBuilt x c) (hs : c.ops.length < 2048) (s : Slice Usize) {l : List ℕ} (el : nats s.val = l) (hl : c.Has l) :
    circuit.Program.sum x s ⦃ Ran (Make.sum l) c 1 IsWire ⦄ := by
  have e3 := h.2.layer
  have len : s.val.length = l.length := by rw [← el, nats_length]
  unfold circuit.Program.sum circuit.Program.sum_loop
  refine spec_bind (index_loop _ (fun k (m : Usize) => m.val = ((l.take k).map (c.layer[·]!)).foldl max 0)
    (fun r => r.1 = x ∧ r.2.val = (l.map (c.layer[·]!)).foldl max 0) _ _ _ (by simp) rfl ?_ ?_) ?_
  · intro i it it' m hi e hm
    have hi : i.val < l.length := by simpa [len] using hi
    simp only [circuit.Program.sum_loop.body, e, bind_tc_ok]
    refine spec_bind (word_slice s el i rfl hi) fun y hy => spec_bind (word_read _ h.1.layer y hy (by have := hl.get hi; omega)) fun z hz =>
      spec_bind (usize_max _ _) fun r hr => (spec_ok _).2 ⟨r, rfl, by rw [hr, hm, hz, fold_take _ _ hi]⟩
  · intro it it' m e hm
    simp only [circuit.Program.sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [hm, List.take_of_length_le (by simp [len])]⟩
  rintro ⟨y, m⟩ ⟨rfl, hm⟩
  dsimp only at hm ⊢
  obtain ⟨b1, b2, b3⟩ := top_bounds h.2 hl
  refine spec_bind (words_to_vec s) fun v hv => ?_
  have ev : nats v.val = l := by rw [hv, el]
  refine spec_mono (plain_spec h hs y.fresh (.Sum v) m (by rw [h.1.rands]; omega) (by omega) ?_) ?_
  · intro z hz
    rw [ev] at hz
    refine ⟨hl z hz, ?_⟩
    show (c.layer ++ [_])[z]! ≤ (c.layer ++ [_])[c.ops.length]!
    rw [snoc_left _ _ (by have := hl z hz; omega), ← e3, snoc_last, hm]; exact b3 z hz
  · rintro r ⟨b, c', e, k1, k2, k3, -⟩
    refine ⟨b, c', ?_, k1, k2, k3⟩
    rw [← e, h.1.rands, opOf, ev, hm]; rfl

/-- Both factors of each product. -/
abbrev flat (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun y => [y.1, y.2]
theorem pairs_to_vec (s : Slice (Array Usize 2#usize)) :
    alloc.slice.Slice.to_vec (core.clone.CloneArray 2#usize core.clone.CloneUsize) s ⦃ r => r.val = s.val ⦄ := by
  refine spec_mono (alloc.slice.Slice.to_vec_spec _ s fun a _ => ?_) fun r h => by rw [h]; rfl
  obtain ⟨r, e, k⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize a fun _ _ => rfl)
  exact e.trans (congrArg ok k.symm)
theorem factor_read (s : Slice (Array Usize 2#usize)) {l : List (ℕ × ℕ)} (el : s.val.map factorsOf = l) (i : Usize) (hi : i.val < l.length) :
    Slice.index_usize s i ⦃ a => factorsOf a = l[i.val]! ⦄ := by
  subst el
  rw [List.length_map] at hi
  refine spec_mono (slice_read s i hi) fun a e => ?_
  rw [e, getElem!_pos s.val _ hi, getElem!_pos _ _ (by simpa using hi), List.getElem_map]
theorem first_read (a : Array Usize 2#usize) : Array.index_usize a 0#usize ⦃ r => r.val = (factorsOf a).1 ⦄ :=
  spec_mono (array_read a 0#usize (by simp)) fun r e => by rw [e]; rfl
theorem second_read (a : Array Usize 2#usize) : Array.index_usize a 1#usize ⦃ r => r.val = (factorsOf a).2 ⦄ :=
  spec_mono (array_read a 1#usize (by simp)) fun r e => by rw [e]; rfl
theorem dot_spec (h : IsBuilt x c) (hs : c.ops.length < 2048) (s : Slice (Array Usize 2#usize)) {l : List (ℕ × ℕ)} (el : s.val.map factorsOf = l)
    (hl : c.Has (flat l)) (h9 : l.length ≤ 9) :
    circuit.Program.dot x s ⦃ Ran (Make.dot l) c 1 fun r b c' => IsWire r b c' ∧ 1 ≤ c'.layers ⦄ := by
  have e3 := h.2.layer; have := usize_big; have hc := h.2.counts
  have len : s.val.length = l.length := by rw [← el, List.length_map]
  have mem {y} (hy : y ∈ l) : y.1 ∈ flat l ∧ y.2 ∈ flat l := by
    constructor <;> exact List.mem_flatMap.2 ⟨y, hy, by simp⟩
  unfold circuit.Program.dot circuit.Program.dot_loop
  refine spec_bind (index_loop _ (fun k (m : Usize) => m.val = ((flat (l.take k)).map (c.layer[·]!)).foldl max 0)
    (fun r => r.1 = x ∧ r.2.val = ((flat l).map (c.layer[·]!)).foldl max 0) _ _ _ (by simp) rfl ?_ ?_) ?_
  · intro i it it' m hi e hm
    have hi : i.val < l.length := by simpa [len] using hi
    have hy : l[i.val]! ∈ l := by rw [getElem!_pos l _ hi]; exact List.getElem_mem _
    have y1 := hl _ (mem hy).1; have y2 := hl _ (mem hy).2
    simp only [circuit.Program.dot_loop.body, e, bind_tc_ok]
    refine spec_bind (factor_read s el i hi) fun a ha => spec_bind (first_read a) fun u hu =>
      spec_bind (word_read _ h.1.layer u (hu.trans (congrArg _ ha)) (by omega)) fun z hz => spec_bind (usize_max _ _) fun r hr =>
      spec_bind (factor_read s el i hi) fun a' ha' => spec_bind (second_read a') fun u' hu' =>
      spec_bind (word_read _ h.1.layer u' (hu'.trans (congrArg _ ha')) (by omega)) fun z' hz' => spec_bind (usize_max _ _) fun r' hr' =>
      (spec_ok _).2 ⟨r', rfl, ?_⟩
    rw [hr', hr, hm, hz, hz', List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos l _ hi]
    simp only [flat, List.flatMap_append, List.map_append, List.foldl_append]; rfl
  · intro it it' m e hm
    simp only [circuit.Program.dot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [hm, List.take_of_length_le (by simp [len])]⟩
  rintro ⟨y, m⟩ ⟨rfl, hm⟩
  dsimp only at hm h ⊢
  obtain ⟨b1, b2, b3⟩ := top_bounds h.2 hl
  obtain ⟨h, k⟩ := h
  have e1 := h.size; have e2 := congrArg List.length h.layer; have e4 := congrArg List.length h.gates
  simp only [nats_length] at e2 e4
  step as ⟨m1, hm1⟩
  refine spec_bind (usize_max _ _) fun t ht => spec_bind (pairs_to_vec s) fun v hv => ?_
  step as ⟨m2, hm2⟩
  refine spec_bind (push_raw _ _ m2 (by show y.ops.val.length < _; omega) (by show y.layer.val.length < _; omega)) ?_
  rintro ⟨i, z⟩ ⟨hi, o, w, rfl, ho, hw⟩
  dsimp only at hi ho hw ⊢
  refine spec_bind (push_at y.gates i (by omega)) fun g hg => (spec_ok _).2 ?_
  have ev : v.val.map factorsOf = l := by rw [hv, el]
  refine ⟨c.ops.length, { c with ops := c.ops ++ [.dot l], layer := c.layer ++ [m2.val], rands := c.rands, gates := c.gates ++ [c.ops.length] },
    by rw [hm2, hm]; rfl, ⟨⟨?_, ?_, h.2.2⟩, k.push _ _ _ _ (by omega) (.inr ⟨rfl, rfl, by omega⟩) ⟨h9, by simp, fun p hp => ?_⟩⟩,
    grows_push .., ⟨hi.trans e1, by simp⟩, by rw [layers_snoc]; omega⟩
  · simp only [programOf, ho, hw, hg, List.map_append, nats_append, h.ops, h.layer, h.gates, h.masks, h.verdicts, h.rands]
    simp [opOf, ev, nats, hi, e1]
  · rw [layers_snoc, ← h.2.1]; show t.val = _; omega
  · have y1 := hl _ (mem hp).1; have y2 := hl _ (mem hp).2
    have z1 := b3 _ (mem hp).1; have z2 := b3 _ (mem hp).2
    refine ⟨y1, y2, ?_, ?_⟩
    · show (c.layer ++ [_])[p.1]! < (c.layer ++ [_])[c.ops.length]!
      rw [snoc_left _ _ (by omega), ← e3, snoc_last]; omega
    · show (c.layer ++ [_])[p.2]! < (c.layer ++ [_])[c.ops.length]!
      rw [snoc_left _ _ (by omega), ← e3, snoc_last]; omega
end Circ
end Refine.Ogive
