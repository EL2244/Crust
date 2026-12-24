import Refine.Ogive.Proof.Circuit.Number
/-! # The masks and the tables of Kit -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

theorem has_up {a b : Program} {l : List ℕ} (h : a.Has l) (k : a.ops.length ≤ b.ops.length) : b.Has l := fun y hy => (h y hy).trans_le k
/-- The masks and the verdicts change, and name wires that exist. -/
theorem IsBuilt.ends (h : IsBuilt x c) (u v : alloc.vec.Vec Usize) {m w : List ℕ} (eu : nats u.val = m) (ev : nats v.val = w)
    (hm : c.Has m) (hw : c.Has w) : IsBuilt { x with masks := u, verdicts := v } { c with masks := m, verdicts := w } := by
  refine ⟨⟨?_, h.1.2.1, h.1.2.2⟩, h.2.layer, h.2.low, h.2.counts, fun i hi => ?_, h.2.gates, fun y hy => ?_⟩
  · simp only [programOf, h.1.ops, h.1.layer, h.1.rands, h.1.gates, eu, ev]
  · have := h.2.reads i hi
    revert this
    show c.Reads i c.ops[i]! → Reads _ i c.ops[i]!
    cases c.ops[i]! <;> exact id
  · rcases List.mem_append.1 hy with k | k
    exacts [hm y k, hw y k]
theorem IsBuilt.hasMasks (h : IsBuilt x c) : c.Has c.masks := fun y hy => h.2.ends y (List.mem_append_left _ hy)
theorem IsBuilt.hasVerdicts (h : IsBuilt x c) : c.Has c.verdicts := fun y hy => h.2.ends y (List.mem_append_right _ hy)
theorem words_from (v : alloc.vec.Vec Usize) {l : List ℕ} (h : nats v.val = l) (a : Usize) (ha : a.val ≤ l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Usize) v { start := a } ⦃ s => nats s.val = l.drop a.val ⦄ := by
  subst h
  unfold alloc.vec.Vec.index
  refine spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ v.slice (by rw [nats_length] at ha; exact ha)) fun s hs => ?_
  rw [hs.1]; exact List.map_drop ..
theorem words_to (v : alloc.vec.Vec Usize) {l : List ℕ} (h : nats v.val = l) (a : Usize) (ha : a.val ≤ l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Usize) v { «end» := a } ⦃ s => nats s.val = l.take a.val ⦄ := by
  subst h
  unfold alloc.vec.Vec.index
  refine spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨a⟩ v.slice (by rw [nats_length] at ha; exact ha)) fun s hs => ?_
  rw [hs.1, List.slice, List.drop_zero, Nat.sub_zero]; exact List.map_take ..
theorem has_sub {l m : List ℕ} (h : c.Has l) (k : m ⊆ l) : c.Has m := fun y hy => h y (k hy)

/-- One carry of line 7. -/
def carryOf (r : List ℕ) (j : ℕ) : Make ℕ := do
  let x ← Make.wire (.only r[j]! 0) 0; let y ← Make.wire (.only r[j]! 1) 0; let z ← Make.wire (.only r[j]! 2) 0
  Make.sum [← Make.dot [(← Make.sum [x, z], ← Make.sum [y, z])], z]
theorem carries_spec (h : IsBuilt x c) (masks : alloc.vec.Vec Usize) {r : List ℕ} (er : nats masks.val = r) (hr : c.Has r) (flat : Flat c r)
    (n : Usize) (hn : n.val ≤ r.length) (hs : c.ops.length + 7 * n.val ≤ 2048) :
    circuit.Program.masked_loop ⟨0#usize, n⟩ x masks (alloc.vec.Vec.new Usize) ⦃ y =>
      Ran (Make.each 0 n.val (carryOf r)) c (7 * n.val) (AreWires n.val) (y.2, y.1) ⦄ := by
  unfold circuit.Program.masked_loop
  refine each_loop _ (carryOf r) c (fun k (s : circuit.Program × alloc.vec.Vec Usize) t c' =>
    IsBuilt s.1 c' ∧ c.Grows c' (7 * k) ∧ AreWires k s.2 t c') _ _ rfl _ ⟨h, .refl c, rfl, rfl, has_nil _⟩ ?_ ?_
  · rintro i it it' ⟨y, out⟩ t c0 hi e ⟨h0, g0, a1, a2, a3⟩
    have := g0.size
    have lt : i.val < r.length := by omega
    have mem : r[i.val]! ∈ r := by rw [getElem!_pos r _ lt]; exact List.getElem_mem _
    have w0 := hr.get lt
    simp only [circuit.Program.masked_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (word_read masks er i rfl lt) fun u hu => ?_
    refine ran_bind (only_spec h0 (by omega) u 0#usize (g' := 0) hu rfl (by omega) (flat.grow hr h.2 g0 _ mem)) fun a y1 a' c1 e1 h1 g1 ⟨p1, q1⟩ => ?_
    have := g1.size
    refine spec_bind (word_read masks er i rfl lt) fun u hu => ?_
    refine ran_bind (only_spec h1 (by omega) u 1#usize (g' := 1) hu rfl (by omega) (flat.grow hr h.2 (g0.trans g1) _ mem))
      fun b y2 b' c2 e2 h2 g2 ⟨p2, q2⟩ => ?_
    have := g2.size
    refine spec_bind (word_read masks er i rfl lt) fun u hu => ?_
    refine ran_bind (only_spec h2 (by omega) u 2#usize (g' := 2) hu rfl (by omega) (flat.grow hr h.2 ((g0.trans g1).trans g2) _ mem))
      fun d y3 d' c3 e3 h3 g3 ⟨p3, q3⟩ => ?_
    have := g3.size
    refine spec_bind (array_read _ 0#usize (by simp)) fun u hu => ?_
    refine ran_bind (sum2 h3 (by omega) u d (a := a') (by rw [hu]; exact p1) p3 (by omega) q3) fun f y4 f' c4 e4 h4 g4 ⟨p4, q4⟩ => ?_
    have := g4.size
    refine spec_bind (array_read _ 1#usize (by simp)) fun u hu => ?_
    refine ran_bind (sum2 h4 (by omega) u d (a := b') (by rw [hu]; exact p2) p3 (by omega) (by omega)) fun k y5 k' c5 e5 h5 g5 ⟨p5, q5⟩ => ?_
    have := g5.size
    refine ran_bind (dot1 h5 (by omega) f k p4 p5 (by omega) q5) fun m y6 m' c6 e6 h6 g6 ⟨⟨p6, q6⟩, _⟩ => ?_
    have := g6.size
    refine ran_bind (sum2 h6 (by omega) m d p6 p3 q6 (by omega)) fun z y7 z' c7 e7 h7 g7 ⟨p7, q7⟩ => ?_
    have g := g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g7)))))
    exact spec_bind (word_push out a1 z p7 (by omega)) fun o ho => (spec_ok _).2 ⟨(y7, o), z', c7, rfl,
      by rw [carryOf, Make.bind_eq e1, Make.bind_eq e2, Make.bind_eq e3, Make.bind_eq e4, Make.bind_eq e5, Make.bind_eq e6]; exact e7,
      h7, (g0.trans g).mono (by omega), ho, by simp [a2], (a3.grow g).snoc q7⟩
  · rintro it it' ⟨y, out⟩ t c1 e e1 ⟨h1, g1, a1⟩
    simp only [circuit.Program.masked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, c1, e1, h1, g1, a1⟩
theorem masked_spec (h : IsBuilt x c) (hs : c.ops.length + 90 ≤ 2048) (n : Usize) (hn : 2 ≤ n.val ∧ n.val ≤ 7) :
    circuit.Program.masked x n ⦃ r y => ∃ b c', Make.masked n.val c = (b, c') ∧ IsBuilt y c' ∧ c.ops.length ≤ c'.ops.length ∧
      c'.ops.length ≤ c.ops.length + 90 ∧ AreWires n.val r b c' ∧ c'.masks.length = n.val ∧ c'.verdicts = c.verdicts ⦄ := by
  have big := usize_big
  unfold circuit.Program.masked
  refine ran_bind (randoms_spec h n (by omega)) fun v y0 r c0 e0 h0 g0 ⟨⟨a1, a2, a3⟩, flat⟩ => ?_
  have s0 := g0.size
  have cl : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := by
    obtain ⟨w, e, k⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
    simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok, ← k]
  simp only [uncurry_apply_pair, cl, bind_tc_ok, lift]
  have h1 := h0.ends v y0.verdicts a1 h0.1.verdicts a3 h0.hasVerdicts
  refine spec_bind (usub n 1#usize (by simp; omega)) fun m hm => ?_
  replace hm : m.val = n.val - 1 := hm
  refine spec_bind (carries_spec h1 v a1 a3 flat m (by omega) (by dsimp only; omega)) ?_
  rintro ⟨y2, cy⟩ ⟨t, c2, e2, h2, g2, b1, b2, b3⟩
  have s2 := g2.size
  dsimp only at s2 h2 b1
  refine spec_bind (word_read v a1 0#usize (k := 0) rfl (by omega)) fun u hu => spec_bind (words_from v a1 1#usize (by simp; omega)) fun s hs' => ?_
  have up : c2.Has r := has_up a3 s2.1
  refine ran_bind (adder_spec h2 (by omega) s _ hs' (by rw [deref_val]; exact b1) (has_sub up (List.drop_subset ..)) b3
    (by simp; omega) false) fun w y3 w' c3 e3 h3 g3 ⟨⟨d1, d2, d3⟩, _⟩ => ?_
  have s3 := g3.size
  obtain ⟨w1, w2⟩ := w
  have lw : w1.val.length = n.val - 1 := by rw [← nats_length, d1, d2]; simp [a2]
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val, lw]; show 1 + _ ≤ _; omega)) fun o ho => (spec_ok _).2
    ⟨r[0]! :: w'.1, c3, ?_, h3, by omega, by omega, ⟨?_, by simp [d2, a2]; omega, ?_⟩, by rw [g3.masks, g2.masks, a2],
      by rw [g3.verdicts, g2.verdicts, g0.verdicts]⟩
  · rw [Make.masked, Make.bind_eq e0, Make.bind_eq (Make.modify_eq ..), Make.bind_eq (hm ▸ e2),
      Make.bind_eq (show Make.add (r.drop 1) t false c2 = _ from e3)]; rfl
  · rw [ho, nats_append, deref_val, d1, ← hu]; rfl
  · intro y hy
    rcases List.mem_cons.1 hy with rfl | k
    · exact (up.grow g3).get (by omega)
    · exact d3 y k
theorem tables_spec (h : IsBuilt x c) (hs : c.ops.length + 16 ≤ 2048) (mono : Slice Usize) {m : List ℕ} (em : nats mono.val = m) (hm : c.Has m)
    {k : ℕ} (hk : k ≤ 4) (hl : m.length = 2 ^ k) (more : Usize) (h1 : more.val ≤ 1) (point : Bool) (f : ℕ → ℕ → Bool)
    (hf : ∀ t i, f t i = decide ((if point then t else 0) ≤ i ∧ i < t + more.val)) :
    circuit.Program.tables x mono more point ⦃ Ran (Make.tables m f) c 16 (AreWires m.length) ⦄ := by
  have l16 : m.length ≤ 16 := hl ▸ Nat.pow_le_pow_right (by decide) hk
  have len : mono.len.val = m.length := by rw [← em]; simp
  unfold circuit.Program.tables circuit.Program.tables_loop
  refine each_loop _ (fun t => Make.table m (f t)) c (fun j (s : circuit.Program × Bool × alloc.vec.Vec Usize) t c' =>
    IsBuilt s.1 c' ∧ c.Grows c' j ∧ s.2.1 = point ∧ AreWires j s.2.2 t c') _ _ len _ ⟨h, .refl c, rfl, rfl, rfl, has_nil _⟩ ?_ ?_
  · rintro i it it' ⟨y, p, out⟩ t c0 hi e ⟨h0, g0, rfl, a1, a2, a3⟩
    have := g0.size
    simp only [circuit.Program.tables_loop.body, e, bind_tc_ok]
    have turn (a : Usize) (ea : a.val = if p then i.val else 0) (p' : Bool) (ep : p' = p) : (do
        let i1 ← i + more
        let v ← circuit.span mono.len a i1
        let (i2, self1) ← circuit.Program.table y mono (alloc.vec.Vec.deref v)
        let out1 ← alloc.vec.Vec.push out i2
        ok (cont (it', self1, p', out1) : ControlFlow (Span × circuit.Program × Bool × alloc.vec.Vec Usize)
          (alloc.vec.Vec Usize × circuit.Program))) ⦃ r => ∃ s' z c', r = cont (it', s') ∧ Make.table m (f i.val) c0 = (z, c') ∧
        IsBuilt s'.1 c' ∧ c.Grows c' (i.val + 1) ∧ s'.2.1 = p ∧ AreWires (i.val + 1) s'.2.2 (t ++ [z]) c' ⦄ := by
      refine spec_bind (uadd _ _ (by omega)) fun b eb => spec_bind (span_spec _ a b (by omega)) fun v hv => ?_
      rw [len, ea, eb, ← funext (hf i.val)] at hv
      refine ran_bind (table_spec h0 (by omega) mono em (hm.grow g0) hk hl _ (by rw [deref_val]; exact hv)) fun z y1 z' c1 e1 h1 g1 ⟨p1, q1⟩ => ?_
      exact spec_bind (word_push out a1 z p1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y1, p', o), z', c1, rfl, e1, h1, g0.trans g1, ep, ho,
        by simp [a2], (a3.grow g1).snoc q1⟩
    cases p
    · exact turn 0#usize rfl false rfl
    · exact turn i rfl true rfl
  · rintro it it' ⟨y, p, out⟩ t c1 e e1 ⟨h1, g1, -, a1⟩
    simp only [circuit.Program.tables_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, c1, e1, h1, g1.mono l16, a1⟩
end Refine.Ogive.Circ
