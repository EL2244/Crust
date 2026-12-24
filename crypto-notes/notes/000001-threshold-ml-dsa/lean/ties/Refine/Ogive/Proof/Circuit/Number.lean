import Refine.Ogive.Proof.Circuit.Kit
/-! # Lines 4 to 6 of Kit -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

abbrev lowStep (m idx other : List ℕ) (keep b : ℕ) : Make ℕ := do
  let al ← Make.table m fun i => other[i]!.testBit b
  Make.sum [al, ← Make.dot [(keep, ← Make.sum [idx[b]!, al])]]
theorem low_spec (h : IsBuilt x c) (hs : c.ops.length + 380 ≤ 2048) (h0 : 0 < c.ops.length) (g : Usize) (hg : g.val = 3 ∨ g.val = 4) :
    circuit.Program.low x g ⦃ Ran (Make.low g.val) c 380 (AreWires g.val) ⦄ := by
  have eg : (UScalar.cast .U32 g).val = g.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  unfold circuit.Program.low circuit.Program.low_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (alias_spec _ (by omega)) fun ⟨thr, other⟩ ⟨t1, t2, t3, t4⟩ => ?_
  rw [eg] at t1 t2 t3 t4
  dsimp only at t1 t2 t3 t4
  have l1 : (aliasTable g.val).1.length = 2 ^ g.val := by rw [← t1, nats_length, t3]
  have l2 : (aliasTable g.val).2.length = 2 ^ g.val := by rw [← t2, nats_length, t4]
  have l16 : 2 ^ g.val ≤ 16 := Nat.pow_le_pow_right (by decide) (show g.val ≤ 4 by omega)
  unfold Make.low
  generalize aliasTable g.val = p at *
  refine ran_bind (randoms_spec h g (by omega)) fun idx y0 idx' c0 e0 h0' g0 ⟨⟨i1, i2, i3⟩, _⟩ => ?_
  have := g0.size
  refine ran_bind (monomials_spec h0' (by omega) (by omega) _ (by rw [deref_val]; exact i1) i3 (by omega))
    fun mono y1 m c1 e1 h1 g1 ⟨m1, m2, m3⟩ => ?_
  have := g1.size
  rw [i2] at m2
  refine ran_bind (coin_spec _ (by rw [deref_val]; exact m1) (by omega) m2 _ (by rw [deref_val]; exact t1) l1 h1 (by omega) m3)
    fun k y2 k' c2 e2 h2 g2 ⟨k1, k2⟩ => ?_
  have := g2.size
  refine each_loop _ (lowStep m idx' p.2 k') c2 (fun j (s : circuit.Program × alloc.vec.Vec Usize) l c' =>
    IsBuilt s.1 c' ∧ c2.Grows c' (4 * j) ∧ AreWires j s.2 l c') _ g rfl _ ⟨h2, .refl _, rfl, rfl, has_nil _⟩ ?_ ?_
  · rintro i it it' ⟨y, out⟩ l c3 hi e ⟨h3, g3, a1, a2, a3⟩
    have := g3.size
    simp only [circuit.Program.low_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (column_spec _ (l := p.2) (by rw [deref_val]; exact t2) (by omega) i (by omega)) fun col hc => ?_
    rw [l2, ← m2] at hc
    refine ran_bind (table_spec h3 (by omega) _ (by rw [deref_val]; exact m1) ((m3.grow g2).grow g3) (by omega) m2 _
      (by rw [deref_val]; exact hc)) fun w y4 w' c4 e4 h4 g4 ⟨w1, w2⟩ => ?_
    have := g4.size
    have := i3.get (i := i.val) (by omega)
    refine spec_bind (word_read idx i1 i rfl (by omega)) fun u hu => ?_
    refine ran_bind (sum2 h4 (by omega) u w hu w1 (by omega) w2) fun d y5 d' c5 e5 h5 g5 ⟨d1, d2⟩ => ?_
    have := g5.size
    refine ran_bind (dot1 h5 (by omega) k d k1 d1 (by omega) d2) fun r y6 r' c6 e6 h6 g6 ⟨⟨r1, r2⟩, _⟩ => ?_
    have := g6.size
    refine ran_bind (sum2 h6 (by omega) w r w1 r1 (by omega) r2) fun z y7 z' c7 e7 h7 g7 ⟨z1, z2⟩ => ?_
    have g := g4.trans (g5.trans (g6.trans g7))
    exact spec_bind (word_push out a1 z z1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y7, o), z', c7, rfl,
      by unfold lowStep; rw [Make.bind_eq e4, Make.bind_eq e5, Make.bind_eq e6]; exact e7, h7, (g3.trans g).mono (by omega), ho,
      by simp [a2], (a3.grow g).snoc z2⟩
  · rintro it it' ⟨y, out⟩ l c3 e e3 ⟨h3, g3, a⟩
    simp only [circuit.Program.low_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, c3, by rw [Make.bind_eq e0, Make.bind_eq e1, Make.bind_eq e2]; exact e3, h3,
      (g0.trans (g1.trans (g2.trans g3))).mono (by omega), a⟩

theorem ones_spec (a b : Usize) (ha : a.val = 2) (hb : b.val < 3) (hot : alloc.vec.Vec Usize) {l : List ℕ} (el : nats hot.val = l) (n : Usize)
    (hn : n.val = l.length) (h6 : l.length ≤ 16) : circuit.Program.number_loop2_loop0 ⟨0#usize, n⟩ a hot b (alloc.vec.Vec.new Usize) ⦃ r =>
      nats r.val = ((List.range l.length).filter fun j => (j + 2).testBit b.val).map (l[·]!) ⦄ := by
  unfold circuit.Program.number_loop2_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = ((List.range k).filter fun j => (j + 2).testBit b.val).map (l[·]!))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' r hi e hr
    have len : (((List.range i.val).filter fun j => (j + 2).testBit b.val).map (l[·]!)).length ≤ i.val := by
      rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
    simp only [circuit.Program.number_loop2_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (uadd i a (by omega)) fun s hs => spec_bind (ushr s b (by omega)) fun t ht => ?_
    have key : (t &&& 1#usize = 1#usize) ↔ (i.val + 2).testBit b.val = true := by
      rw [UScalar.eq_equiv, UScalar.val_and, ht, hs, ha, show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      simp
    rw [List.range_succ, List.filter_append, List.map_append, ← hr]
    split
    · rename_i k
      refine spec_bind (word_read hot el i rfl (by omega)) fun u hu => spec_bind (word_push r rfl u hu (by rw [hr]; omega)) fun o ho =>
        (spec_ok _).2 ⟨o, rfl, by rw [ho]; simp [key.1 k]⟩
    · rename_i k
      exact (spec_ok _).2 ⟨r, rfl, by simp [mt key.2 k]⟩
  · intro it it' r e hr
    simp only [circuit.Program.number_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← hn]; exact hr⟩

theorem each_snoc {α : Type} {f : ℕ → Make α} {n : ℕ} {c c' : Program} {l : List α} (pre : List α) (e : Make.each 0 n f c = (l, c')) :
    (do pure (pre ++ (← Make.each 0 n f)) : Make _) c = (pre ++ l, c') := by rw [Make.bind_eq e]; rfl
theorem number_spec (h : IsBuilt x c) (hs : c.ops.length + 460 ≤ 2048) (h0 : 0 < c.ops.length) (g bits a : Usize)
    (hp : (g.val = 3 ∨ g.val = 4) ∧ bits.val = g.val + 3 ∧ a.val = 2) :
    circuit.Program.number x g bits a ⦃ Ran (Make.number g.val bits.val a.val) c 460 (AreWires bits.val) ⦄ := by
  obtain ⟨hg, hb, ha⟩ := hp
  have e3 : bits.val - g.val = 3 := by omega
  unfold circuit.Program.number circuit.Program.number_loop0 circuit.Program.number_loop1 circuit.Program.number_loop2 Make.number
  rw [e3, ha, show 2 ^ 3 - 2 = 6 from rfl]
  dsimp only [Nat.reduceSub]
  refine ran_bind (low_spec h (by omega) h0 g hg) fun low y0 low' c0 e0 h0' g0 ⟨l1, l2, l3⟩ => ?_
  have := g0.size
  refine spec_bind (usub bits g (by omega)) fun i hi => spec_bind (upow i (by omega)) fun i1 hi1 => ?_
  rw [hi, e3] at hi1
  refine spec_bind (usub i1 a (by omega)) fun n hn => ?_
  have hn : n.val = 6 := by omega
  refine ran_bind (prefixes_spec h0' n (by omega) (by omega)) fun run y1 p c1 e1 h1 g1 ⟨p1, p2, p3⟩ => ?_
  rw [hn] at e1 g1 p2
  have := g1.size
  refine spec_bind (each_loop _ (fun b => do Make.sum [low'[b]!, p[6]!, ← Make.dot [(low'[b]!, p[6]!)]]) c1
    (fun j (s : circuit.Program × alloc.vec.Vec Usize) l c' => IsBuilt s.1 c' ∧ c1.Grows c' (2 * j) ∧ AreWires j s.2 l c')
    (fun r => ∃ l c', (Make.each 0 g.val fun b => do Make.sum [low'[b]!, p[6]!, ← Make.dot [(low'[b]!, p[6]!)]]) c1 = (l, c') ∧
      IsBuilt r.1 c' ∧ c1.Grows c' (2 * g.val) ∧ AreWires g.val r.2 l c') g rfl _ ⟨h1, .refl _, rfl, rfl, has_nil _⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, out⟩ l c2 hi e ⟨h2, g2, a1, a2, a3⟩
    have := g2.size
    have := l3.get (i := i.val) (by omega); have := p3.get (i := 6) (by omega)
    simp only [circuit.Program.number_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (word_read low l1 i rfl (by omega)) fun u hu => spec_bind (word_read run p1 n hn (by omega)) fun v hv => ?_
    refine ran_bind (dot1 h2 (by omega) u v hu hv (by omega) (by omega)) fun r y3 r' c3 e3 h3 g3 ⟨⟨r1, r2⟩, _⟩ => ?_
    have := g3.size
    refine spec_bind (word_read low l1 i rfl (by omega)) fun u hu => spec_bind (word_read run p1 n hn (by omega)) fun v hv => ?_
    refine ran_bind (sum3 h3 (by omega) u v r hu hv r1 (by omega) (by omega) r2) fun z y4 z' c4 e4 h4 g4 ⟨z1, z2⟩ => ?_
    exact spec_bind (word_push out a1 z z1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y4, o), z', c4, rfl,
      by rw [Make.bind_eq e3]; exact e4, h4, (g2.trans (g3.trans g4)).mono (by omega), ho, by simp [a2], ((a3.grow g3).grow g4).snoc z2⟩
  · rintro it it' ⟨y, out⟩ l c2 e e2 k
    simp only [circuit.Program.number_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, c2, e2, k⟩
  rintro ⟨y2, out⟩ ⟨o, c2, e2, h2, g2, o1, o2, o3⟩
  have := g2.size
  refine spec_bind (usub n 1#usize (by simp [hn])) fun n5 hn5 => ?_
  have hn5 : n5.val = 5 := by rw [hn5, hn]; rfl
  refine spec_bind (each_loop _ (fun j => Make.sum [p[j]!, p[j + 1]!]) c2
    (fun j (s : circuit.Program × alloc.vec.Vec Usize) l c' => IsBuilt s.1 c' ∧ c2.Grows c' j ∧ AreWires j s.2 l c')
    (fun r => ∃ l c', (Make.each 0 5 fun j => Make.sum [p[j]!, p[j + 1]!]) c2 = (l, c') ∧
      IsBuilt r.1 c' ∧ c2.Grows c' 5 ∧ AreWires 5 r.2 l c') n5 hn5 _ ⟨h2, .refl _, rfl, rfl, has_nil _⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, hot⟩ l c3 hi e ⟨h3, g3, a1, a2, a3⟩
    have := g3.size
    have := p3.get (i := i.val) (by omega); have := p3.get (i := i.val + 1) (by omega)
    simp only [circuit.Program.number_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (word_read run p1 i rfl (by omega)) fun u hu => spec_bind (uadd i 1#usize (by simp; omega)) fun j hj =>
      spec_bind (word_read run p1 j (k := i.val + 1) hj (by omega)) fun v hv => ?_
    refine ran_bind (sum2 h3 (by omega) u v hu hv (by omega) (by omega)) fun z y4 z' c4 e4 h4 g4 ⟨z1, z2⟩ => ?_
    exact spec_bind (word_push hot a1 z z1 (by omega)) fun o ho => (spec_ok _).2 ⟨(y4, o), z', c4, rfl, e4, h4, g3.trans g4, ho,
      by simp [a2], (a3.grow g4).snoc z2⟩
  · rintro it it' ⟨y, out⟩ l c3 e e3 k
    simp only [circuit.Program.number_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, c3, e3, k⟩
  rintro ⟨y3, hot⟩ ⟨q, c3, e3', h3, g3, q1, q2, q3⟩
  have := g3.size
  have := p3.get (i := 5) (by omega)
  refine spec_bind (usub n 1#usize (by simp [hn])) fun n5 hn5 => ?_
  have hn5 : n5.val = 5 := by rw [hn5, hn]; rfl
  refine spec_bind (word_read run p1 n5 hn5 (by omega)) fun v hv => spec_bind (word_push hot q1 v hv (by omega)) fun hot1 hh =>
    spec_bind (usub bits g (by omega)) fun n3 hn3 => ?_
  rw [e3] at hn3
  have hq : c3.Has (q ++ [p[5]!]) := q3.snoc (by omega)
  have lq : (q ++ [p[5]!]).length = 6 := by simp [q2]
  generalize eq : q ++ [p[5]!] = hot' at hh hq lq
  refine each_loop _ (fun b => Make.sum (((List.range 6).filter fun j => (j + 2).testBit b).map (hot'[·]!))) c3
    (fun j (s : circuit.Program × alloc.vec.Vec Usize) l c' => IsBuilt s.1 c' ∧ c3.Grows c' j ∧ AreWires (g.val + j) s.2 (o ++ l) c')
    _ n3 hn3 _ ⟨h3, .refl _, by simpa using o1, by simpa using o2, by simpa using o3.grow g3⟩ ?_ ?_
  · rintro i it it' ⟨y, w⟩ l c4 hi e ⟨h4, g4, a1, a2, a3⟩
    have := g4.size
    simp only [circuit.Program.number_loop2.body, e, bind_tc_ok]
    refine spec_bind (ones_spec a i ha hi hot1 hh n (by omega) (by omega)) fun terms ht => ?_
    rw [lq] at ht
    refine ran_bind (sum_spec h4 (by omega) _ ((congrArg nats (deref_val terms)).trans ht) fun z hz => ?_) fun z y5 z' c5 e5 h5 g5 ⟨z1, z2⟩ => ?_
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact (hq.grow g4).get (by have := List.mem_range.1 (List.mem_of_mem_filter hj); omega)
    exact spec_bind (word_push w a1 z z1 (by omega)) fun r hr => (spec_ok _).2 ⟨(y5, r), z', c5, rfl, e5, h5, g4.trans g5,
      by rw [← List.append_assoc]; exact hr, by rw [← List.append_assoc]; simp only [List.length_append, List.length_singleton] at a2 ⊢; omega,
      by rw [← List.append_assoc]; exact (a3.grow g5).snoc z2⟩
  · rintro it it' ⟨y, w⟩ l c4 e e4 ⟨h4, g4, a⟩
    simp only [circuit.Program.number_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, o ++ l, c4, ?_, h4, (g0.trans (g1.trans (g2.trans (g3.trans g4)))).mono (by omega), by rw [hb]; exact a⟩
    rw [Make.bind_eq e0, Make.bind_eq e1, Make.bind_eq e2, Make.bind_eq e3', eq]
    exact each_snoc o e4
end Refine.Ogive.Circ
