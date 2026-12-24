import Refine.RangeKeys.Proof.Count
/-! # The coordinator: the test on spares and the sums of bodies -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem unzip_two {α β : Type} (a b : List (α × β)) : (a ++ b).unzip = (a.unzip.1 ++ b.unzip.1, a.unzip.2 ++ b.unzip.2) := by
  simp [List.unzip_eq_map]
theorem vectors_spec (h : GroupIs grp g) (rs : Strings) (n : Usize) (hn' : 23 * n.val + 7 ≤ Usize.max) :
    coordinator.vectors grp rs n ⦃ x rows => (nats x.val, rowsOf rows.val) = vectors g (owned rs.val) n.val ∧
      Refine.Nilas.Rising 128 (nats x.val) ∧ AllRed rows.val ∧ rows.val.length = x.val.length ∧
      ∀ r ∈ rows.val, r.val.length = n.val ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  let F (l : ℕ) : Option (ℕ × Vals) :=
    if l ≤ (owned rs.val).length then (unpack (owned rs.val)[l - 1]! n.val).toOption.map (l, ·) else none
  unfold coordinator.vectors coordinator.vectors_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32)) =>
    (nats s.1.val, rowsOf s.2.val) = ((List.range' 1 k).filterMap F).unzip ∧ Refine.Nilas.Rising k (nats s.1.val) ∧
      AllRed s.2.val ∧ s.2.val.length = s.1.val.length ∧ s.1.val.length ≤ k ∧ ∀ r ∈ s.2.val, r.val.length = n.val) _ 0#usize grp.n _
    (by simp) ⟨rfl, by simp [Refine.Nilas.Rising, nats], by simp [AllRed], rfl, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, rows⟩ hj e ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have up : Refine.Nilas.Rising (j.val + 1) (nats x.val) := ⟨h2.1, fun p hp => ⟨(h2.2 p hp).1, (h2.2 p hp).2.trans (by omega)⟩⟩
    unfold coordinator.vectors_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    rw [upto_succ, List.filterMap_append, unzip_two, ← h1]
    split
    swap
    · have c : F (j.val + 1) = none := if_neg (by rw [owned_length]; scalar_tac)
      exact (spec_ok _).2 ⟨_, rfl, by simp [c], up, h3, h4, by dsimp only; omega, h6⟩
    have lt : j.val < rs.val.length := by scalar_tac
    have c : F (j.val + 1) = (unpack (bytes (rs.val[j.val]!).val) n.val).toOption.map (j.val + 1, ·) := by
      simp only [F, owned_length, if_pos (show j.val + 1 ≤ _ from lt), Nat.add_sub_cancel, owned_get]
    simp only [sget rs rfl lt, bind_tc_ok]
    apply spec_bind (get_values_spec _ n hn')
    rw [deref_val]
    rintro (row | k) hr
    · rw [hr.1] at c
      have cj : (UScalar.cast .U32 j).val = j.val := small_cast32 j (by omega)
      dsimp only
      step as ⟨y, hy⟩
      apply spec_bind (vpush x y (by omega))
      rintro x1 ⟨b1, l1⟩
      apply spec_bind (vpush rows row (by omega))
      rintro r1 ⟨b2, l2⟩
      have ey : y.val = j.val + 1 := by omega
      refine (spec_ok _).2 ⟨_, rfl, by simp [c, b1, nats, ey, Except.toOption], by simp [c, b2, rowsOf, Except.toOption], ⟨?_, ?_⟩, fun r hr' => ?_,
        by dsimp only; omega, by dsimp only; omega, fun r hr' => ?_⟩
      · rw [b1, nats_append, List.pairwise_append]
        exact ⟨h2.1, by simp [nats], fun a ha b hb => by have := (h2.2 a ha).2; simp [nats] at hb; omega⟩
      · intro p hp
        rw [b1, nats_append] at hp
        exact (List.mem_append.1 hp).elim (up.2 p) fun z => by simp [nats] at z; omega
      · rw [b2] at hr'; exact (List.mem_append.1 hr').elim (h3 r) fun z => List.mem_singleton.1 z ▸ hr.2.1
      · rw [b2] at hr'; exact (List.mem_append.1 hr').elim (h6 r) fun z => List.mem_singleton.1 z ▸ hr.2.2
    · rw [show unpack _ _ = _ from hr] at c
      exact (spec_ok _).2 ⟨_, rfl, by simp [c, Except.toOption], up, h3, h4, by dsimp only; omega, h6⟩
  · rintro it it' ⟨x, rows⟩ e ⟨h1, h2, h3, h4, -, h6⟩
    unfold coordinator.vectors_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [hn] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, ⟨h2.1, fun p hp => ⟨(h2.2 p hp).1, (h2.2 p hp).2.trans s2⟩⟩, h3, h4, h6⟩

theorem dealing_length {x : coordinator.Counted} (hx : (countedOf x).Ok g) {i : ℕ} (hi : i ∈ nats x.dealers.val) :
    1 ≤ i ∧ i ≤ g.n ∧ i - 1 < x.dealings.val.length ∧
      (x.dealings.val[i - 1]!).val.length = bodyAt g (shapeOf x.opened.shape) ((shapeOf x.opened.shape).lots g) := by
  have h := hx.2.2 i hi
  refine ⟨(hx.2.1.2 i hi).1, (hx.2.1.2 i hi).2, ?_, by rw [← bytes_length, ← owned_get]; exact h⟩
  by_contra c
  rw [show (countedOf x).dealings[i - 1]! = [] from owned_out (by omega)] at h
  simp only [bodyAt, cmsAt, List.length_nil] at h
  omega
theorem bodyAt_next (sh : Shape) (a : ℕ) : bodyAt g sh (a + 1) = bodyAt g sh a + if a < sh.keyLots then 4416 else 192 * g.b := by
  rw [bodyAt, bodyAt_succ, bodyAt, Nat.add_assoc (_ + _)]
theorem bodyAt_mono (sh : Shape) : Monotone (bodyAt g sh) := monotone_nat_of_le_succ fun a => by rw [bodyAt_next]; omega

theorem cm_spec (h : GroupIs grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (i : U8) (a : Usize)
    (hi : i.val ∈ nats x.dealers.val) (ha : a.val < (shapeOf x.opened.shape).lots g) : coordinator.Counted.digest x grp i a ⦃ r =>
      bytes r.val = (countedOf x).cm g i.val a.val ∧ r.val.length = 64 ⦄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dealing_length hx hi
  obtain ⟨-, b2, b3, b4, b5, b6⟩ := bodyAt_facts h.ok (show (shapeOf x.opened.shape).Fits g from hx.1.1)
  have b7 := (b6 _ le_rfl).1
  have big := usize_big
  have ci : (UScalar.cast .Usize i).val = i.val := by scalar_tac
  obtain ⟨j, ej, hj⟩ := less (UScalar.cast .Usize i) (k := i.val - 1) (by omega)
  unfold coordinator.Counted.digest
  simp only [lift, bind_tc_ok, ej, vget x.dealings hj d3]
  apply spec_bind (digests_at_spec h)
  intro c hc
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  exact spec_mono (vrange _ v w 64 hw (by omega)) fun r hr => ⟨by rw [hr.1, bytes_cut, hv, hu, hc, ← owned_get]; rfl, hr.2⟩
theorem body_spec (h : GroupIs grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (i : U8) (a : Usize)
    (hi : i.val ∈ nats x.dealers.val) (ha : a.val < (shapeOf x.opened.shape).lots g) : coordinator.Counted.body x grp i a ⦃ r =>
      bytes r.val = (countedOf x).body g i.val a.val ∧
        r.val.length = if a.val < (shapeOf x.opened.shape).keyLots then 4416 else 192 * g.b ⦄ := by
  obtain ⟨d1, d2, d3, d4⟩ := dealing_length hx hi
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  have b5 := (bodyAt_facts h.ok hf).2.2.2.2.1
  have big := usize_big
  have ci : (UScalar.cast .Usize i).val = i.val := by scalar_tac
  obtain ⟨j, ej, hj⟩ := less (UScalar.cast .Usize i) (k := i.val - 1) (by omega)
  obtain ⟨b, eb, hb⟩ := more a (by omega)
  have m1 := bodyAt_next (g := g) (shapeOf x.opened.shape) a.val
  have m2 := bodyAt_mono (g := g) (shapeOf x.opened.shape) (show a.val + 1 ≤ _ from ha)
  unfold coordinator.Counted.body
  simp only [lift, bind_tc_ok, ej, eb, vget x.dealings hj d3]
  apply spec_bind (body_at_spec' h _ hf a ha.le)
  intro u hu
  apply spec_bind (body_at_spec' h _ hf b (by omega))
  intro v hv
  rw [hb] at hv
  exact spec_mono (vrange _ u v (v.val - u.val) (by omega) (by omega)) fun r hr =>
    ⟨by rw [hr.1, bytes_cut, hv, hu, ← owned_get]; rfl, by omega⟩

/-- Blocks of one length, with block a replaced. -/
theorem blocks_set {α : Type} (B B' : ℕ → List α) (m n a : ℕ) (ha : a < n) (hB : ∀ b, (B b).length = m)
    (h : ∀ b, b ≠ a → B' b = B b) : ((List.range n).flatMap B).take (m * a) ++ B' a ++ ((List.range n).flatMap B).drop (m * (a + 1)) =
      (List.range n).flatMap B' := by
  obtain ⟨r, rfl⟩ : ∃ r, n = a + 1 + r := ⟨n - (a + 1), by omega⟩
  have l1 : ((List.range a).flatMap B).length = m * a := by rw [flatMap_const _ _ fun b _ => hB b, List.length_range]
  have l2 : ((List.range a).flatMap B ++ B a).length = m * (a + 1) := by rw [List.length_append, l1, hB, Nat.mul_succ]
  simp only [List.range_add, List.range_one, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_singleton, Nat.add_zero]
  rw [List.drop_left' l2, List.append_assoc ((List.range a).flatMap B) (B a), List.take_left' l1,
    List.flatMap_congr (g := B) fun b hb => h b (by have := List.mem_range.1 hb; omega),
    List.flatMap_congr (f := B') (g := B) fun b hb => h b (by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb; omega)]

theorem passes_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (i : U8) (op : Slice U32)
    (hi : i.val ∈ nats x.dealers.val) (hr : Red op.val) (hl : op.val.length = 17 * (shapeOf x.opened.shape).spares + 2) :
    coordinator.Counted.passes x grp i op ⦃ b => b = true ↔ (countedOf x).Passes O g i.val (fq op.val) ⦄ := by
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  have b5 := (bodyAt_facts U.group.ok hf).2.2.2.2.1
  have big := usize_big
  obtain ⟨-, f2, f3, -, -, -, f7⟩ := sort_facts (O := O) U.group.ok hf (bytes x.deal.val) i.val
  unfold coordinator.Counted.passes coordinator.Counted.passes_loop Counted.Passes
  dsimp only [countedOf, coOpenedOf]
  apply spec_bind (sort_spec U _ hf x.deal i)
  intro s hs
  have sp := congrArg Sorted.spare hs
  dsimp only at sp
  generalize (sort O g _ _ _).spare = Q at sp f2 f3 f7
  have lq : s.spare.val.length = Q.length := by rw [← sp, nats_length]
  have qn : Q.length ≤ 2048 := by have := hf.2.2.1; have := hf.2.2.2; rw [f2, Shape.spares]; omega
  obtain ⟨c, ec, hc⟩ := spec_imp_exists LOT_spec
  apply spec_bind (lots_spec U.group _ hf)
  intro n hn
  rw [← hn] at b5 f7 ⊢
  obtain ⟨m, em, hm⟩ := times c 1314 n (by omega) hc
  simp only [ec, em, bind_tc_ok]
  apply spec_bind (vfill _ _ m rfl)
  intro v0 hv0
  let T (a : ℕ) := form O g (shapeOf x.opened.shape) (bytes x.opened.sid.val) i.val a (cut (fq op.val) (17 * Q.idxOf a) 17)
  let B (j a : ℕ) : Vals := if a ∈ Q.take j then (T a).values else .replicate 1314 0
  have lB : ∀ j a, (B j a).length = 1314 := fun j a => by
    simp only [B]
    split
    · have := List.idxOf_lt_length_of_mem (List.mem_of_mem_take ‹_›)
      exact values_length U.group.ok _ _ _ _ _ (by rw [cut_length, fq_length]; omega)
    · exact List.length_replicate
  let I (j : ℕ) (s : alloc.vec.Vec U32 × Bool) : Prop := Red s.1.val ∧ fq s.1.val = (List.range n.val).flatMap (B j) ∧
    (s.2 = true ↔ ∀ a ∈ Q.take j, (T a).cm = (countedOf x).cm g i.val a ∧ (T a).body = (countedOf x).body g i.val a)
  have lI : ∀ j (v : alloc.vec.Vec U32), fq v.val = (List.range n.val).flatMap (B j) → v.val.length = 1314 * n.val :=
    fun j v e => by rw [← fq_length, e, flatMap_const _ _ fun a _ => lB j a, List.length_range]
  apply spec_bind (index_loop _ I (I Q.length) 0#usize s.spare.len (v0, true) (by simp) ⟨?_, ?_, by simp⟩ ?_ ?_)
  · rintro ⟨v, good⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [uncurry_apply_pair]
    apply spec_bind (spot_values_spec U _ hf x.deal i _ (alloc.vec.Vec.new U32) (by rwa [deref_val]) Red.nil (by rw [deref_val, lI _ v h2, hn]) (by simp))
    rintro ag ⟨a1, a2, a3⟩
    simp only [B, List.take_length] at h2 h3
    rw [deref_val, h2, new_val, fq_nil, List.nil_append] at a3
    split
    · refine spec_mono (same_values_spec U.runs _ op (by rwa [deref_val]) hr (by rw [deref_val, a2, hl]; simp)) fun r z => ?_
      rw [z, deref_val, a3]
      exact (and_iff_right (h3.1 ‹_›)).symm
    · exact (spec_ok _).2 ⟨fun z => by simp at z, fun z => absurd (h3.2 z.1) ‹_›⟩
  · intro y hy
    rw [hv0] at hy; rw [List.eq_of_mem_replicate hy]; decide
  · rw [hv0, hm]
    simp only [B, fq, List.map_replicate, List.flatMap_def, show ((0#usize).val) = 0 from rfl, List.take_zero, List.not_mem_nil,
      if_false, List.map_const', List.length_range, List.flatten_replicate_replicate, Nat.mul_comm]
    rfl
  · rintro j it it' ⟨v, good⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have jQ : j.val < Q.length := by rw [← lq]; simpa using hj
    have lv := lI _ v h2
    have ea : (s.spare.val[j.val]!).val = Q[j.val]! := by rw [← sp, nats_get]
    have an : Q[j.val]! < n.val := ((f7 _).1 (get_mem jQ)).1
    generalize ha : s.spare.val[j.val]! = a at ea
    have := Nat.mul_le_mul_left 1314 (show a.val + 1 ≤ n.val by omega)
    obtain ⟨p, ep, hp⟩ := times c 1314 a (by omega) hc
    obtain ⟨t, et, ht⟩ := times _ 17 j (by omega) seed_val
    obtain ⟨j1, ej1, hj1⟩ := more j (by omega)
    obtain ⟨t1, et1, ht1⟩ := times _ 17 j1 (by omega) seed_val
    have sv := seed_val
    unfold coordinator.Counted.passes_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, vget s.spare rfl (show j.val < _ by omega), ha, ec, ep, et, ej1, et1,
      alloc.vec.Vec.deref_mut]
    step as ⟨p2, hp2⟩
    step as ⟨u, back, u1, u2, u3⟩
    apply spec_bind (srange op t t1 17 (by omega) (by omega))
    rintro w ⟨hw, lw⟩
    have l0 : u.length = w.length := by rw [Slice.length, Slice.length, lw]; scalar_tac
    step as ⟨u', hu'⟩
    have eb : (back u').val = v.val.take p.val ++ w.val ++ v.val.drop (p.val + 17) := by
      rw [u3, alloc.vec.Vec.setSlice!, vec_mk_val, Slice.setSlice!_val, show v.slice.val = v.val from rfl, hu',
        setSlice_eq _ _ _ (by omega), lw]
    have lt : (v.val.take p.val).length = p.val := by rw [List.length_take]; omega
    apply spec_bind (form_spec U _ hf x.opened.sid i a (back u').slice a _
      (by show Red (back u').val; rw [eb]; exact ((h1.take _).append (hw ▸ hr.cut _ _)).append (h1.drop _)) (by omega)
      (by show _ ≤ (back u').val.length; rw [eb]; simp only [List.length_append, List.length_drop]; omega) (by simp))
    rintro ⟨d, v', body⟩ ⟨g1, g2, -, g4, g5⟩
    have e1 : cut (fq (back u').slice.val) (1314 * a.val) 17 = cut (fq op.val) (17 * Q.idxOf a.val) 17 := by
      rw [ea, idx_get f3 jQ, ← ea, ← hp, ← ht, ← fq_cut, ← fq_cut, ← hw]
      show fq (cut (back u').val _ _) = _
      rw [eb, cut, List.append_assoc, List.drop_left' lt, List.take_left' lw]
    have e2 : (fq (back u').slice.val).take (1314 * a.val) = (fq v.val).take (1314 * a.val) := by
      rw [← fq_take, ← fq_take, ← hp]
      show fq ((back u').val.take _) = _
      rw [eb, List.append_assoc, List.take_left' lt]
    have e3 : (fq (back u').slice.val).drop (1314 * (a.val + 1)) = (fq v.val).drop (1314 * (a.val + 1)) := by
      rw [← fq_drop, ← fq_drop]
      show fq ((back u').val.drop _) = _
      rw [eb, show 1314 * (a.val + 1) = p.val + 17 + 1297 by omega, ← List.drop_drop, List.drop_left' (by simp; omega), List.drop_drop]
    rw [e1] at g1 g4 g5
    have step' : fq v'.val = (List.range n.val).flatMap (B (j.val + 1)) := by
      rw [g4, e2, e3, h2, ← blocks_set (B j.val) (B (j.val + 1)) 1314 n.val a.val (by omega) (lB _) fun b hb => by
        simp only [B, take_succ! Q jQ, ← ea, List.mem_append, List.mem_singleton, hb, or_false]]
      simp only [B, take_succ! Q jQ, ← ea, List.mem_append, List.mem_singleton, or_true, if_true, T]
    have next (z : Bool) (hz : z = true ↔ good = true ∧ (T a.val).cm = (countedOf x).cm g i.val a.val ∧
        (T a.val).body = (countedOf x).body g i.val a.val) : I (j.val + 1) (⟨v'⟩, z) :=
      ⟨g2, step', by rw [hz, h3, take_succ! Q jQ, ← ea, List.forall_mem_append, List.forall_mem_singleton]⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (cm_spec U.group x hx i a hi (by omega))
    rintro y ⟨hy, -⟩
    apply spec_bind (equal_spec U.runs _ y)
    intro z hz
    rw [to_slice_val, g1, hy] at hz
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, next false ⟨fun c => by simp at c, fun c => absurd (hz.2 c.2.1) ‹_›⟩⟩
    apply spec_bind (body_spec U.group x hx i a hi (by omega))
    rintro y' ⟨hy', -⟩
    apply spec_bind (equal_spec U.runs _ y')
    intro z' hz'
    rw [deref_val, g5, hy', new_val, bytes_nil, List.nil_append] at hz'
    split
    · exact (spec_ok _).2 ⟨_, rfl, next good ⟨fun c => ⟨c, hz.1 ‹_›, hz'.1 ‹_›⟩, fun c => c.1⟩⟩
    · exact (spec_ok _).2 ⟨_, rfl, next false ⟨fun c => by simp at c, fun c => absurd (hz'.2 c.2.2) ‹_›⟩⟩
  · rintro it it' ⟨v, good⟩ e h
    unfold coordinator.Counted.passes_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← lq, ← vec_len_val]⟩

end Refine.RangeKeys
