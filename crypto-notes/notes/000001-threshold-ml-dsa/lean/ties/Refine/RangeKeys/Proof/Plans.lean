import Refine.RangeKeys.Proof.Spares
/-! # The coordinator: the second decision -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem read_vec (x : Slice U8) (b : U32) (h1 : 1 ≤ b.val) (hb : b.val ≤ 23) (h : 192 * b.val ≤ x.val.length) :
    nilas.vector.get_vector x 0#usize b ⦃ r => Within (2 ^ b.val) 6 r.val ∧
      ∀ i < 1536, Refine.Nilas.nat r.val i = Refine.Nilas.field b.val (bytes x.val) i ⦄ :=
  nilas_vectors.2.2.2.2.2.2.2.2.2.2.1 x 0#usize b h1 hb (by simpa using h)
theorem k_val : nilas.suite.K.val = 6 := by simp [nilas.suite.K]
theorem l_val : nilas.suite.L.val = 5 := by simp [nilas.suite.L]
theorem qbits_val : nilas.vector.Q_BITS.val = 23 := by simp [nilas.vector.Q_BITS]
theorem aidx {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  refine eq_ok ?_
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos a.val i.val (by scalar_tac)]
theorem nat_zero {N : Usize} {i : ℕ} (h : i < 256 * N.val) :
    Refine.Nilas.nat (Array.repeat N (Array.repeat 256#usize 0#u32)).val i = 0 := by
  rw [Refine.Nilas.nat, Refine.Nilas.repeat_at _ _ _ (by omega), Refine.Nilas.repeat_at 256#usize _ (i % 256) (Nat.mod_lt _ (by decide))]; rfl

theorem reduced_spec (v : WordsK) (hv : Within (2 ^ 23) 6 v.val) :
    coordinator.reduced v ⦃ r => Within q 6 r.val ∧ modQ 6 r.val = modQ 6 v.val ⦄ := by
  unfold coordinator.reduced coordinator.reduced_loop0
  refine index_loop _ (fun k (o : WordsK) => ∀ p < 256 * k, Refine.Nilas.nat o.val p = Refine.Nilas.nat v.val p % q) _
    0#usize nilas.suite.K v (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    rw [k_val] at hi
    unfold coordinator.reduced_loop0.body coordinator.reduced_loop0_loop0
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (index_loop _ (fun k (u : WordsK) => ∀ p < 256 * i.val + k, Refine.Nilas.nat u.val p = Refine.Nilas.nat v.val p % q)
      (fun u => ∀ p < 256 * (i.val + 1), Refine.Nilas.nat u.val p = Refine.Nilas.nat v.val p % q) 0#usize 256#usize o (by simp)
      (by simpa using h) ?_ ?_)
    · exact fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
    · intro j jt jt' u hj e' hu
      have hj' : j.val < 256 := hj
      have en : ∀ w : WordsK, Refine.Nilas.nat w.val (256 * i.val + j.val) = ((w.val[i.val]!).val[j.val]!).val := fun w => by
        rw [Refine.Nilas.nat, show (256 * i.val + j.val) / 256 = i.val by omega, show (256 * i.val + j.val) % 256 = j.val by omega]
      unfold coordinator.reduced_loop0_loop0.body
      simp only [e', bind_tc_ok, uncurry_apply_pair, aidx v i hi, aidx (v.val[i.val]!) j hj]
      apply spec_bind (Refine.Mldsa.reduce_once_spec _ (by
        have := hv (256 * i.val + j.val) (by omega); rw [en] at this; exact this.trans (by decide)))
      intro y hy
      step as ⟨a, back, ha, hb⟩
      step as ⟨a2, ha2⟩
      refine ⟨_, rfl, fun p hp => ?_⟩
      have l6 : u.val.length = 6 := u.property
      have l256 : a.val.length = 256 := a.property
      rw [Refine.Nilas.nat, hb, Array.set_val_eq, set_get! _ _ _ (by omega)]
      split
      · rw [ha2, Array.set_val_eq, set_get! _ _ _ (by omega)]
        split
        · rw [hy, show p = 256 * i.val + j.val by omega, en]
        · rw [← hu p (by omega), Refine.Nilas.nat, ha, ‹p / 256 = _›, getElem!_pos u.val i.val (by omega)]
      · exact hu p (by omega)
    · intro jt jt' u e' hu
      unfold coordinator.reduced_loop0_loop0.body
      simp only [e', bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hu⟩
  · intro it it' o e h
    rw [k_val] at h
    unfold coordinator.reduced_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, fun p hp => by rw [h p hp]; exact Nat.mod_lt _ (by decide),
      funext fun p => by rw [modQ, h p p.isLt, ZMod.natCast_mod]; rfl⟩

theorem key_sum_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (K : Slice U8)
    (hK : ∀ i ∈ nats K.val, i ∈ nats x.dealers.val) : coordinator.Counted.key_sum x grp K ⦃ r => Within q 6 r.val ∧ modQ 6 r.val =
      ((nats K.val).map fun i => bodyOf ((countedOf x).body g i (sort O g (shapeOf x.opened.shape) (bytes x.deal.val) i).key)).sum ⦄ := by
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  unfold coordinator.Counted.key_sum coordinator.Counted.key_sum_loop
  refine index_loop _ (fun k (s : WordsK) => Within q 6 s.val ∧ modQ 6 s.val = (((nats K.val).take k).map fun i =>
    bodyOf ((countedOf x).body g i (sort O g (shapeOf x.opened.shape) (bytes x.deal.val) i).key)).sum) _ 0#usize K.len _ (by simp)
    ⟨fun p hp => by rw [nat_zero hp]; decide, funext fun p => by rw [modQ, nat_zero p.isLt]; simp⟩ ?_ ?_
  · rintro j it it' s hj e ⟨h1, h2⟩
    have hj' : j.val < K.val.length := by simpa using hj
    unfold coordinator.Counted.key_sum_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget K rfl hj']
    apply spec_bind (sort_spec U _ hf x.deal _)
    intro t ht
    have ek : t.key.val = _ := congrArg Sorted.key ht
    have lk := (sort_facts (O := O) U.group.ok hf (bytes x.deal.val) (K.val[j.val]!).val).1
    apply spec_bind (body_spec U.group x hx _ t.key (hK _ (nats_get _ _ ▸ get_mem (by simpa using hj')))
      (by rw [ek]; unfold Shape.lots; omega))
    rintro b ⟨hb, lb⟩
    rw [ek] at hb
    rw [if_pos (ek ▸ lk)] at lb
    apply spec_bind (read_vec b _ (by simp [qbits_val]) qbits_val.le (by rw [qbits_val, lb]))
    rintro a ⟨a1, a2⟩
    rw [qbits_val] at a1 a2
    apply spec_bind (reduced_spec a a1)
    rintro a' ⟨r1, r2⟩
    apply spec_bind (turn_q s a' 0#u16 h1 r1 (by decide))
    rintro s' ⟨t1, t2⟩
    refine (spec_ok _).2 ⟨_, rfl, t1, ?_⟩
    rw [t2, take_succ! _ (by simpa using hj'), List.map_append, List.sum_append, ← h2, List.map_singleton, List.sum_singleton,
      nats_get, ← hb, r2, show (((0#u16).val : ℕ) : ZMod 512) = 0 from rfl, rot_zero]
    exact congrArg _ (funext fun p => by rw [modQ, a2 p p.isLt]; rfl)
  · rintro it it' s e h
    unfold coordinator.Counted.key_sum_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

/-- The layout names nonce lots of counted dealers. -/
def Names (g : Group) (x : coordinator.Counted) (y : Layout) : Prop := y.Ok g ∧ (∀ i ∈ y.dealers, i ∈ nats x.dealers.val) ∧
  ∀ l ∈ y.kept, ∀ a ∈ l, (shapeOf x.opened.shape).keyLots ≤ a ∧ a < (shapeOf x.opened.shape).lots g
theorem Names.place {x y} (h : Names g x y) {v j : ℕ} (hv : v < y.nonces) (hj : j < g.f + 1) : (y.place v j).1 ∈ nats x.dealers.val ∧
    (shapeOf x.opened.shape).keyLots ≤ (y.place v j).2 ∧ (y.place v j).2 < (shapeOf x.opened.shape).lots g := by
  obtain ⟨a, l, hl, b⟩ := place_mem h.1 hv (h.1.1 ▸ hj)
  exact ⟨h.2.1 _ a, h.2.2 l hl _ b⟩
theorem names_layout (hg : g.Ok) {x : coordinator.Counted} (hx : (countedOf x).Ok g) {P : List ℕ}
    (hP : ∀ i ∈ P, i ∈ nats x.dealers.val) : Names g x (layout O g (shapeOf x.opened.shape) (bytes x.deal.val) P) :=
  ⟨layout_ok hg hx.1.1 _ _, hP, fun l hl => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
    exact (sort_facts hg hx.1.1 _ i).2.2.2.2.2.1⟩

theorem nonce_sum_spec (h : GroupIs grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (y : lot.Layout) (v : Usize)
    (hy : Names g x (layoutOf y)) (hv : v.val < y.nonces.val) : coordinator.Counted.nonce_sum x grp y v ⦃ r =>
      Within (2 ^ g.b) 6 r.val ∧ modB g.b 6 r.val = (countedOf x).nonceSum g (layoutOf y) v.val ⦄ := by
  obtain ⟨-, -, -, -, s5, s6, s7, -⟩ := group_sizes h.ok
  have hf := h.f
  have big := usize_big
  have eb : grp.row.w_bits.val = g.b := by rw [h.row]; rfl
  have ew : y.width.val = g.f + 1 := hy.1.1
  unfold coordinator.Counted.nonce_sum coordinator.Counted.nonce_sum_loop
  dsimp only
  step as ⟨e, he⟩
  refine index_loop _ (fun k (s : WordsK) => Within (2 ^ g.b) 6 s.val ∧ modB g.b 6 s.val = (((List.range k).map
    ((layoutOf y).place v.val)).map fun e => padFrom g.b ((countedOf x).body g e.1 e.2)).sum) _ 0#usize e _ (by simp)
    ⟨fun p hp => by rw [nat_zero hp]; positivity, funext fun p => by rw [modB, nat_zero p.isLt]; simp⟩ ?_ ?_
  · rintro j it it' s hj e' ⟨h1, h2⟩
    obtain ⟨n1, n2, n3⟩ := hy.place hv (show j.val < g.f + 1 by omega)
    unfold coordinator.Counted.nonce_sum_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (place_spec h.ok y hy.1 v j hv (by omega))
    rintro ⟨i, a⟩ hp
    replace hp : (i.val, a.val) = _ := hp
    rw [← hp] at n1 n2 n3
    simp only [uncurry_apply_pair]
    apply spec_bind (body_spec h x hx i a n1 n3)
    rintro b ⟨hb, lb⟩
    rw [if_neg (not_lt.2 n2)] at lb
    apply spec_bind (read_vec b _ (by omega) (by omega) (by rw [eb, lb]))
    rintro u ⟨a1, a2⟩
    apply spec_bind (turn_bits s u 0#u16 _ (by omega) (by omega) a1 (by decide))
    rintro s' ⟨t1, t2⟩
    rw [eb] at t1 t2 a2
    refine (spec_ok _).2 ⟨_, rfl, t1, ?_⟩
    rw [t2, List.range_succ, List.map_append, List.map_append, List.sum_append, ← h2, List.map_singleton, List.map_singleton,
      List.sum_singleton, ← hp, ← hb, show (((0#u16).val : ℕ) : ZMod 512) = 0 from rfl, rot_zero]
    exact congrArg _ (funext fun p => by rw [modB, a2 p p.isLt]; rfl)
  · rintro it it' s e' h'
    unfold coordinator.Counted.nonce_sum_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [he, hf] at h'⟩

theorem marks_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (P : Slice U8)
    (hl : P.val.length ≤ 256) (hP : ∀ i ∈ nats P.val, i ∈ nats x.dealers.val) : coordinator.Counted.marks x grp P ⦃ r =>
      let y := layout O g (shapeOf x.opened.shape) (bytes x.deal.val) (nats P.val)
      bytes r.val = (List.range y.nonces).flatMap (fun v => short O "range-keys/mark" (padBytes ((countedOf x).nonceSum g y v))) ∧
        r.val.length ≤ 32 * 8192 ⦄ := by
  obtain ⟨-, -, -, -, -, s6, s7, -⟩ := group_sizes U.group.ok
  have big := usize_big
  have eb : grp.row.w_bits.val = g.b := by rw [U.group.row]; rfl
  unfold coordinator.Counted.marks coordinator.Counted.marks_loop
  apply spec_bind (layout_new_spec U _ hx.1.1 x.deal P hl)
  intro y hy
  have nm : Names g x (layoutOf y) := hy ▸ names_layout U.group.ok hx hP
  have ny : y.nonces.val ≤ 8192 := nm.1.2.2.1
  rw [← hy]
  refine spec_mono (flat_loop _ _ 32 0#usize y.nonces y.nonces.val _ (by simp) ?_ ?_) fun r hr =>
    ⟨by rw [hr.1, List.range_eq_range']; rfl, by have := hr.2; simp at this; omega⟩
  · intro v it it' o _ hv e ho
    rw [new_val, List.length_nil] at ho
    unfold coordinator.Counted.marks_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    apply spec_bind (nonce_sum_spec U.group x hx y v nm (by simpa using hv))
    rintro s ⟨r1, r2⟩
    apply spec_bind (put_pad_spec _ _ _ _ k_val (by omega) (by omega) (by rw [to_slice_val]; exact s.property)
      (by rwa [to_slice_val, eb]) (by simp; omega))
    intro b hb
    rw [to_slice_val, eb, r2, new_val, bytes_nil, List.nil_append] at hb
    apply spec_bind (label_mark_spec U.runs _)
    intro m hm
    apply spec_bind (aext 32 o m (by omega))
    rintro o1 ⟨b1, l1⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [b1, hm, deref_val, hb], by omega⟩
  · intro it it' o e
    unfold coordinator.Counted.marks_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem shuffled_spec (P : Slice U8) (draws : Slice U32) (d : ℕ → ℕ) (hl : P.val.length ≤ draws.val.length)
    (hd : ∀ j < P.val.length, (draws.val[j]!).val = d j) :
    coordinator.shuffled P draws ⦃ r => nats r.val = shuffled (nats P.val) d P.val.length ⦄ := by
  unfold coordinator.shuffled coordinator.shuffled_loop
  apply spec_bind (to_vec_spec P)
  intro order ho
  have hdl : P.val.length ≤ Usize.max := P.property
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = shuffled (nats P.val) d k) _ 0#usize P.len order
    (by simp) (by rw [ho]; rfl) ?_ ?_
  · intro j it it' o hj hn h1
    have hj' : j.val < P.val.length := by simpa using hj
    have l1 : o.val.length = P.val.length := by
      rw [← nats_length, h1, (shuffled_perm _ d (by simp; omega)).length_eq, nats_length]
    unfold coordinator.shuffled_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair, sget draws rfl (show j.val < _ by omega), alloc.vec.Vec.deref_mut, lift]
    step as ⟨e, he⟩
    step as ⟨w, hw⟩
    have ew : w.val = d j.val % (P.val.length - j.val) := by rw [hw, he, ← hd _ hj']; simp
    have lw : w.val < P.val.length - j.val := ew ▸ Nat.mod_lt _ (by omega)
    step as ⟨r, hr⟩
    have sv : o.slice.val = o.val := rfl
    apply spec_bind (core.slice.Slice.swap_spec o.slice j r (by rw [Slice.length, sv]; omega) (by rw [Slice.length, sv]; omega))
    rintro s ⟨s1, s2, s3, s4⟩
    rw [sv] at s2 s3 s4
    have ls : s.val.length = P.val.length := s1.trans l1
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [shuffled, ← h1, nats_length P.val, ← ew, ← hr, vec_mk_val]
    refine list_ext! (by simp [ls, l1]) fun x _ => ?_
    rw [set_get! _ _ _ (by simp; omega), set_get! _ _ _ (by simp; omega), nats_get, nats_get, nats_get, nats_get]
    split_ifs with c1 c2
    · rw [c1, s2]
    · rw [c2, s3]
    · rw [s4 x c1 c2]
  · intro it it' o hn h
    unfold coordinator.shuffled_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem first_of_spec (h : GroupIs grp g) (P : Slice U8) (hl : g.f + 1 ≤ P.val.length) (hP : ∀ i ∈ nats P.val, 1 ≤ i ∧ i ≤ g.n) :
    coordinator.first_of grp P ⦃ r => nats r.val = g.parties.filter (· ∈ (nats P.val).take (g.f + 1)) ⦄ := by
  obtain ⟨-, s2, -, -, s5, -⟩ := group_sizes h.ok
  have hn := h.n
  have hf := h.f
  have big := usize_big
  unfold coordinator.first_of coordinator.first_of_loop
  apply spec_bind (vfill _ _ grp.n rfl)
  intro m hm
  step as ⟨e, he⟩
  apply spec_bind (index_loop _ (fun k (s : alloc.vec.Vec Bool) => s.val.length = g.n ∧
    ∀ i, 1 ≤ i → (s.val[i - 1]! = true ↔ i ∈ (nats P.val).take k)) (fun s => s.val.length = g.n ∧
    ∀ i, 1 ≤ i → (s.val[i - 1]! = true ↔ i ∈ (nats P.val).take (g.f + 1))) 0#usize e m (by simp)
    ⟨by simp [hm, hn], fun i _ => by by_cases c : i - 1 < grp.n.val <;> simp [hm, c]⟩ ?_ ?_)
  · rintro s ⟨h1, h2⟩
    refine spec_mono (marked_spec _ (by rw [deref_val]; omega)) fun r hr => ?_
    rw [hr, deref_val, h1]
    exact List.filter_congr fun i hi => by rw [Bool.eq_iff_iff, h2 i (mem_upto.1 hi).1, decide_eq_true_eq]
  · rintro j it it' s hj e' ⟨h1, h2⟩
    have hj' : j.val < (nats P.val).length := by rw [nats_length]; omega
    have mm := hP _ (get_mem hj')
    rw [nats_get] at mm
    have ci : (UScalar.cast .Usize P.val[j.val]!).val = (P.val[j.val]!).val := by scalar_tac
    obtain ⟨u, eu, hu⟩ := less (UScalar.cast .Usize P.val[j.val]!) (k := (P.val[j.val]!).val - 1) (by omega)
    unfold coordinator.first_of_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, sget P rfl (show j.val < _ by omega), lift, eu]
    apply spec_bind (vmut s u (by omega))
    rintro ⟨_, back⟩ ⟨-, w⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [w, h1], fun i i1 => ?_⟩
    rw [w, set_true (by omega), h2 i i1, take_succ! _ hj', nats_get, List.mem_append, List.mem_singleton]
    exact or_congr_right (by omega)
  · rintro it it' s e' h'
    unfold coordinator.first_of_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [he, hf] at h'⟩

end Refine.RangeKeys
