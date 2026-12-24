import Refine.RangeKeys.Proof.Seals
/-! # Round 3: deal -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem base_mem (hg : g.Ok) (i : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h : j < g.f + 1) : 1 ≤ (g.base i)[j]! ∧ (g.base i)[j]! ≤ g.n := by
  obtain ⟨s1, -⟩ := group_sizes hg
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have : (i + j) % g.n < g.n := Nat.mod_lt _ (by omega)
  rw [Group.base, List.getElem!_cons_succ, range_map_get _ (by omega)]
  omega
theorem base_length (i : ℕ) : (g.base i).length = g.f + 1 := by simp [Group.base]

theorem base_rows_spec [X : Ext] (U : Under X O grp g) (sid : A64) (me : Usize) (v : alloc.vec.Vec U32) (k : keygen.Keys)
    {keys eks} (hk : KeysAre g k keys eks) (hm : me.val ≤ g.n) (hv : Red v.val) :
    keygen.base_rows grp sid me v k ⦃ r => BaseRows g r.val.val v.val.length ∧
      rowsOf r.val.val = baseRows O g (bytes sid.val) me.val (fq v.val) keys ⦄ := by
  obtain ⟨-, s2, -, -, s5, -⟩ := group_sizes U.group.ok
  have big := usize_big
  unfold keygen.base_rows keygen.base_rows_loop
  simp only [znew, zmut, bind_tc_ok, uncurry_apply_pair]
  apply spec_bind (base_spec U.group me hm)
  rintro p ⟨hp, -⟩
  have lp : p.val.length = g.f + 1 := by rw [← nats_length, hp, base_length]
  apply spec_bind (vpush _ v (by simp; omega))
  rintro v1 ⟨h1, -⟩
  let row (l : ℕ) := stream O (bytes sid.val) me.val l keys[l - 1]!.2 (fq v.val).length
  refine party_loop _ (fun j (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) => z.val.val.length = j + 1 ∧
    AllRed z.val.val ∧ (∀ r ∈ z.val.val, r.val.length = v.val.length) ∧
    rowsOf z.val.val = fq v.val :: ((g.base me.val).tail.take j).map row) _ g.f p.len _ (by simpa using lp)
    (by simp [h1, AllRed, hv, rowsOf]) ?_ ?_
  · rintro i j it it' z hi hj e ⟨a1, a2, a3, a4⟩
    have mb := base_mem U.group.ok me.val (j := j + 1) (by omega) (by omega)
    unfold keygen.base_rows_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zmut, zref, lift]
    apply spec_bind (vidx p i (by omega))
    intro y hy
    have ey : y.val = (g.base me.val)[j + 1]! := by rw [hy, ← hp, nats_get, hi]
    have cy : (UScalar.cast .Usize y).val = y.val := by scalar_tac
    step as ⟨i3, hi3⟩
    apply spec_bind (vidx _ i3 (by have := hk.2.1; omega))
    intro a ha
    apply spec_bind (label_stream_spec U.runs sid _ _ a _)
    rintro s ⟨r1, r2, r3⟩
    apply spec_bind (vpush _ s (by omega))
    rintro z1 ⟨b1, l1⟩
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, fun r hr => ?_, fun r hr => ?_, ?_⟩
    · rw [b1] at hr; exact (List.mem_append.1 hr).elim (a2 r) fun c => List.mem_singleton.1 c ▸ r1
    · rw [b1] at hr; exact (List.mem_append.1 hr).elim (a3 r) fun c => List.mem_singleton.1 c ▸ by simpa using r2
    · have t : (g.base me.val).tail[j]! = y.val := by rw [ey, Group.base]; rfl
      rw [small_cast8 me (by omega), small_cast8 _ (by omega), cy, ha, hi3, cy,
        show bytes _ = keys[y.val - 1]!.2 from congrArg Prod.snd (hk.2.2.2 y.val (by omega) (by omega)).1, vec_len_val] at r3
      rw [b1, take_succ! _ (by simp [base_length]; omega), t, List.map_append, ← List.cons_append, ← a4]
      simp [rowsOf, r3, row]
  · rintro it it' z e ⟨a1, a2, a3, a4⟩
    unfold keygen.base_rows_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ⟨a1, a2, a3⟩, by rw [a4, List.take_of_length_le (by simp [base_length])]; rfl⟩

theorem parcels_spec [X : Ext] (U : Under X O grp g) (sid : A64) (me : Usize) (rows : Slice (alloc.vec.Vec U32))
    (k : keygen.Keys) (front : alloc.vec.Vec U8) (d : Dealing) (n : ℕ) (hk : KeysAre g k d.keys d.eks) (hm : me.val ≤ g.n)
    (hr : BaseRows g rows.val n) (hd : rowsOf rows.val = d.rows) (hn' : n ≤ 2 ^ 24) (hf : front.val.length = 128) :
    keygen.parcels grp sid me rows k front ⦃ out f =>
      bytes out.val = g.parties.flatMap (d.sent O g (bytes sid.val) me.val) ∧ out.val.length ≤ 2 ^ 34 ∧
      bytes f.val = bytes front.val ++ g.parties.flatMap (fun l => if d.keys[l - 1]!.1 = [] then zeros 64
        else leaf O d.eks[l - 1]! (d.sent O g (bytes sid.val) me.val l)) ∧ f.val.length ≤ 2 ^ 32 ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have pl : packedLen n ≤ 2 ^ 26 := by unfold packedLen; omega
  unfold keygen.parcels keygen.parcels_loop
  step as ⟨e, he⟩
  refine party_loop _ (fun j (s : alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    bytes s.2.val = (List.range' 1 j).flatMap (d.sent O g (bytes sid.val) me.val) ∧ s.2.val.length ≤ 2 ^ 27 * j ∧
    bytes s.1.val = bytes front.val ++ (List.range' 1 j).flatMap (fun l => if d.keys[l - 1]!.1 = [] then zeros 64
      else leaf O d.eks[l - 1]! (d.sent O g (bytes sid.val) me.val l)) ∧ s.1.val.length = 128 + 64 * j) _ g.n e _ (by omega)
    (by simp [hf]) ?_ ?_
  · rintro i j it it' ⟨f, out⟩ hi hj e' ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    obtain ⟨k1, k2, k3, k4⟩ := hk
    obtain ⟨k5, k6, k7⟩ := k4 (j + 1) (by omega) (by omega)
    have k8 := congrArg Prod.fst k5
    have k9 := congrArg Prod.snd k5
    dsimp only at k8 k9
    unfold keygen.parcels_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, zref, lift]
    step as ⟨i2, hi2⟩
    apply spec_bind (vidx _ i2 (by omega))
    intro c hc
    rw [hi2, hi] at hc
    step as ⟨b, hb⟩
    split
    · have c0 : d.keys[j + 1 - 1]!.1 = [] := by rw [← k8, ← hc]; simp_all
      apply spec_bind (aext 64 f _ (by omega))
      rintro f1 ⟨b1, l1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_, by dsimp only; omega⟩
      · rw [upto_succ, List.flatMap_append, ← a1, List.flatMap_singleton, Dealing.sent, if_pos c0, List.append_nil]
      · rw [b1, upto_succ, List.flatMap_append, a3, List.flatMap_singleton, if_pos c0, bytes_zeros', List.append_assoc]; rfl
    · have c0 : d.keys[j + 1 - 1]!.1 ≠ [] := by
        rw [← k8, ← hc]; intro z
        exact ‹¬ _› (by rw [hb]; simpa using congrArg List.length z)
      step as ⟨i3, hi3⟩
      apply spec_bind (vidx _ i3 (by omega))
      intro c' hc'
      step as ⟨i4, hi4⟩
      apply spec_bind (vidx _ i4 (by omega))
      intro s hs
      rw [hi3, hi] at hc'
      rw [hi4, hi] at hs
      apply spec_bind (parcel_spec U sid me rows i _ s n hm (by omega) hr (by omega) (by rw [deref_val, hc']; exact k6))
      rintro p ⟨p1, p2⟩
      rw [deref_val, hc', hs, k8, k9, hd, hi] at p1
      replace p1 : bytes p.val = d.sent O g (bytes sid.val) me.val (j + 1) := p1.trans (if_neg c0).symm
      step as ⟨i5, hi5⟩
      apply spec_bind (vidx _ i5 (by omega))
      intro a ha
      apply spec_bind (label_leaf_spec U.runs _ _ (by rw [alen64, deref_val]; omega))
      intro lf hl
      rw [to_slice_val, deref_val, p1, ha, hi5, hi, k7] at hl
      apply spec_bind (aext 64 f _ (by omega))
      rintro f1 ⟨b1, l1⟩
      apply spec_bind (dext out p (by omega))
      rintro o1 ⟨b2, l2⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_, by dsimp only; omega⟩
      · rw [b2, upto_succ, List.flatMap_append, ← a1, List.flatMap_singleton, p1]
      · rw [b1, upto_succ, List.flatMap_append, a3, List.flatMap_singleton, if_neg c0, hl, List.append_assoc]
  · rintro it it' ⟨f, out⟩ e' ⟨a1, a2, a3, a4⟩
    unfold keygen.parcels_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    dsimp only at a2 a4
    exact (spec_ok _).2 ⟨_, rfl, a1, by omega, a3, by omega⟩

theorem outgoing_spec [X : Ext] (U : Under X O grp g) (sid : A64) (me : Usize) (k : keygen.Keys) {keys eks}
    (hk : KeysAre g k keys eks) (hm : me.val ≤ g.n) : keygen.outgoing grp sid me k ⦃ r => linksOf r =
      ⟨me.val, g.parties.map fun l => tagKey O (bytes sid.val) me.val l keys[l - 1]!.2,
        g.parties.map fun l => tagKey O (bytes sid.val) me.val l keys[l - 1]!.2, .replicate g.n false⟩ ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  unfold keygen.outgoing keygen.outgoing_loop
  dsimp only
  step as ⟨e, he⟩
  apply spec_bind (party_loop _ (fun j (v : alloc.vec.Vec A32) => arrays v.val =
    (List.range' 1 j).map fun l => tagKey O (bytes sid.val) me.val l keys[l - 1]!.2)
    (fun v => arrays v.val = g.parties.map fun l => tagKey O (bytes sid.val) me.val l keys[l - 1]!.2) g.n e _ (by omega)
    (by simp [arrays, alloc.vec.Vec.with_capacity]) ?_ ?_)
  · intro out ho
    obtain ⟨s', e', h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 32#usize core.clone.CloneU8).clone)
      (s := out.slice) fun a _ => array_clone a)
    have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize core.clone.CloneU8) out = ok out := by
      simp [alloc.vec.CloneVec.clone, e', ← h]
    simp only [cl, bind_tc_ok]
    apply spec_bind (vfill _ _ grp.n rfl)
    intro v1 hv1
    refine (spec_ok _).2 ?_
    simp only [linksOf, ho, hv1, hn]
  · rintro i j it it' v hi hj e' a1
    have lv : v.val.length = j := by simpa using congrArg List.length a1
    unfold keygen.outgoing_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, zref, lift]
    step as ⟨i2, hi2⟩
    apply spec_bind (vidx _ i2 (by have := hk.2.1; omega))
    intro s hs
    apply spec_bind (label_tag_key_spec U.runs sid _ _ s)
    intro t ht
    rw [small_cast8 me (by omega), small_cast8 i (by omega), hs, hi2, hi,
      show bytes _ = keys[j + 1 - 1]!.2 from congrArg Prod.snd (hk.2.2.2 (j + 1) (by omega) (by omega)).1] at ht
    apply spec_bind (vpush v t (by omega))
    rintro v1 ⟨b1, -⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [b1, upto_succ, List.map_append, ← a1, List.map_singleton, ← ht]
    simp [arrays]
  · rintro it it' v e' a1
    unfold keygen.outgoing_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1⟩

theorem backed_lives_spec (h : GroupIs grp g) (P : Slice Usize) (lives : Slice U8) (hP : Inside g (nats P.val))
    (hl : lives.val.length = 64 * g.n) : keygen.backed_lives grp P lives ⦃ r => arrays r.val =
      g.parties.map fun l => if l ∈ nats P.val then cut (bytes lives.val) (64 * (l - 1)) 64 else zeros 64 ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  generalize hQ : nats P.val = Q at hP
  have lQ : Q.length = P.val.length := by rw [← hQ, nats_length]
  unfold keygen.backed_lives keygen.backed_lives_loop
  dsimp only
  apply spec_bind (vfill _ _ grp.n (array_clone _))
  intro v hv
  refine index_loop _ (fun j (o : alloc.vec.Vec A64) => o.val.length = g.n ∧ ∀ l, 1 ≤ l → l ≤ g.n → bytes (o.val[l - 1]!).val =
    if l ∈ Q.take j then cut (bytes lives.val) (64 * (l - 1)) 64 else zeros 64) _ 0#usize P.len v (by simp)
    ⟨by simp [hv, hn], fun l l1 l2 => ?_⟩ ?_ ?_
  · rw [hv, getElem!_pos _ _ (by simp; omega), List.getElem_replicate, bytes_zeros']; simp
  · rintro j it it' o hj e ⟨a1, a2⟩
    have hj' : j.val < P.val.length := by simpa using hj
    have jQ : j.val < Q.length := by omega
    have em : (P.val[j.val]!).val = Q[j.val]! := by rw [← hQ, nats_get]
    have mm := hP.2.2 _ (get_mem jQ)
    unfold keygen.backed_lives_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (sidx P j hj')
    rintro _ rfl
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    apply spec_bind (digest_from_spec lives i2 (by omega))
    intro a ha
    apply spec_bind (sidx P j hj')
    rintro _ rfl
    step as ⟨i4, hi4⟩
    apply spec_bind (vmut' o i4 (by omega))
    rintro ⟨_, back⟩ ⟨-, w⟩
    refine (spec_ok _).2 ⟨_, rfl, by simp [w, a1], fun l l1 l2 => ?_⟩
    rw [w, set_get! _ _ _ (by omega), take_succ! Q jQ, hi4, em]
    by_cases c : l = Q[j.val]!
    · rw [if_pos (by omega), if_pos (List.mem_append_right _ (List.mem_singleton.2 c)), ha, hi2, hi1, em, c]
    · rw [if_neg (by omega), a2 l l1 l2]
      simp only [List.mem_append, List.mem_singleton, c, or_false]
  · rintro it it' o e ⟨a1, a2⟩
    unfold keygen.backed_lives_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, upto_ext (by simp [a1]) fun l l1 l2 => ?_⟩
    rw [arrays_get _ _ (by omega), a2 l l1 l2, List.take_of_length_le (by simp [lQ])]

end Refine.RangeKeys
