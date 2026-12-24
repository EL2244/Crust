import Refine.RangeKeys.Proof.Lot
/-! # deal.rs: scores, points, parcels and seals -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

/-- Rows at the base of a dealer: f + 1 rows of n values below q. -/
def BaseRows (g : Group) (rows : List (alloc.vec.Vec U32)) (n : ℕ) : Prop :=
  rows.length = g.f + 1 ∧ AllRed rows ∧ ∀ r ∈ rows, r.val.length = n

theorem tests_val : shape.DEGREE_TESTS.val = 8 := by simp [shape.DEGREE_TESTS]
theorem ct_val : shape.CT_LEN.val = 1568 := by simp [shape.CT_LEN]
theorem once_val : shape.ONCE_LEN.val = 2592 := by simp [shape.ONCE_LEN]
theorem small_cast8 (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem small_cast32 (x : Usize) (h : x.val < 256) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h.trans (by decide))
theorem count_bounds (hg : g.Ok) : g.n ≤ 128 ∧ g.f ≤ 42 := by
  have : g.n ≤ 128 := hg.1.2.2.1
  exact ⟨this, by rw [Group.f]; omega⟩
theorem copy32 (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  step as ⟨r, e⟩
  rw [e]; rfl
theorem slice_zero {α : Type} (l : List α) (n : ℕ) : l.slice 0 n = l.take n := rfl
theorem extend32 (v : alloc.vec.Vec U32) (s : Slice U32) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_spec' _ (fun _ => rfl) v s h

@[step] theorem scores_spec (v : Slice U32) (lots : Usize) (w : Slice U32) (hv : Red v.val) (hw : Red w.val) (hl : lots.val ≤ 10240)
    (h1 : 1314 * lots.val + 8 ≤ v.val.length) (h2 : 8 * (1314 + lots.val) ≤ w.val.length) :
    deal.scores v lots w ⦃ r => Red r.val ∧ r.val.length = 8 ∧ fq r.val = scores (fq v.val) lots.val (fq w.val) ⦄ := by
  unfold deal.scores deal.scores_loop
  have h8 := tests_val
  have big := usize_big
  step as ⟨all, ha⟩
  have la : all.val.length = lots.val := by simpa using congrArg List.length ha
  refine spec_mono (push_loop _ (fun r (y : U32) => y.val < q ∧ (y.val : Fq) =
    (fq v.val)[1314 * lots.val + r]! + score (fq v.val) (List.range lots.val) 0 (fq w.val) r) _ _ rfl ?_ ?_) ?_
  · intro r it it' x hr hn hx
    unfold deal.scores_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨p, hp⟩
    step as ⟨p1, hp1⟩
    step as ⟨u, hu⟩
    have eu : u = v.val[1314 * lots.val + r.val]! := by rw [hu, getElem!_pos v.val _ (by omega)]; congr 1; rw [hp1, hp, hc]
    apply spec_bind (score_spec v all.deref 0#usize w r hv hw (by simp) (fun z hz => ?_) ?_)
    · rintro s ⟨s1, s2⟩
      have ru : u.val < q := eu ▸ hv.get _
      step with add_q as ⟨y, y1, y2⟩
      step as ⟨x', hx'⟩
      exact ⟨y, x', y1, by rw [y2, s2, fq_get, ← eu, deref_val, ha]; rfl, hx', rfl⟩
    · rw [deref_val, la]
      exact (Nat.mul_le_mul_right _ (show r.val + 1 ≤ 8 by omega)).trans h2
    · have : z.val ∈ nats all.val := List.mem_map_of_mem (by simpa using hz)
      rw [ha, List.mem_range] at this; omega
  · intro it it' x hn
    unfold deal.scores_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rintro r ⟨l1, l2⟩
    rw [h8] at l1 l2
    exact ⟨red_of_get fun i hi => (l2 i (l1 ▸ hi)).1, l1, fq_eq_map l1 fun i hi => (l2 i hi).2⟩

@[step] theorem test_weights_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (sid : A64) (i : U8)
    (front : Slice U8) (hf : front.val.length ≤ 2 ^ 60) : deal.test_weights grp sh sid i front ⦃ w =>
      Red w.val ∧ w.val.length = 8 * (1314 + (shapeOf sh).lots g) ∧
        fq w.val = testWeights O g (shapeOf sh) (bytes sid.val) i.val (bytes front.val) ⦄ := by
  unfold deal.test_weights
  have hX := U.runs
  have hG := U.group
  have hW := U.wide
  have h8 := tests_val
  have big := usize_big
  obtain ⟨-, -, -, -, -, -, -, -, -, k, -⟩ := sizes hG.ok hs
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  apply spec_bind (weight_count_spec _ n (by rw [h8]; omega) (by omega))
  intro m hm
  refine spec_mono (label_weights_spec hX a m) ?_
  rintro w ⟨w1, w2, w3⟩
  rw [h8, hn] at hm
  exact ⟨w1, hm ▸ w2, by rw [w3, ha, hm, testWeights]⟩

/-- The weights that carry the base of dealer i to party l. -/
theorem base_weights (h : GroupIs grp g) (i l : Usize) (hi : i.val ≤ g.n) (hl : l.val ≤ g.n) {β : Type}
    {k : alloc.vec.Vec U32 → Result β} {P : β → Prop}
    (hk : ∀ w : alloc.vec.Vec U32, Red w.val → w.val.length = g.f + 1 → fq w.val = lagrange (points (g.base i.val)) l.val →
      k w ⦃ P ⦄) :
    (do let v ← shape.Group.base grp i
        let w ← share.lagrange v.deref (UScalar.cast .U32 l)
        k w) ⦃ P ⦄ := by
  obtain ⟨n128, -⟩ := count_bounds h.ok
  have e := small_cast32 l (by omega)
  step as ⟨v, v1, v2⟩
  apply spec_bind (lagrange_spec v.deref _ (by rwa [deref_val]) (by rw [e, q_val]; omega))
  rintro w ⟨w1, w2⟩
  rw [deref_val, fq_eq_points v.val, v1, e] at w2
  exact hk w w1 (by simpa [points, Group.base] using congrArg List.length w2) w2

@[step] theorem points_at_spec (h : GroupIs grp g) (i : Usize) (rows : Slice (alloc.vec.Vec U32)) (l : Usize) (n : ℕ) (hi : i.val ≤ g.n)
    (hl : l.val ≤ g.n) (hr : BaseRows g rows.val n) : deal.points_at grp i rows l ⦃ r =>
      Red r.val ∧ r.val.length = n ∧ fq r.val = pointsAt g i.val (rowsOf rows.val) l.val ⦄ := by
  unfold deal.points_at
  simp only [lift, bind_tc_ok]
  obtain ⟨-, f42⟩ := count_bounds h.ok
  obtain ⟨r1, r2, r3⟩ := hr
  refine base_weights h i l hi hl fun w w1 w2 w3 => ?_
  step as ⟨v, hv⟩
  have lv : v.val.length = n := r3 _ (hv ▸ List.getElem_mem _)
  refine spec_mono (blend_spec rows w.deref 0#usize v.len r2 (by rwa [deref_val]) (by rw [deref_val]; omega)
    (by rw [deref_val]; omega) fun j hj => ?_) ?_
  · rw [deref_val] at hj
    rw [getElem!_pos rows.val j (by omega), r3 _ (List.getElem_mem _)]; simp [lv]
  · rintro r ⟨a, b⟩
    have e : (rowsOf rows.val)[0]!.length = n := by rw [rowsOf_row, fq_length, getElem!_pos rows.val 0 (by omega), ← hv, lv]
    rw [deref_val, w3, vec_len_val, lv] at b
    exact ⟨a, by simpa using congrArg List.length b, by rw [b, pointsAt, e]; rfl⟩

@[step] theorem parcel_len_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (i l : Usize) (hi : i.val ≤ g.n)
    (hl : l.val ≤ g.n) : deal.parcel_len grp sh i l ⦃ n => n.val = parcelLen g (shapeOf sh) i.val l.val ⦄ := by
  unfold deal.parcel_len parcelLen
  have hc := ct_val
  have big := usize_big
  obtain ⟨-, -, -, -, -, -, -, -, -, k, -⟩ := sizes h.ok hs
  step as ⟨b, hb⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (hb.1 ‹_›), hc])
  · step as ⟨n, hn⟩
    have : n.val ≤ 1314 * 10240 + 8 := by rw [hn, Shape.values]; omega
    step as ⟨m, hm⟩
    have : m.val ≤ 2 ^ 30 := by rw [hm, packedLen]; omega
    step as ⟨r, hr⟩
    rw [if_neg (fun c => ‹¬ _› (hb.2 c)), hr, hc, hm, hn]

@[step] theorem parcel_spec [X : Ext] (U : Under X O grp g) (sid : A64) (i : Usize) (rows : Slice (alloc.vec.Vec U32)) (l : Usize)
    (ct : Slice U8) (s : A32) (n : ℕ) (hi : i.val ≤ g.n) (hl : l.val ≤ g.n) (hr : BaseRows g rows.val n) (hn : n ≤ 2 ^ 32)
    (hc : ct.val.length ≤ 1568) : deal.parcel grp sid i rows l ct s ⦃ r =>
      bytes r.val = parcel O g (bytes sid.val) i.val (rowsOf rows.val) l.val (bytes ct.val) (bytes s.val) ∧
        r.val.length ≤ 1568 + packedLen n ⦄ := by
  unfold deal.parcel parcel
  have hX := U.runs
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨n128, -⟩ := count_bounds hG.ok
  step as ⟨out, ho⟩
  step as ⟨b, hb⟩
  split
  · exact (WP.spec_ok _).2 ⟨by rw [if_pos (hb.1 ‹_›), ho], by rw [ho]; omega⟩
  rw [if_neg (fun c => ‹¬ _› (hb.2 c))]
  step with points_at_spec hG i rows l n hi hl hr as ⟨item, p1, p2, p3⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step as ⟨st, s1, s2, s3⟩
  rw [vec_len_val, p2] at s2 s3
  apply spec_bind (sub_values_spec item.slice st.deref p1 (by rwa [deref_val]) (by rw [deref_val, s2]; exact p2.le))
  rintro d ⟨d1, d2, d3⟩
  have d2' : d.val.length = n := d2.trans p2
  step
  step
  refine spec_mono (put_values_spec out _ (by simpa using d1) (by simp [ho, d2', packedLen]; omega)) fun r hr' => ?_
  have e : (rowsOf rows.val)[0]!.length = n := by
    rw [rowsOf_row, fq_length, getElem!_pos rows.val 0 (by rw [hr.1]; omega), hr.2.2 _ (List.getElem_mem _)]
  rw [deref_val, vec_mk_val d, ho] at hr'
  refine ⟨?_, ?_⟩
  · rw [hr', d3, deref_val, s3, small_cast8 i (by omega), small_cast8 l (by omega), e, ← p3]; rfl
  · have := congrArg List.length hr'
    simp only [bytes_length, List.length_append, pack_length, fq_length, d2'] at this; omega

@[step] theorem close_header_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (sid : A64) (i : U8)
    (rows : Slice (alloc.vec.Vec U32)) (front : alloc.vec.Vec U8) (hr : BaseRows g rows.val ((shapeOf sh).values g))
    (hf : front.val.length ≤ 2 ^ 32) : deal.close_header grp sh sid i rows front ⦃ r =>
      bytes r.val = bytes front.val ++ pack ((rowsOf rows.val).flatMap fun row => scores row ((shapeOf sh).lots g)
        (testWeights O g (shapeOf sh) (bytes sid.val) i.val (bytes front.val))) ∧ r.val.length ≤ 2 ^ 33 ⦄ := by
  unfold deal.close_header deal.close_header_loop
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨-, -, -, -, f42, -, -, -, -, k, -⟩ := sizes hG.ok hs
  obtain ⟨r1, r2, r3⟩ := hr
  apply spec_bind (test_weights_spec U sh hs sid i front.deref (by rw [deref_val]; omega))
  rintro w ⟨w1, w2, w3⟩
  rw [deref_val] at w3
  rw [← w3]
  let I (k : ℕ) (a : alloc.vec.Vec U32) : Prop := Red a.val ∧ a.val.length = 8 * k ∧
    fq a.val = ((rowsOf rows.val).take k).flatMap fun row => scores row ((shapeOf sh).lots g) (fq w.val)
  apply spec_bind (index_loop _ I (I rows.val.length) 0#usize rows.len (alloc.vec.Vec.new U32) (by simp)
    ⟨Red.nil, rfl, rfl⟩ ?_ ?_)
  · rintro a ⟨a1, a2, a3⟩
    step
    refine spec_mono (put_values_spec front _ (by rwa [deref_val]) (by rw [deref_val, a2, packedLen]; omega)) fun r h => ?_
    rw [deref_val] at h
    refine ⟨by rw [h, a3, List.take_of_length_le (by simp [rowsOf])], ?_⟩
    have := congrArg List.length h
    simp only [bytes_length, List.length_append, pack_length, fq_length, a2, packedLen] at this; omega
  · rintro j it it' a h1 hn ⟨a1, a2, a3⟩
    have hj : j.val < rows.val.length := by simpa using h1
    unfold deal.close_header_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨n, hn'⟩
    have mv : v ∈ rows.val := hv ▸ List.getElem_mem _
    apply spec_bind (scores_spec v.deref n w.deref (by rw [deref_val]; exact r2 _ mv) (by rwa [deref_val]) (by omega)
      (by rw [deref_val, r3 _ mv, hn', Shape.values]) (by rw [deref_val, w2, hn']))
    rintro s ⟨s1, s2, s3⟩
    apply spec_bind (extend32 a s.deref (by rw [deref_val]; omega))
    intro a' ha'
    rw [deref_val] at ha'
    refine (WP.spec_ok _).2 ⟨_, rfl, ha' ▸ a1.append s1, by simp [ha', a2, s2]; omega, ?_⟩
    rw [ha', fq_append, a3, s3, List.take_add_one, List.getElem?_eq_getElem (by simpa [rowsOf] using hj), deref_val, deref_val,
      hn', hv]
    simp [rowsOf]
  · intro it it' a hn hs
    unfold deal.close_header_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

@[step] theorem sealed_spec [X : Ext] (hX : Runs X O) (hw : Wide) (sid : A64) (i : Usize) (once header sl : Slice U8) (hi : i.val < 256)
    (hh : header.val.length ≤ 2 ^ 60) (hs : 2592 ≤ sl.val.length) : deal.sealed sid i once header sl ⦃ b =>
      b = true ↔ Sealed O (bytes sid.val) i.val (bytes once.val) (bytes header.val) (bytes sl.val) ⦄ := by
  unfold deal.sealed Sealed
  have ho := once_val
  simp only [lift, bind_tc_ok]
  step as ⟨d, hd⟩
  step as ⟨s, s1, _⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [to_slice_val, ha, s1, ho, slice_zero, bytes_take] at hb
  split
  · step as ⟨s2, t1, _⟩
    step as ⟨s5, t2, _⟩
    refine spec_mono (verify_spec hX _ s2 _ _ s5 (by simp)) fun r hr => ?_
    have e : bytes deal.DEAL.to_slice.val = label "range-keys/deal" := by rw [to_slice_val]; unfold deal.DEAL; decide
    rw [hr, e, t1, t2, ho, to_slice_val, hd, small_cast8 i hi, slice_zero, bytes_take, bytes_drop]
    exact ⟨fun c => ⟨hb.1 ‹_›, c⟩, fun c => c.2⟩
  · exact (WP.spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb.2 c.1) ‹_›⟩

@[step] theorem authentic_spec [X : Ext] (hX : Runs X O) (hw : Wide) (sid : A64) (i l : Usize) (once key header sl cms pc : Slice U8)
    (hi : i.val < 256) (h1 : 1 ≤ l.val) (hl : 128 + 64 * l.val ≤ header.val.length) (hh : header.val.length ≤ 2 ^ 60)
    (hs : 2592 ≤ sl.val.length) (hk : key.val.length + pc.val.length ≤ Usize.max) :
    deal.authentic sid i l once key header sl cms pc ⦃ b => b = true ↔ Authentic O (bytes sid.val)
      i.val l.val (bytes once.val) (bytes key.val) (bytes header.val) (bytes sl.val) (bytes cms.val) (bytes pc.val) ⦄ := by
  unfold deal.authentic Authentic
  have hW : 2 ^ 62 ≤ Usize.max := hw
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1, _⟩
  step as ⟨i2, e2⟩
  step as ⟨leaf, e3⟩
  step as ⟨s, s1, _⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [to_slice_val, ha, s1, slice_zero, bytes_take] at hb
  split
  · step as ⟨i3, e4⟩
    step as ⟨s2, t1, _⟩
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    rw [to_slice_val, ha1, t1, slice_eq_cut, bytes_cut, e4, Nat.add_sub_cancel_left, e3, e2, e1] at hb1
    split
    · exact spec_mono (sealed_spec hX hw sid i once header sl hi hh hs) fun r hr =>
        hr.trans ⟨fun c => ⟨hb.1 ‹_›, hb1.1 ‹_›, c⟩, fun c => c.2.2⟩
    · exact (WP.spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb1.2 c.2.1) ‹_›⟩
  · exact (WP.spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb.2 c.1) ‹_›⟩

@[step] theorem secret_of_spec [X : Ext] (hX : Runs X O) (seed : A64) (pc : Slice U8) (h : 1568 ≤ pc.val.length) :
    deal.secret_of seed pc ⦃ r => bytes r.val = O.decaps (bytes seed.val) ((bytes pc.val).take 1568) ⦄ := by
  unfold deal.secret_of
  have hc := ct_val
  step as ⟨s, back, s0, hb⟩
  step as ⟨s1, t1, t2⟩
  have l1 : s1.val.length = 1568 := by rw [t1, hc, slice_zero, List.length_take, min_eq_left h]
  have l0 : s.length = s1.length := by rw [Slice.length, Slice.length, s0, l1]; exact (Array.repeat 1568#usize 0#u8).property
  step as ⟨s2, e⟩
  have hv : (back s2).val = s1.val := by rw [hb, e]; exact Array.from_slice_val _ _ l1
  refine spec_mono (hX.decaps seed (back s2)) fun r hr => ?_
  rw [hr, hv, t1, hc, slice_zero, bytes_take]

@[step] theorem same_values_spec [X : Ext] (hX : Runs X O) (a b : Slice U32) (ha : Red a.val) (hb : Red b.val)
    (hl : a.val.length = b.val.length) : deal.same_values a b ⦃ r => r = true ↔ fq a.val = fq b.val ⦄ := by
  unfold deal.same_values deal.same_values_loop
  let I (k : ℕ) (d : U32) : Prop := d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!
  apply spec_bind (index_loop _ I (I a.val.length) 0#usize a.len 0#u32 (by simp) (by simp [I]) ?_ ?_)
  · intro d hd
    show WP.spec (X.ext_open _) _
    rw [hX.opens]
    refine (WP.spec_ok _).2 ?_
    rw [decide_eq_true_iff, fq_inj ha hb]
    exact ⟨fun e => list_ext! hl (hd.1 (e ▸ rfl)), fun e => UScalar.eq_of_val_eq (hd.2 fun j _ => e ▸ rfl)⟩
  · intro k it it' d h1 hn hs
    have hk : k.val < a.val.length := by simpa using h1
    unfold deal.same_values_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I] at hs ⊢
    rw [or_zero, xor_zero, hs, Nat.forall_lt_succ_right, hu, hv, getElem!_pos a.val _ hk, getElem!_pos b.val _ (hl ▸ hk)]
  · intro it it' s hn hs
    unfold deal.same_values_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

end Refine.RangeKeys
