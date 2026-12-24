import Refine.Freshet.Proof.Prepare.Lot
import Refine.Freshet.Proof.Prepare.Values
import Refine.Freshet.Proof.Puts
/-! # deal.rs: points, scores, leaves, parcels and seals -/
noncomputable section
namespace Refine.Freshet.Prepare.Deals
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.RangeKeys (vidx srange sto sfrom vto vfrom vpush vext aext dext vfill zmut zref znew uadd umul copy32 extend32 q_val
  small_cast8 small_cast32 fq_length fq_append fq_take fq_drop fq_cut bytes_cut cut_length rowsOf_row range_map_get list_ext!
  push_loop lagrange_spec blend_spec lagrange_len blend_length pack_length put_values_spec)

theorem deal_sizes : shape.SEED.val = 17 ∧ shape.CHUNK.val = 128 ∧ shape.LOW_TESTS.val = 16 ∧ shape.HIGH_TESTS.val = 10 ∧
    shape.KEM_LEN.val = 1568 ∧ shape.LEAF_LEN.val = 48 ∧ shape.ONCE_LEN.val = 2592 ∧ shape.OPENING_LEN.val = 48 := by
  simp [shape.SEED, shape.CHUNK, shape.LOW_TESTS, shape.HIGH_TESTS, shape.KEM_LEN, shape.LEAF_LEN, shape.ONCE_LEN, shape.OPENING_LEN]
theorem wipe_words (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (freshet.zeroize.Zeroize.Blanket freshet.U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) v
theorem rowsOf_length (l : List (alloc.vec.Vec U32)) : (rowsOf l).length = l.length := List.length_map _
theorem rowsOf_snoc (l : List (alloc.vec.Vec U32)) (v : alloc.vec.Vec U32) : rowsOf (l ++ [v]) = rowsOf l ++ [fq v.val] := by
  simp [rowsOf]
theorem allRed_snoc {l : List (alloc.vec.Vec U32)} {v : alloc.vec.Vec U32} (h : AllRed l) (hv : Red v.val) : AllRed (l ++ [v]) :=
  fun y hy => (List.mem_append.1 hy).elim (h y) fun e => List.mem_singleton.1 e ▸ hv
/-- A row of a list of rows of one length. -/
theorem sized_row {l : List (alloc.vec.Vec U32)} {n len : ℕ} (h : Sized (rowsOf l) n len) {j : ℕ} (hj : j < n) :
    l.length = n ∧ (l[j]!).val.length = len := by
  have e : l.length = n := (rowsOf_length l).symm.trans h.1
  refine ⟨e, ?_⟩
  rw [← fq_length, ← rowsOf_row]
  exact h.2 _ (Refine.QuorumLock.get_mem (h.1 ▸ hj))
theorem le_cast8 (i : Usize) : le 1 (UScalar.cast .U8 i).val = le 1 i.val := by
  rw [UScalar.cast_val_eq]
  simp [le, Fin.ofNat]

@[step] theorem _root_.Refine.Freshet.Prepare.add_stream_spec
    (d : deal.Dealing) (v : alloc.vec.Vec U32) (hd : DealingRed d) (hv : Red v.val)
    (h1 : 1 ≤ d.low.val.val.length) (h2 : d.low.val.val.length < 128) (h3 : d.high.val.val.length < 128)
    (hl : (dealingOf d).low[0]!.length ≤ v.val.length) :
    d.add_stream v ⦃ r => dealingOf r = (dealingOf d).addStream (fq v.val) ∧ DealingRed r ⦄ := by
  have big := usize_big
  have e0 : (dealingOf d).low[0]!.length = (d.low.val.val[0]!).val.length := by
    rw [dealingOf, rowsOf_row, fq_length]
  unfold deal.Dealing.add_stream
  simp only [zref, zmut, bind_tc_ok]
  apply spec_bind (vidx _ 0#usize h1); rintro _ rfl
  have ea : (d.low.val.val[(0#usize).val]!).len.val = (dealingOf d).low[0]!.length := by rw [vec_len_val, e0]; rfl
  apply spec_bind (vfrom _ _ (ea ▸ hl)); rintro s ⟨s1, -⟩
  apply spec_bind (copy32 s); intro v3 e3
  apply spec_bind (vpush _ _ (by omega)); rintro v4 ⟨e4, -⟩
  apply spec_bind (vto _ _ (ea ▸ hl)); rintro t ⟨t1, -⟩
  apply spec_bind (copy32 t); intro v6 e6
  apply spec_bind (vpush _ _ (by omega)); rintro v7 ⟨e7, -⟩
  apply spec_bind (wipe_words v); intro _ _
  rw [ea] at s1 t1
  refine (spec_ok _).2 ⟨?_, ?_, ?_⟩
  · simp only [dealingOf, Dealing.addStream, e4, e7, rowsOf_snoc, e3, e6, s1, t1, fq_take, fq_drop]
  · exact e7 ▸ allRed_snoc hd.1 (by rw [e6, t1]; exact hv.take _)
  · exact e4 ▸ allRed_snoc hd.2 (by rw [e3, s1]; exact hv.drop _)

/-- The values at party l of the polynomials through the rows at the base, on their first n places. -/
theorem blend_at (rows : Slice (alloc.vec.Vec U32)) (base : Slice U32) (l n : Usize) {m : ℕ} (hr : AllRed rows.val) (hb : Red base.val)
    (hl : l.val < 256) (h64 : base.val.length ≤ 64) (hs : Sized (rowsOf rows.val) base.val.length m) (hn : n.val = m)
    {β : Type} {k : alloc.vec.Vec U32 → Result β} {P : β → Prop}
    (hk : ∀ r : alloc.vec.Vec U32, Red r.val → r.val.length = m →
      fq r.val = blend (rowsOf rows.val) (lagrange (fq base.val) l.val) 0 m → k r ⦃ P ⦄) :
    (do let w ← range_keys.share.lagrange base (UScalar.cast .U32 l)
        let r ← range_keys.share.blend rows w.deref 0#usize n
        k r) ⦃ P ⦄ := by
  have e := small_cast32 l hl
  apply spec_bind (lagrange_spec base _ hb (by rw [e, q_val]; omega)); rintro w ⟨w1, w2⟩
  have lw : w.val.length = base.val.length := by simpa using congrArg List.length w2
  have lr : rows.val.length = base.val.length := (rowsOf_length _).symm.trans hs.1
  apply spec_bind (blend_spec rows w.deref 0#usize n hr (by rwa [deref_val]) (by rw [deref_val]; omega)
    (by rw [deref_val]; omega) fun j hj => ?_)
  · rintro r ⟨r1, r2⟩
    rw [deref_val, w2, e, hn] at r2
    exact hk r r1 (by simpa using congrArg List.length r2) r2
  · rw [deref_val, lw] at hj
    rw [(sized_row hs hj).2, hn]; simp

@[step] theorem _root_.Refine.Freshet.Prepare.points_spec
    (h : GroupIs grp g) (d : deal.Dealing) (i l : Usize) (hd : (dealingOf d).Ok g sh) (hr : DealingRed d)
    (hi : i.val ∈ g.s.parties) (hl : l.val ∈ g.s.parties) : d.points grp i l ⦃ p => Red p.low.val ∧ Red p.high.val ∧
      p.low.val.length = sh.low g ∧ p.high.val.length = sh.high g ∧
      fq p.low.val = (dealingOf d).lowAt g i.val l.val ∧ fq p.high.val = (dealingOf d).highAt g i.val l.val ⦄ := by
  have hs := h.setting.ok.sizes
  have h128 := h.setting.ok.2
  have l1 := mem_parties.1 hl
  obtain ⟨d1, d2, -, -⟩ := hd
  dsimp only [dealingOf] at d1 d2
  obtain ⟨a1, a2⟩ := sized_row d1 (j := 0) (by omega)
  obtain ⟨b1, b2⟩ := sized_row d2 (j := 0) (by omega)
  unfold deal.Dealing.points
  simp only [zref, lift, bind_tc_ok, Refine.RangeKeys.vget d.low.val (i := 0#usize) (k := 0) rfl (by omega),
    Refine.RangeKeys.vget d.high.val (i := 0#usize) (k := 0) rfl (by omega)]
  apply spec_bind (low_base_spec h i hi); rintro v ⟨v1, -, v2, v3⟩
  refine blend_at _ _ l _ (m := sh.low g) (by rw [deref_val]; exact hr.1) (by rwa [deref_val]) (by omega) (by rw [deref_val]; omega)
    (by rw [deref_val, deref_val, v3]; exact d1) (by rw [vec_len_val, a2]) fun low p1 p2 p3 => ?_
  apply spec_bind (high_base_spec h i hi); rintro u ⟨u1, u2, u3⟩
  refine blend_at _ _ l _ (m := sh.high g) (by rw [deref_val]; exact hr.2) (by rwa [deref_val]) (by omega) (by rw [deref_val]; omega)
    (by rw [deref_val, deref_val, u3]; exact d2) (by rw [vec_len_val, b2]) fun high q1 q2 q3 => ?_
  rw [deref_val, deref_val] at p3 q3
  refine (spec_ok _).2 ⟨p1, q1, p2, q2, ?_, ?_⟩
  · rw [p3, v2, Dealing.lowAt, dealingOf, rowsOf_row, fq_length, a2]
  · rw [q3, u2, Dealing.highAt, dealingOf, rowsOf_row, fq_length, b2]

@[step] theorem _root_.Refine.Freshet.Prepare.parcel_spec
    (hw : Wide) (ct : Slice U8) (p : deal.Points) (y : alloc.vec.Vec U32) (streams : Bool) (hl : Red p.low.val)
    (hh : Red p.high.val) (hy : Red y.val) (hc : ct.val.length = 1568) (h : p.low.val.length + p.high.val.length < 2 ^ 40)
    (hn : streams = false → y.val.length = p.low.val.length + p.high.val.length) : deal.parcel ct p y streams ⦃ r =>
      bytes r.val = (if streams then bytes ct.val else bytes ct.val ++ pack (subVals (fq p.low.val ++ fq p.high.val) (fq y.val))) ∧
      r.val.length < 2 ^ 44 ⦄ := by
  unfold Wide at hw
  unfold deal.parcel
  apply spec_bind (to_vec_spec ct); intro out ho
  cases streams with
  | true =>
    simp only [if_true, bind_tc_ok]
    apply spec_bind (wipe_words y); intro _ _
    exact (spec_ok _).2 ⟨by rw [ho], by rw [ho]; omega⟩
  | false =>
    have hn := hn rfl
    simp only [Bool.false_eq_true, if_false, bind_assoc_eq, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    apply spec_bind (uadd _ _ (by rw [vec_len_val, vec_len_val]; omega)); intro i2 _
    apply spec_bind (extend32 _ _ (by rw [with_capacity_val, deref_val, List.length_nil]; omega)); intro v1 e1
    rw [with_capacity_val, deref_val, List.nil_append] at e1
    apply spec_bind (extend32 _ _ (by rw [e1, deref_val]; omega)); intro v2 e2
    rw [e1, deref_val] at e2
    have r2 : Red v2.val := e2 ▸ hl.append hh
    have l2 : v2.slice.val.length = y.val.length := by rw [hn, ← List.length_append, ← e2]; rfl
    simp only [uncurry_apply_pair, bind_assoc_eq]
    apply spec_bind (Refine.RangeKeys.sub_values_spec v2.slice y.deref r2 (by rwa [deref_val]) (by rw [deref_val, l2]))
    rintro s ⟨s1, s2, s3⟩
    apply spec_bind (_root_.ct.open_slice_spec _ _); intro _ _
    apply spec_bind (put_values_spec out _ (by rwa [deref_val]) (by rw [deref_val, vec_mk_val s, ho, s2, l2, packedLen]; omega))
    intro r hr
    rw [deref_val, vec_mk_val s, ho] at hr
    apply spec_bind (wipe_words y); intro _ _
    refine (spec_ok _).2 ⟨by rw [hr, s3, deref_val, ← fq_append, ← e2]; rfl, ?_⟩
    have := congrArg List.length hr
    simp only [bytes_length, List.length_append, pack_length, fq_length, s2, l2, packedLen] at this
    omega

variable [X : Ext]
theorem test_weights_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (sid : A64) (i : U8) (front : Slice U8)
    (h : Short front.val) : deal.test_weights grp x sid i front ⦃ a b =>
      let w := testWeights O g (shapeOf x) (bytes sid.val) i.val (bytes front.val)
      Red a.val ∧ Red b.val ∧ fq a.val = w.1 ∧ fq b.val = w.2 ∧ a.val.length = weightCount ((shapeOf x).low g - 16) 128 * 16 ∧
        b.val.length = weightCount ((shapeOf x).high g - 10) g.s.width * 10 ⦄ := by
  obtain ⟨hw, hX, hG⟩ := U
  obtain ⟨-, c1, c2, c3, -⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s1, s2, -⟩ := hx.sizes hG.setting.ok
  obtain ⟨-, -, -, s3, s4⟩ := g.sizes hG.setting.ok
  have hW : 2 ^ 62 ≤ Usize.max := hw
  have l1 : 16 ≤ (shapeOf x).low g := Nat.le_add_left _ _
  have l2 : 10 ≤ (shapeOf x).high g := Nat.le_add_left _ _
  have b1 : weightCount ((shapeOf x).low g - 16) 128 < 2 ^ 22 := by unfold weightCount; omega
  have b2 : weightCount ((shapeOf x).high g - 10) g.s.width < 2 ^ 27 := by
    have := Nat.div_le_self ((shapeOf x).high g - 10 + g.s.width - 1) g.s.width
    unfold weightCount; omega
  unfold deal.test_weights
  apply spec_bind (low_spec hw hG hx); intro n0 e0
  step as ⟨n1, e1, _⟩
  apply spec_bind (weight_count_spec hw _ _ (by omega) (by omega) (by omega)); intro n2 e2
  rw [e1, e0, c1, c2] at e2
  apply spec_bind (umul _ _ (by rw [c2]; omega)); intro low e
  apply spec_bind (high_spec hw hG hx); intro n3 e3
  step as ⟨n4, e4, _⟩
  apply spec_bind (width_spec hG); intro n5 e5
  apply spec_bind (weight_count_spec hw _ _ (by omega) (by omega) (by omega)); intro n6 e6
  rw [e4, e3, c3, e5] at e6
  apply spec_bind (umul _ _ (by rw [c3]; omega)); intro high e'
  rw [c2, e2] at e
  rw [c3, e6] at e'
  apply spec_bind (uadd _ _ (by omega)); intro n7 e7
  apply spec_bind (label_weights_spec hX hw sid i front n7 h); rintro all ⟨a1, a2, a3⟩
  apply spec_bind (vto _ _ (by omega)); rintro s ⟨t1, t2⟩
  apply spec_bind (copy32 s); intro v ev
  apply spec_bind (vfrom _ _ (by omega)); rintro s' ⟨u1, u2⟩
  apply spec_bind (copy32 s'); intro v' ev'
  refine (spec_ok _).2 ⟨by rw [ev, t1]; exact a1.take _, by rw [ev', u1]; exact a1.drop _, ?_, ?_, by rw [ev]; omega, by rw [ev']; omega⟩
  · rw [ev, t1, fq_take, a3, e7, e, e']; rfl
  · rw [ev', u1, fq_drop, a3, e7, e, e']; rfl

omit X in
/-- A loop that appends the scores of each row. -/
theorem scores_loop (hw : Wide) (rows : alloc.vec.Vec (alloc.vec.Vec U32)) (w out : alloc.vec.Vec U32) {n len width : ℕ} (reps : Usize)
    (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (hr : AllRed rows.val) (hs : Sized (rowsOf rows.val) n len) (hn : n ≤ 64) (rw' : Red w.val) (ho : Red out.val)
    (h1 : 1 ≤ width) (h2 : width < 2 ^ 15) (h3 : reps.val ≤ len) (h4 : len < 2 ^ 40) (h5 : out.val.length < 2 ^ 30) (h6 : reps.val ≤ 16)
    (h7 : weightCount (len - reps.val) width * reps.val ≤ w.val.length)
    (hb : ∀ (j : Usize) it it' a (P : _ → Prop), j.val < n → nextOf it = ok (some j, it') → (∀ c : Usize, c.val = width →
      (do let a' ← values.masked_scores (rows.val[j.val]!).deref c reps w.deref a; ok (cont (it', a'))) ⦃ P ⦄) → body (it, a) ⦃ P ⦄)
    (hd : ∀ it it' a, nextOf it = ok (none, it') → body (it, a) = ok (done a)) :
    loop body (⟨0#usize, rows.len⟩, out) ⦃ r => Red r.val ∧ r.val.length = out.val.length + reps.val * n ∧
      fq r.val = fq out.val ++ (rowsOf rows.val).flatMap (maskedScores · width reps.val (fq w.val)) ⦄ := by
  have ln : rows.val.length = n := (rowsOf_length _).symm.trans hs.1
  refine index_loop _ (fun k (a : alloc.vec.Vec U32) => Red a.val ∧ a.val.length = out.val.length + reps.val * k ∧
    fq a.val = fq out.val ++ ((rowsOf rows.val).take k).flatMap (maskedScores · width reps.val (fq w.val))) _ 0#usize rows.len out
    (by simp) ⟨ho, by simp, by simp⟩ ?_ ?_
  · rintro j it it' a hj e ⟨a1, a2, a3⟩
    rw [vec_len_val, ln] at hj
    have hl := (sized_row hs hj).2
    have : reps.val * j.val ≤ 16 * 64 := Nat.mul_le_mul h6 (by omega)
    refine hb j it it' a _ hj e fun c hc => ?_
    apply spec_bind (masked_scores_spec hw _ c reps w.deref a (by rw [deref_val]; exact hr.row _) (by rwa [deref_val]) a1 (by omega)
      (by omega) (by rw [deref_val]; omega) (by rw [deref_val]; omega) (by omega) (by rw [deref_val, deref_val, hl, hc]; exact h7))
    rintro a' ⟨b1, b2, b3⟩
    refine (spec_ok _).2 ⟨_, rfl, b1, by rw [b2, a2, Nat.mul_succ, Nat.add_assoc], ?_⟩
    rw [b3, a3, deref_val, deref_val, hc, ← rowsOf_row, List.take_add_one, List.getElem?_eq_getElem (hs.1 ▸ hj),
      getElem!_pos _ j.val (hs.1 ▸ hj), List.flatMap_append, List.append_assoc]
    simp
  · rintro it it' a e ⟨a1, a2, a3⟩
    rw [vec_len_val, ln] at a2 a3
    rw [hd it it' a e]
    exact (spec_ok _).2 ⟨a, rfl, a1, a2, by rw [a3, List.take_of_length_le hs.1.le]⟩

@[step] theorem _root_.Refine.Freshet.Prepare.close_spec
    (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (d : deal.Dealing) (sid : A64) (i : U8)
    (front : alloc.vec.Vec U8) (hd : (dealingOf d).Ok g (shapeOf x)) (hr : DealingRed d) (h : Short front.val) :
    d.close grp x sid i front ⦃ r => bytes r.val = (dealingOf d).close O g (shapeOf x) (bytes sid.val) i.val (bytes front.val) ∧
      r.val.length = front.val.length + packedLen g.scores ⦄ := by
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  have hs := hG.setting.ok.sizes
  obtain ⟨-, c1, c2, c3, -⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s1, s2, -⟩ := hx.sizes hG.setting.ok
  obtain ⟨s0, -, -, s3, s4⟩ := g.sizes hG.setting.ok
  have l1 : 16 ≤ (shapeOf x).low g := Nat.le_add_left _ _
  have l2 : 10 ≤ (shapeOf x).high g := Nat.le_add_left _ _
  obtain ⟨d1, d2, -, -⟩ := hd
  unfold deal.Dealing.close deal.Dealing.close_loop0 deal.Dealing.close_loop1
  apply spec_bind (test_weights_spec U hx sid i front.deref (by rwa [deref_val]))
  rintro ⟨low, high⟩ ⟨w1, w2, w3, w4, w5, w6⟩
  simp only [zref, bind_tc_ok]
  rw [deref_val] at w3 w4
  apply spec_bind (scores_loop U.wide d.low.val low (alloc.vec.Vec.new U32) (width := 128) shape.LOW_TESTS _ hr.1 d1 (by omega) w1
    Refine.RangeKeys.Red.nil (by omega) (by omega) (by omega) (by omega) (by simp) (by omega) (by rw [c2]; omega) ?_ ?_)
  · rintro a ⟨a1, a2, a3⟩
    rw [c2] at a2 a3
    simp only [Refine.RangeKeys.new_val, List.length_nil, Refine.RangeKeys.fq_nil, List.nil_append] at a2 a3
    apply spec_bind (scores_loop U.wide d.high.val high a (width := g.s.width) shape.HIGH_TESTS _ hr.2 d2 (by omega) w2
      a1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [c3]; omega) ?_ ?_)
    · rintro b ⟨b1, b2, b3⟩
      rw [c3] at b2 b3
      have lb : b.val.length = g.scores := by rw [b2, a2, Group.scores]; omega
      unfold Short at h
      apply spec_bind (ct.open_slice_spec _ _); intro _ _
      refine spec_mono (put_values_spec front _ (by rwa [deref_val]) (by rw [deref_val, lb, packedLen]; omega)) fun r e => ?_
      rw [deref_val] at e
      refine ⟨by rw [e, b3, a3, w3, w4]; rfl, ?_⟩
      simpa only [bytes_length, List.length_append, pack_length, fq_length, lb] using congrArg List.length e
    · intro j it it' a P hj e hk
      unfold deal.Dealing.close_loop1.body
      simp only [e, zref, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.vget d.high.val rfl ((sized_row d2 hj).1 ▸ hj)]
      apply spec_bind (width_spec hG); intro c hc
      exact hk c hc
    · intro it it' a e
      unfold deal.Dealing.close_loop1.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
  · intro j it it' a P hj e hk
    unfold deal.Dealing.close_loop0.body
    simp only [e, zref, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.vget d.low.val rfl ((sized_row d1 hj).1 ▸ hj)]
    exact hk _ c1
  · intro it it' a e
    unfold deal.Dealing.close_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]

@[step] theorem _root_.Refine.Freshet.Prepare.salted_spec
    (U : At X O grp g) (k : A98) (high : Slice U32) (a : Usize) (hr : Red high.val)
    (ha : g.s.width * (a.val + 1) ≤ high.val.length) : deal.salted grp k high a ⦃ r =>
      bytes r.val.val = salted O g (bytes k.val) (fq high.val) a.val ∧ r.val.val.length = 32 + g.s.shareLen ⦄ := by
  obtain ⟨hw, hX, hG⟩ := U
  have hW : 2 ^ 62 ≤ Usize.max := hw
  have hs := hG.setting.ok.sizes
  have hm := high.property
  have ew : g.s.width = 256 * g.s.groups := rfl
  have es : g.s.shareLen = 736 * g.s.groups := rfl
  have h1 : 1 * (a.val + 1) ≤ g.s.width * (a.val + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : g.s.width * (a.val + 1) = g.s.width * a.val + g.s.width := Nat.mul_succ _ _
  unfold deal.salted
  apply spec_bind (share_len_spec hG.setting); intro n en
  apply spec_bind (uadd _ _ (by scalar_tac)); intro n1 _
  simp only [znew, zmut, lift, bind_tc_ok, uncurry_apply_pair]
  apply spec_bind (label_grain_spec hX hw k a); intro y ey
  apply spec_bind (aext 32 _ y (by rw [with_capacity_val, List.length_nil]; omega)); rintro v ⟨v1, v2⟩
  rw [with_capacity_val] at v1 v2
  apply spec_bind (width_spec hG); intro w ew1
  apply spec_bind (umul _ _ (by rw [ew1]; omega)); intro p ep
  apply spec_bind (width_spec hG); intro w' ew2
  apply spec_bind (uadd _ _ (by scalar_tac)); intro b eb
  apply spec_bind (umul _ _ (by rw [ew2, eb]; exact ha.trans hm)); intro p' ep'
  rw [ew1] at ep
  rw [ew2, eb] at ep'
  replace ep' : p'.val = g.s.width * (a.val + 1) := ep'
  apply spec_bind (srange high p p' g.s.width (by omega) (by omega)); rintro s ⟨s1, s2⟩
  have e : s.val.length / 256 = g.s.groups := by omega
  apply spec_bind (put_share_spec v s (s1 ▸ hr.cut _ _) ⟨_, s2.trans ew⟩ (by rw [e, v2, List.length_nil]; omega)); rintro r ⟨r1, r2⟩
  refine (spec_ok _).2 ⟨?_, by rw [List.length_nil] at v2; dsimp only; omega⟩
  dsimp only
  rw [r1, v1, ey, s1, fq_cut, ep]; rfl

@[step] theorem _root_.Refine.Freshet.Prepare.leaves_spec
    (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (k : A98) (high : Slice U32) (hr : Red high.val)
    (hl : high.val.length = (shapeOf x).high g) : deal.leaves grp x k high ⦃ r =>
      bytes r.val = leaves O g (shapeOf x) (bytes k.val) (fq high.val) ∧ r.val.length = 48 * (shapeOf x).lots g ⦄ := by
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  have hs := hG.setting.ok.sizes
  have es : g.s.shareLen = 736 * g.s.groups := rfl
  have lk : k.val.length = 98 := k.property
  obtain ⟨-, -, -, -, -, c, -⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, s1, -⟩ := hx.sizes hG.setting.ok
  unfold deal.leaves deal.leaves_loop
  apply spec_bind (lots_spec U.wide hG hx); intro n en
  apply spec_bind (umul _ _ (by rw [c]; omega)); intro _ _
  apply spec_bind (lots_spec U.wide hG hx); intro m em
  apply spec_bind (index_loop _ (fun j (v : alloc.vec.Vec U8) => v.val.length = 48 * j ∧ bytes v.val = (List.range j).flatMap fun a =>
      leaf O ((bytes k.val).take 66) (salted O g (bytes k.val) (fq high.val) a))
    (fun v => bytes v.val = leaves O g (shapeOf x) (bytes k.val) (fq high.val) ∧ v.val.length = 48 * (shapeOf x).lots g)
    0#usize m _ (by simp) ⟨rfl, rfl⟩ ?_ ?_)
  · intro v hv
    apply spec_bind (ct.open_slice_spec _ _); intro _ _
    exact (spec_ok _).2 hv
  · rintro a it it' v ha e ⟨v1, v2⟩
    unfold deal.leaves_loop.body
    simp only [e, zref, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨s, t1, t2⟩
    have t3 : s.val = k.val.take 66 := by rw [t1, to_slice_val]; rfl
    apply spec_bind (salted_spec U k high a hr (by
      rw [hl, Shape.high]; exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _)))
    rintro z ⟨z1, z2⟩
    apply spec_bind (label_leaf_spec U.runs U.wide s z.val.deref (by rw [Short, t3, List.length_take]; omega)
      (by rw [Short, deref_val]; omega))
    intro y ey
    apply spec_bind (aext 48 v y (by omega)); rintro v' ⟨u1, u2⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [u1, v2, ey, t3, deref_val, z1, bytes_take, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  · rintro it it' v e ⟨v1, v2⟩
    unfold deal.leaves_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨v, rfl, by rw [v2, em]; rfl, by rw [v1, em]⟩

@[step] theorem _root_.Refine.Freshet.Prepare.sealed_spec
    (U : At X O grp g) (sid : A64) (i : Usize) (once front : Slice U8)
    (h : g.headerLen + 7219 ≤ front.val.length) : deal.sealed grp sid i once front ⦃ b =>
      b = true ↔ Sealed O g (bytes sid.val) i.val (bytes once.val) (bytes front.val) ⦄ := by
  obtain ⟨hw, hX, hG⟩ := U
  have hW : 2 ^ 62 ≤ Usize.max := hw
  obtain ⟨-, -, -, -, -, -, c, -⟩ := deal_sizes
  obtain ⟨-, -, s1, -⟩ := g.sizes hG.setting.ok
  unfold deal.sealed Sealed shape.SEAL_LEN
  simp only [lift, bind_tc_ok]
  apply spec_bind (header_len_spec hG); intro a ea
  apply spec_bind (uadd _ _ (by omega)); intro b eb
  apply spec_bind (uadd _ _ (by scalar_tac)); intro n en
  replace en : n.val = 7219 := by rw [en, c]; rfl
  apply spec_bind (uadd _ _ (by omega)); intro d ed
  apply spec_bind (sfrom _ _ (by omega)); rintro s ⟨t1, -⟩
  apply spec_bind (label_digests_spec hX hw s); intro y ey
  apply spec_bind (Refine.RangeKeys.digest_at_spec front 0#usize y (by simp; omega)); intro b1 h1
  rw [ey, t1, bytes_drop, ed, ea, en] at h1
  replace h1 : b1 = true ↔ (bytes front.val).take 64 = _ := h1
  split
  · apply spec_bind (srange front a b 2592 (by omega) (by omega)); rintro s1 ⟨u1, -⟩
    apply spec_bind (label_key_spec hX hw s1); intro z ez
    apply spec_bind (Refine.RangeKeys.equal_spec hX.range once _); intro b2 h2
    rw [to_slice_val, ez, u1, bytes_cut, ea] at h2
    split
    · apply spec_bind (srange front a b 2592 (by omega) (by omega)); rintro s3 ⟨u3, -⟩
      apply spec_bind (sto _ _ (by omega)); rintro s5 ⟨u5, l5⟩
      apply spec_bind (label_header_spec hX hw sid _ s5 (by rw [Short]; omega)); intro a3 e3
      apply spec_bind (srange front b d 4627 (by omega) (by omega)); rintro s7 ⟨u7, -⟩
      refine spec_mono (Refine.RangeKeys.verify_spec hX.range _ s3 _ _ s7 (by simp)) fun r hr => ?_
      have e : bytes deal.DEAL.to_slice.val = label "freshet/deal" := by rw [to_slice_val]; unfold deal.DEAL; decide
      rw [hr, e, to_slice_val, e3, u3, u5, u7, bytes_cut, bytes_cut, bytes_take, eb, ea, c, headerDig, le_cast8, ← headerDig]
      exact ⟨fun k => ⟨h1.1 ‹_›, h2.1 ‹_›, k⟩, fun k => k.2.2⟩
    · exact (spec_ok _).2 ⟨fun k => by simp at k, fun k => absurd (h2.2 k.2.1) ‹_›⟩
  · exact (spec_ok _).2 ⟨fun k => by simp at k, fun k => absurd (h1.2 k.1) ‹_›⟩

@[step] theorem _root_.Refine.Freshet.Prepare.named_spec
    (hX : Runs X O) (hw : Wide) (header : Slice U8) (l : Usize) (key pc : Slice U8) (h1 : 1 ≤ l.val)
    (h : 128 + 64 * l.val ≤ header.val.length) (hk : Short key.val) (hp : Short pc.val) :
    deal.named header l key pc ⦃ b => b = true ↔ Named O (bytes header.val) l.val (bytes key.val) (bytes pc.val) ⦄ := by
  have hm := header.property
  unfold deal.named Named
  step as ⟨i, e, _⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  apply spec_bind (label_parcel_spec hX hw key pc hk hp); intro a ea
  refine spec_mono (Refine.RangeKeys.digest_at_spec header i2 a (by omega)) fun b hb => ?_
  rw [hb, ea, e2, e1, e]

end Refine.Freshet.Prepare.Deals
