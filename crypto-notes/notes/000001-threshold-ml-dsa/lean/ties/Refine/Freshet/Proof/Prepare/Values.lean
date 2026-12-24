import Refine.Freshet.Proof.Prepare.Basis
/-! # values.rs -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (sidx vidx sget vget srange vrange sto sfrom vpush vfill znew zmut add_q mul_q fq_get fq_length fq_append fq_take
  fq_drop fq_cut fq_eq_map red_of_get rowsOf_row list_ext! cut_get push_loop or_zero xor_zero)

@[step] theorem same_spec (a b : Slice U32) (ha : Red a.val) (hb : Red b.val) (h : a.val.length ≤ b.val.length) :
    values.same a b ⦃ r => r = true ↔ fq a.val = (fq b.val).take a.val.length ⦄ := by
  unfold values.same values.same_loop
  let I (k : ℕ) (d : U32) : Prop := d.val = 0 ↔ ∀ j < k, a.val[j]! = b.val[j]!
  apply spec_bind (index_loop _ I (I a.val.length) 0#usize a.len 0#u32 (by simp) (by simp [I]) ?_ ?_)
  · intro d hd
    refine (spec_ok _).2 ?_
    have t : ∀ j < a.val.length, (b.val.take a.val.length)[j]! = b.val[j]! := fun j hj => by
      simp [List.getElem!_eq_getElem?_getD, hj]
    rw [decide_eq_true_iff, ← fq_take, Refine.RangeKeys.fq_inj ha (hb.take _)]
    exact ⟨fun e => list_ext! (by simp [h]) fun j hj => (hd.1 (e ▸ rfl) j hj).trans (t j hj).symm,
      fun e => UScalar.eq_of_val_eq (hd.2 fun j hj => by rw [← t j hj, ← e])⟩
  · intro k it it' d h1 hn hs
    have hk : k.val < a.val.length := by simpa using h1
    simp only [values.same_loop.body, hn, bind_tc_ok, uncurry_apply_pair, lift, sget a rfl hk, sget b rfl (hk.trans_le h)]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [I] at hs ⊢
    rw [or_zero, xor_zero, hs, Nat.forall_lt_succ_right]
  · intro it it' s hn hs
    simp only [values.same_loop.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
@[step] theorem weight_count_spec (hw : Wide) (len width : Usize) (h1 : 1 ≤ width.val) (h : len.val < 2 ^ 60) (h' : width.val < 2 ^ 15) :
    values.weight_count len width ⦃ r => r.val = weightCount len.val width.val ⦄ := by
  have w := max_eq hw
  unfold values.weight_count weightCount
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  have := Nat.div_le_self b.val width.val
  step as ⟨d, hd⟩
  rw [hd, hc, hb, ha]
@[step] theorem score_spec (hw : Wide) (v : Slice U32) (width : Usize) (w : Slice U32) (hv : Red v.val) (hr : Red w.val) (h1 : 1 ≤ width.val)
    (h' : width.val < 2 ^ 15) (hl : weightCount v.val.length width.val ≤ w.val.length) (h : v.val.length < 2 ^ 60) :
    values.score v width w ⦃ r => r.val < q ∧ (r.val : Fq) = score (fq v.val) width.val (fq w.val) ⦄ := by
  have m := max_eq hw
  unfold weightCount at hl
  unfold values.score values.score_loop
  refine loop.spec_decr_nat (fun s : U32 × Usize => v.val.length - s.2.val) (fun s => s.1.val < q ∧ ∃ a,
    s.2.val = min (width.val * a) v.val.length ∧ width.val * a < v.val.length + width.val ∧ (s.1.val : Fq) =
      ∑ c ∈ Finset.range a, (fq w.val)[width.val + c]! * inner (cut (fq v.val) (width.val * c) width.val) (fq w.val)) _ _ _ ?_
    ⟨show 0 < q by decide, 0, by simp, by omega, by simp⟩
  rintro ⟨t, p⟩ ⟨ht, a, hp, ha, et⟩
  dsimp only at ht hp ha et ⊢
  unfold values.score_loop.body
  dsimp only
  split
  · have lp : p.val < v.val.length := by scalar_tac
    have ep : p.val = width.val * a := by omega
    have la : a < (v.val.length + width.val - 1) / width.val := by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h1, Nat.add_mul, Nat.mul_comm a]; omega
    step as ⟨i2, hi2⟩
    apply spec_bind (Pₘ := fun n : Usize => n.val = min width.val (v.val.length - p.val))
    · have lv : v.len.val = v.val.length := by simp
      split
      · have c : i2.val < width.val := ‹i2 < width›
        step as ⟨n, hn⟩
        omega
      · have c : ¬ i2.val < width.val := ‹¬ i2 < width›
        exact (spec_ok _).2 (by omega)
    intro n hn
    step as ⟨i3, hi3⟩
    rw [ep, Nat.mul_div_cancel_left _ h1] at hi3
    step as ⟨i4, hi4⟩
    apply spec_bind (sidx w i4 (by omega)); rintro _ rfl
    step as ⟨i6, hi6⟩
    apply spec_bind (srange v p i6 n.val hi6 (by omega)); rintro s ⟨es, ls⟩
    apply spec_bind (Refine.RangeKeys.inner_spec s w (es ▸ hv.cut _ _) hr (by omega) (by omega)); rintro i7 ⟨a1, a2⟩
    apply spec_bind (mul_q _ _ (hr.get _) a1); rintro i8 ⟨b1, b2⟩
    apply spec_bind (add_q _ _ ht b1); rintro t1 ⟨c1, c2⟩
    step as ⟨p1, hp1⟩
    refine ⟨c1, ⟨a + 1, ?_, ?_, ?_⟩, by omega⟩
    · rw [Nat.mul_succ]; omega
    · rw [Nat.mul_succ]; omega
    · have e : cut v.val p.val n.val = cut v.val p.val width.val := by
        rw [cut, cut, hn, ← List.length_drop, ← List.take_eq_take_min]
      rw [Finset.sum_range_succ, ← et, c2, b2, a2, es, e, fq_cut, fq_get, hi4, hi3, ep]
  · have lp : v.val.length ≤ p.val := by scalar_tac
    refine (spec_ok _).2 ⟨ht, ?_⟩
    have e : (v.val.length + width.val - 1) / width.val = a := by
      rw [Nat.div_eq_iff h1, Nat.mul_comm a]; omega
    rw [et, score, fq_length, e]
@[step] theorem masked_scores_spec (hw : Wide) (row : Slice U32) (width repeats : Usize) (w : Slice U32) (out : alloc.vec.Vec U32)
    (hv : Red row.val) (hr : Red w.val) (ho : Red out.val) (h1 : 1 ≤ width.val) (h' : width.val < 2 ^ 15)
    (hn : repeats.val ≤ row.val.length) (h : row.val.length < 2 ^ 40) (hout : out.val.length < 2 ^ 40)
    (hl : weightCount (row.val.length - repeats.val) width.val * repeats.val ≤ w.val.length) :
    values.masked_scores row width repeats w out ⦃ r => Red r.val ∧ r.val.length = out.val.length + repeats.val ∧
      fq r.val = fq out.val ++ maskedScores (fq row.val) width.val repeats.val (fq w.val) ⦄ := by
  have m := max_eq hw
  have lw : w.val.length ≤ Usize.max := w.property
  unfold values.masked_scores values.masked_scores_loop maskedScores
  step as ⟨len, el⟩
  have el : row.val.length - repeats.val = len.val := by scalar_tac
  rw [fq_length, el]
  rw [el] at hl
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Red o.val ∧ o.val.length = out.val.length + k ∧ fq o.val = fq out.val ++
    (List.range k).map fun r => (fq row.val)[len.val + r]! + score ((fq row.val).take len.val) width.val
      ((fq w.val).drop (weightCount len.val width.val * r))) _ 0#usize repeats out (by simp) ⟨ho, by simp, by simp⟩ ?_ ?_
  · rintro r it it' o hr' e ⟨o1, o2, o3⟩
    have b := Nat.mul_le_mul_left (weightCount len.val width.val) (Nat.succ_le_of_lt hr')
    rw [Nat.mul_succ] at b
    simp only [values.masked_scores_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    apply spec_bind (sidx row i (by omega)); rintro _ rfl
    apply spec_bind (sto row len (by omega)); rintro s ⟨es, ls⟩
    apply spec_bind (weight_count_spec hw len width h1 (by omega) h'); intro i2 hi2
    rw [← hi2] at b hl
    step as ⟨i3, hi3⟩
    apply spec_bind (sfrom w i3 (by omega)); rintro s1 ⟨es1, ls1⟩
    apply spec_bind (score_spec hw s width s1 (es ▸ hv.take _) (es1 ▸ hr.drop _) h1 h' (by rw [ls, ← hi2]; omega) (by omega))
    rintro i4 ⟨a1, a2⟩
    apply spec_bind (add_q _ _ (hv.get _) a1); rintro i5 ⟨b1, b2⟩
    apply spec_bind (vpush _ _ (by omega)); rintro o' ⟨c1, c2⟩
    refine (spec_ok _).2 ⟨_, rfl, c1 ▸ o1.append (by simpa [Red] using b1), by omega, ?_⟩
    rw [c1, fq_append, o3, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, ← hi2, ← hi3, ← hi, fq_get,
      ← fq_take, ← fq_drop, ← es, ← es1, ← a2, ← b2]
    rfl
  · rintro it it' o e ho'
    simp only [values.masked_scores_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho'⟩
@[step] theorem to_coefficients_spec (P : Slice U32) (hP : Red P.val) (_h1 : 1 ≤ P.val.length) :
    values.to_coefficients P ⦃ r => AllRed r.val ∧ Sized (rowsOf r.val) P.val.length P.val.length ∧
      rowsOf r.val = toCoefficients (fq P.val) ⦄ := coefficient_rows P hP
theorem add_scaled_eq : values.add_scaled = range_keys.share.add_scaled := rfl
@[step] theorem blend_of_spec (rows : Slice (alloc.vec.Vec U32)) (S w : Slice U32) (a n : Usize) (hr : AllRed rows.val) (hw : Red w.val)
    (hl : w.val.length = S.val.length) (h128 : S.val.length ≤ 128)
    (hS : ∀ i ∈ nats S.val, 1 ≤ i ∧ i ≤ rows.val.length ∧ a.val + n.val ≤ (rowsOf rows.val)[i - 1]!.length) :
    values.blend_of rows S w a n ⦃ r => Red r.val ∧ r.val.length = n.val ∧
      fq r.val = blend (rowsAt (rowsOf rows.val) (nats S.val)) (fq w.val) a.val n.val ⦄ := by
  unfold values.blend_of values.blend_of_loop0 values.blend_of_loop1
  apply spec_bind (vfill _ _ _ rfl); intro s0 hs0
  let I (k : ℕ) (s : alloc.vec.Vec U64) : Prop := s.val.length = n.val ∧ ∀ i < n.val, (s.val[i]!).val ≤ k * (2 ^ 46 - 1) ∧
    ((s.val[i]!).val : Fq) = ∑ j ∈ Finset.range k, (fq w.val)[j]! * ((rowsAt (rowsOf rows.val) (nats S.val))[j]!)[a.val + i]!
  apply spec_bind (index_loop _ I (I S.val.length) 0#usize S.len s0 (by simp) ?_ ?_ ?_)
  · rintro s ⟨h1, h2⟩
    apply spec_bind (push_loop _ (fun i (y : U32) => y.val < q ∧ (y.val : Fq) = (s.val[i]!).val) n _ rfl ?_ ?_)
    · rintro r ⟨l1, l2⟩
      apply spec_bind (Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) s); intro _ _
      exact (spec_ok _).2 ⟨red_of_get fun i hi => (l2 i (l1 ▸ hi)).1, l1, fq_eq_map l1 fun i hi => by
        rw [(l2 i hi).2, (h2 i hi).2, fq_length, hl]⟩
    · intro i it it' v hi e hv
      have := (h2 i hi).1
      have ln : n.val ≤ Usize.max := by scalar_tac
      simp only [values.blend_of_loop1.body, e, bind_tc_ok]
      apply spec_bind (vidx s i (by omega)); rintro _ rfl
      apply spec_bind (Refine.RangeKeys.reduce_wide_spec _ (by omega)); intro y hy
      apply spec_bind (vpush _ _ (by omega)); intro v' hv'
      exact (spec_ok _).2 ⟨y, v', hy, hv'.1, rfl⟩
    · intro it it' v e
      simp only [values.blend_of_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  · exact ⟨by simp [hs0], fun i hi => by simp [hs0, hi]⟩
  · rintro j it it' s h1 e ⟨l1, l2⟩
    have hj : j.val < S.val.length := by simpa using h1
    obtain ⟨u1, u2, u3⟩ := hS S.val[j.val]!.val (List.mem_map_of_mem (Refine.QuorumLock.get_mem hj))
    have er : (rowsAt (rowsOf rows.val) (nats S.val))[j.val]! = fq (rows.val[S.val[j.val]!.val - 1]!).val := by
      rw [← rowsOf_row]; simp [rowsAt, nats, hj]
    rw [rowsOf_row, fq_length] at u3
    simp only [values.blend_of_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift, sget S rfl hj, sget w rfl (hl ▸ hj),
      add_scaled_eq]
    generalize S.val[j.val]! = c at u1 u2 u3 er
    have ec : (UScalar.cast .Usize c).val = c.val := by simp
    step as ⟨i2, hi2⟩
    rw [ec] at hi2
    apply spec_bind (sidx rows i2 (by omega)); rintro _ rfl
    rw [← hi2] at u3 er
    generalize hv : rows.val[i2.val]! = v at u3 er
    have rv : Red v.val := hv ▸ hr.row _
    have lv : v.val.length ≤ Usize.max := v.property
    step as ⟨i3, hi3⟩
    apply spec_bind (vrange v a i3 n.val hi3 (by omega)); rintro s1 ⟨es, ls⟩
    have sv : s.slice.val = s.val := rfl
    apply spec_bind (Refine.RangeKeys.add_scaled_spec _ s1 _ (es ▸ rv.cut _ _) (hw.get _) (by rw [sv, l1, ls])
      (fun i hi => by have := (l2 i (l1 ▸ hi)).1; rw [sv]; omega))
    rintro s2 ⟨m1, m2⟩
    rw [sv, l1] at m1 m2
    refine (spec_ok _).2 ⟨_, rfl, m1, fun i hi => ?_⟩
    obtain ⟨n1, n2⟩ := m2 i hi
    obtain ⟨k1, k2⟩ := l2 i hi
    refine ⟨by rw [vec_mk_val, Nat.add_mul]; omega, ?_⟩
    rw [vec_mk_val, n1, Finset.sum_range_succ, ← k2, er, fq_get, fq_get, es, cut_get _ _ _ _ hi]
    push_cast; ring
  · intro it it' s e hs
    simp only [values.blend_of_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
@[step] theorem coefficients_spec (rows : Slice (alloc.vec.Vec U32)) (S P : Slice U32) (a n : Usize) (hr : AllRed rows.val) (hP : Red P.val)
    (hl : P.val.length = S.val.length) (h1 : 1 ≤ S.val.length) (h128 : S.val.length ≤ 128)
    (hS : ∀ i ∈ nats S.val, 1 ≤ i ∧ i ≤ rows.val.length ∧ a.val + n.val ≤ (rowsOf rows.val)[i - 1]!.length) :
    party.coefficients rows S P a n ⦃ r => AllRed r.val.val ∧ Sized (rowsOf r.val.val) S.val.length n.val ∧
      rowsOf r.val.val = coefficients (rowsAt (rowsOf rows.val) (nats S.val)) (fq P.val) a.val n.val ⦄ := by
  have big := usize_big
  unfold party.coefficients party.coefficients_loop
  apply spec_bind (coefficient_rows P hP); rintro W ⟨w1, ⟨w2, w3⟩, w4⟩
  have lw : W.val.length = P.val.length := by simpa [rowsOf] using w2
  simp only [znew, bind_tc_ok]
  refine index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) => AllRed o.val.val ∧
    rowsOf o.val.val = ((rowsOf W.val).take k).map fun w => blend (rowsAt (rowsOf rows.val) (nats S.val)) w a.val n.val) _
    0#usize P.len _ (by simp) ⟨by simp [AllRed], by simp [rowsOf]⟩ ?_ ?_
  · rintro e it it' o he hn ⟨o1, o2⟩
    have he : e.val < W.val.length := by simpa [lw] using he
    have lo : o.val.val.length ≤ e.val := by have := congrArg List.length o2; simp [rowsOf] at this; omega
    have le : (W.val[e.val]!).val.length = P.val.length := by
      rw [← fq_length]; exact w3 _ (List.mem_map_of_mem (Refine.QuorumLock.get_mem he))
    simp only [party.coefficients_loop.body, hn, bind_tc_ok, zmut, uncurry_apply_pair, vget W rfl he]
    apply spec_bind (blend_of_spec rows S _ a n hr (by rw [deref_val]; exact w1.row _) (by rw [deref_val, le, hl]) h128 hS)
    rintro v ⟨v1, v2, v3⟩
    apply spec_bind (vpush _ _ (by omega)); rintro o' ⟨c1, -⟩
    refine (spec_ok _).2 ⟨_, rfl, fun w hw => ?_, ?_⟩
    · rcases List.mem_append.1 (c1 ▸ hw) with c | c
      exacts [o1 w c, List.mem_singleton.1 c ▸ v1]
    · rw [List.take_add_one, List.map_append, ← o2, List.getElem?_eq_getElem (by simpa [rowsOf] using he)]
      simp [c1, rowsOf, v3, he]
  · rintro it it' o hn ⟨o1, o2⟩
    simp only [party.coefficients_loop.body, hn, bind_tc_ok]
    rw [List.take_of_length_le (by simp [w2]), w4] at o2
    refine (spec_ok _).2 ⟨_, rfl, o1, ?_, o2⟩
    rw [o2]
    refine ⟨by simp [toCoefficients, hl], fun w hw => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw
    simp
@[step] theorem read_vals_spec (x : Slice U8) (n : Usize) (h : 23 * n.val + 7 ≤ Usize.max) : deal.values x n ⦃ r =>
    Gives id (fq ·.val) (fun v => Red v.val ∧ v.val.length = n.val) r (readVals (bytes x.val) n.val) ⦄ := by
  unfold deal.values readVals
  apply spec_bind (Refine.RangeKeys.get_values_spec x n h)
  rintro (v | k) hv
  · exact (spec_ok _).2 ⟨by rw [hv.1]; rfl, hv.2⟩
  · exact (spec_ok _).2 (by rw [show unpack _ _ = _ from hv]; rfl)
@[step] theorem put_seeds_spec (out : alloc.vec.Vec U32) (low : Slice U32) (lots : Slice Usize) (ho : Red out.val) (hl : Red low.val)
    (ha : ∀ a ∈ nats lots.val, 17 * (a + 1) ≤ low.val.length) (h : out.val.length + 17 * lots.val.length ≤ Usize.max) :
    party.put_seeds out low lots ⦃ r => Red r.val ∧ r.val.length = out.val.length + 17 * lots.val.length ∧
      fq r.val = fq out.val ++ seedsOf (fq low.val) (nats lots.val) ⦄ := by
  have ll : low.val.length ≤ Usize.max := low.property
  have := seed_val
  unfold party.put_seeds party.put_seeds_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Red o.val ∧ o.val.length = out.val.length + 17 * k ∧
    fq o.val = fq out.val ++ seedsOf (fq low.val) ((nats lots.val).take k)) _ 0#usize lots.len out (by simp)
    ⟨ho, by simp, by simp [seedsOf]⟩ ?_ ?_
  · rintro j it it' o hj e ⟨o1, o2, o3⟩
    have hj : j.val < lots.val.length := by simpa using hj
    have b := ha lots.val[j.val]!.val (List.mem_map_of_mem (Refine.QuorumLock.get_mem hj))
    simp only [party.put_seeds_loop.body, e, bind_tc_ok, uncurry_apply_pair, sget lots rfl hj]
    rw [Refine.Nilas.nats_take_succ _ _ hj, ← getElem!_pos lots.val j.val hj]
    generalize lots.val[j.val]! = c at b
    step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    rw [seed_val] at hi1 hi4
    apply spec_bind (srange low i1 i4 17 (by omega) (by omega)); rintro s ⟨es, ls⟩
    apply spec_bind (extend_spec' _ (fun _ => rfl) o s (by omega)); intro o' c1
    refine (spec_ok _).2 ⟨_, rfl, c1 ▸ o1.append (es ▸ hl.cut _ _), by rw [c1, List.length_append]; omega, ?_⟩
    rw [c1, fq_append, o3, es, fq_cut, hi1]
    simp [seedsOf]
  · rintro it it' o e ⟨o1, o2, o3⟩
    simp only [party.put_seeds_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at o3
    exact (spec_ok _).2 ⟨_, rfl, o1, o2, o3⟩
theorem last_place {l : List ℕ} {j p : ℕ} (hj : j < l.length) (e : l[j]! = p) (h : p ∉ l.drop (j + 1)) :
    j = l.length - 1 - l.reverse.idxOf p := by
  have s : l.reverse = (l.drop (j + 1)).reverse ++ p :: (l.take j).reverse := by
    rw [← e, getElem!_pos l j hj, ← List.reverse_concat, ← List.reverse_append, List.take_append_getElem hj, List.take_append_drop]
  rw [s, List.idxOf_append_of_notMem (by simpa using h)]
  simp; omega
/-- The place of a party, in the terms of this specification. -/
theorem place_some (S : Slice U8) (p : U8) : nilas.list.place_of S p ⦃ r => (r.isSome ↔ p.val ∈ nats S.val) ∧
    ∀ j ∈ r, j.val < S.val.length ∧ j.val = S.val.length - 1 - (nats S.val).reverse.idxOf p.val ⦄ := by
  refine spec_mono (Refine.Nilas.place_of_spec S p) fun r ⟨h1, h2⟩ => ⟨?_, fun j hj => ?_⟩
  · rw [← not_iff_not, ← h1]; simp
  · obtain ⟨a, b, c⟩ := h2 j hj
    exact ⟨a, by simpa using last_place (by simpa using a) b c⟩
@[step] theorem inside_spec (a b : Slice U8) : party.inside a b ⦃ r => r = true ↔ nats a.val ⊆ nats b.val ⦄ := by
  unfold party.inside party.inside_loop
  refine spec_mono (all_loop _ (fun j => a.val[j]!.val ∈ nats b.val) 0#usize a.len true (by simp) ?_ ?_) fun r hr => hr.trans ?_
  · intro j it it' x _ hj e
    have hj : j.val < a.val.length := by simpa using hj
    simp only [party.inside_loop.body, e, bind_tc_ok, uncurry_apply_pair, sget a rfl hj]
    split
    · apply spec_bind (place_some b _); rintro o ⟨h1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [← h1]; simp [‹x = true›]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [‹¬ x = true›]⟩
  · intro it it' x e
    simp only [party.inside_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · refine ⟨fun ⟨_, h⟩ x hx => ?_, fun h => ⟨rfl, fun j _ hj => h (List.mem_map_of_mem (Refine.QuorumLock.get_mem (by simpa using hj)))⟩⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    simpa [hj] using h j (by simp) (by simpa using hj)

end Refine.Freshet.Prepare
