import Refine.Freshet.Proof.Prepare.Decisions.Base
/-! # Round 6: columns and the shares that open the spares -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem deref_mut_spec {T : Type} (v : alloc.vec.Vec T) :
    lift v.deref_mut ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ := (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem wipe_words (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (freshet.zeroize.Zeroize.Blanket freshet.U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) v
theorem packed_spec (hw : Wide) (v : alloc.vec.Vec U32) (hv : Red v.val) (h : v.val.length < 2 ^ 40) :
    range_keys.wire.put_values (alloc.vec.Vec.new U8) v.deref ⦃ r => bytes r.val = pack (fq v.val) ∧ r.val.length < 2 ^ 42 ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := hw
  refine spec_mono (Refine.RangeKeys.put_values_spec _ _ (by rwa [deref_val]) (by simp [packedLen]; omega)) fun r hr => ?_
  have e : bytes r.val = pack (fq v.val) := by simpa using hr
  have := congrArg List.length e
  rw [bytes_length, Refine.RangeKeys.pack_length, fq_length, packedLen] at this
  exact ⟨e, by omega⟩

theorem column_spec (hw : Wide) (h : GroupIs grp g) (x : party.DealEchoed) (hx : EchoedGood g x) (base : Slice U32)
    (hb : nats base.val = (nats x.counted.val).take g.s.t) (j : Usize) (hj : j.val ∈ g.s.parties) : x.column grp base j ⦃ r =>
      Red r.val ∧ r.val.length = 36 * x.session.shape.views.val ∧ fq r.val = (echoedOf x).column g (nats base.val) j.val ⦄ := by
  have big := usize_big
  obtain ⟨⟨g1, g2, g3, -, g4⟩, r1, -⟩ := hx
  have hR : g.s.Rising (nats base.val) := hb ▸ rising_take g3 _
  have a2 := h.setting.ok.2
  obtain ⟨j1, j2⟩ := mem_parties.1 hj
  obtain ⟨-, z1, -⟩ := g1.2.sizes h.setting.ok
  have z2 : x.session.shape.views.val ≤ 16384 := z1
  have ej : (UScalar.cast .U32 j).val = j.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
  unfold party.DealEchoed.column
  simp only [lift, bind_tc_ok, view_eq, zref]
  step with weights_spec h.setting base _ (rising_nodup hR) (rising_sub hR) (by rw [ej, q_val]; omega) as ⟨w, w1, w2, w3⟩
  step with locks_at_spec hw h (x := x.session.shape) g1.2 as ⟨a, ha⟩
  step as ⟨n, hn⟩
  refine spec_mono (blend_of_spec _ base _ a n (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val])
    (by simpa using (rising_length hR).trans a2) fun i hi => ?_) fun r hr => ⟨hr.1, by rw [hr.2.1, hn], ?_⟩
  · obtain ⟨m1, m2⟩ := hR.2 i hi
    have := (held_at g2 (g4 i (List.mem_of_mem_take (hb ▸ hi)))).1
    rw [deref_val, rows_get, fq_length, this, (held_lengths g2).1, ha, hn]
    exact ⟨m1, m2, Nat.le_add_right _ _⟩
  · rw [hr.2.2, deref_val, deref_val, w3, ej, ha, hn]; rfl

variable [X : Ext]
theorem covered_spec (U : On X O grp g) (x : party.DealEchoed) (hx : EchoedGood g x) (base : Slice U32)
    (hb : nats base.val = (nats x.counted.val).take g.s.t) (j : Usize) (hj : j.val ∈ g.s.parties) : x.covered grp base j ⦃ r =>
      bytes r.val = (echoedOf x).covered O g (nats base.val) j.val ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨⟨g1, g2, g3, g5, g4⟩, -⟩ := id hx
  have a2 := U.group.setting.ok.2
  obtain ⟨j1, j2⟩ := mem_parties.1 hj
  obtain ⟨-, z1, -⟩ := g1.2.sizes U.group.setting.ok
  have z2 : x.session.shape.views.val ≤ 16384 := z1
  have g6 : g.s.t ≤ x.counted.val.length := by simpa [echoedOf] using g5
  have lb : base.val.length = g.s.t := by rw [← nats_length, hb, List.length_take, nats_length]; omega
  unfold party.DealEchoed.covered DealEchoed.covered
  dsimp only
  split
  swap
  · refine (spec_ok _).2 (if_pos (.inl ?_)).symm
    show j.val = x.session.me.val
    simp_all
  have hme : j.val ≠ (echoedOf x).session.me := by
    show j.val ≠ x.session.me.val
    simp_all
  step with vto as ⟨s, hs, _⟩
  simp only [lift, bind_tc_ok]
  step with place_some as ⟨o, ho, _⟩
  have es : nats s.val = nats base.val := by rw [hb, hs, ← lb]; simp [nats, List.map_take]
  rw [es, Refine.RangeKeys.u8_cast_val _ (by omega)] at ho
  split
  swap
  · refine (spec_ok _).2 (if_pos (.inr (ho.1 ?_))).symm
    cases o <;> simp_all [core.option.Option.is_none]
  have hin : j.val ∉ nats base.val := fun c => by
    have := ho.2 c
    cases o <;> simp_all [core.option.Option.is_none]
  rw [if_neg (by rintro (c | c); exacts [hme c, hin c])]
  obtain ⟨i, ei, hi⟩ := Refine.RangeKeys.less j (k := j.val - 1) (by omega)
  have lo := (held_lengths g2).2.2.2.2.2
  rw [show (echoedOf x).held.links.out = arrays x.held.links.out.val from rfl, Refine.RangeKeys.arrays_get _ _ (by omega)]
  simp only [ei, bind_tc_ok, vget' x.held.links.out hi (by omega), alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  generalize x.held.links.out.val[j.val - 1]! = k
  step with column_spec U.wide U.group x hx base hb j hj as ⟨v, v1, v2, v3⟩
  step with label_column_spec U.runs U.wide as ⟨p, p1, p2, p3⟩
  rw [vec_len_val] at p2 p3
  step with Refine.RangeKeys.add_values_spec v.slice p.deref v1 (by rwa [deref_val]) (by rw [deref_val, p2]; rfl) as ⟨t, t1, t2, t3⟩
  apply spec_bind (wipe_words p)
  intro _ _
  apply spec_bind (ct.open_slice_spec _ _)
  intro _ _
  have t4 : t.val.length = v.val.length := t2
  step with packed_spec U.wide ⟨t⟩ t1 (by rw [vec_mk_val]; omega) as ⟨y, y1, y2⟩
  step with label_stamp_spec U.runs U.wide k y.deref (by rw [Short, deref_val]; omega) as ⟨c, hc⟩
  simp only [ct.open, bind_tc_ok]
  refine spec_mono (aext (n := 32#usize) 32 y c (by omega)) fun r hr => ?_
  have e : bytes y.val = pack (addVals (fq v.val) (columnPad O (bytes k.val) (fq v.val).length)) := by
    rw [y1, vec_mk_val, t3, deref_val, p3, fq_length]; rfl
  rw [hr.1, hc, deref_val, e, v3]

/-- What a dealer adds to the reply: the shares that open its spares, and two sums. -/
def opens (g : Group) (x : DealEchoed) (sorted : List Sorted) (i : ℕ) : Vals :=
  let sh := x.session.shape; let low := x.held.low[i - 1]!; let spare := sorted[i - 1]!.spare
  seedsOf low spare ++ seedsOf (low.drop (sh.openingsAt g)) (spare.take (sh.keys * sh.spareKeys))
def sums (O : Oracles) (g : Group) (x : DealEchoed) (sorted : List Sorted) (i : ℕ) : Vals :=
  spotSums O g x.session.shape x.deal i (gather g x.held.high[i - 1]! sorted[i - 1]!.spare)

theorem shares_spec (U : On X O grp g) (x : party.DealEchoed) (hx : EchoedGood g x) (sorted : alloc.vec.Vec lot.Sorted)
    (hs : SortedFor g (sorted.val.map sortedOf) (shapeOf x.session.shape) (nats x.counted.val)) :
    party.DealEchoed.spares_loop0 ⟨0#usize, x.counted.len⟩ x.session.shape x.held.low x.held.high x.counted x.deal grp sorted
      (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) ⦃ s' g' v u b => s' = x.session.shape ∧ g' = grp ∧
        Red v.val ∧ Red u.val ∧ v.val.length ≤ 2 ^ 28 ∧ u.val.length ≤ 256 ∧
        fq v.val = (nats x.counted.val).flatMap (opens g (echoedOf x) (sorted.val.map sortedOf)) ∧
        fq u.val = (nats x.counted.val).flatMap (sums O g (echoedOf x) (sorted.val.map sortedOf)) ∧
        nats b.val = (nats x.counted.val).take g.s.t ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  obtain ⟨⟨g1, g2, g3, g5, g4⟩, r1, r2, -⟩ := hx
  have a2 := U.group.setting.ok.2
  have ht := U.group.setting.t
  obtain ⟨l1, l2, -⟩ := held_lengths g2
  have l4 : x.counted.val.length ≤ 128 := by simpa [echoedOf] using (rising_length g3).trans a2
  have l6 : sorted.val.length = g.s.n := by simpa using hs.1
  have hf : (shapeOf x.session.shape).Fits g := g1.2
  obtain ⟨-, -, -, -, -, z0, -, -, -, -, z1, z2, -⟩ := hf.sizes U.group.setting.ok
  have z3 : x.session.shape.spare_keys.val < 1024 := hf.2.2.2.2
  unfold party.DealEchoed.spares_loop0
  refine index_loop _ (fun j (y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32) => Red y.1.val ∧ Red y.2.1.val ∧
    y.1.val.length ≤ 2 ^ 21 * j ∧ y.2.1.val.length = 2 * j ∧
    fq y.1.val = ((List.range j).flatMap fun k => opens g (echoedOf x) (sorted.val.map sortedOf) (x.counted.val[k]!).val) ∧
    fq y.2.1.val = ((List.range j).flatMap fun k => sums O g (echoedOf x) (sorted.val.map sortedOf) (x.counted.val[k]!).val) ∧
    nats y.2.2.val = (nats x.counted.val).take (min j g.s.t)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro j it it' ⟨v, u, b⟩ hj e ⟨d1, d2, d3, d4, d5, d6, d7⟩
    dsimp only at d1 d2 d3 d4 d5 d6 d7
    have hj' : j.val < x.counted.val.length := by simpa using hj
    have hm := nats_mem _ hj'
    obtain ⟨m1, m2⟩ := g3.2 _ hm
    obtain ⟨i, ei, hi⟩ := less8 _ m1
    obtain ⟨ll, lh⟩ := held_at g2 (g4 _ hm)
    have hk := hs.2 _ hm
    have rl := red_get r1 ((x.counted.val[j.val]!).val - 1)
    have rh := red_get r2 ((x.counted.val[j.val]!).val - 1)
    unfold party.DealEchoed.spares_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zref, vget x.counted rfl hj', lift, ei, vget x.held.low.val hi (by omega),
      vget x.held.high.val hi (by omega), vget sorted hi (by omega), flat_succ, ← d5, ← d6]
    simp only [opens, sums]
    rw [sorted_get _ (by omega)] at hk ⊢
    rw [show (echoedOf x).held.low = rowsOf x.held.low.val.val from rfl, show (echoedOf x).held.high = rowsOf x.held.high.val.val from rfl,
      rows_get, rows_get]
    have eb : (nats x.counted.val).take (j.val + 1) = (nats x.counted.val).take j.val ++ [(x.counted.val[j.val]!).val] := by
      rw [List.take_add_one, ← nats_get, getElem!_pos _ j.val (by simpa using hj'), List.getElem?_eq_getElem (by simpa using hj')]; rfl
    generalize x.counted.val[j.val]! = c at *
    generalize x.held.low.val.val[c.val - 1]! = low at *
    generalize x.held.high.val.val[c.val - 1]! = high at *
    generalize sorted.val[c.val - 1]! = t at *
    have ls : t.spare.val.length = (shapeOf x.session.shape).spares := by rw [← nats_length]; exact hk.2.1
    have lt : ∀ a ∈ nats t.spare.val, a < (shapeOf x.session.shape).lots g := fun a ha => spare_lt hk ha
    have ll' : low.val.length = (shapeOf x.session.shape).low g := ll
    have lh' : high.val.length = (shapeOf x.session.shape).high g := lh
    simp only [Shape.low, Shape.locksAt, Shape.masterAt] at ll'
    step with put_seeds_spec v low.deref t.spare.deref d1 (by rwa [deref_val]) (fun a ha => by
      have := lt a (by rwa [deref_val] at ha); rw [deref_val, ll', Shape.openingsAt]; omega) (by rw [deref_val]; omega) as ⟨v1, b1, b2, b3⟩
    step with keys_spec U.wide U.group hf as ⟨k, hk1⟩
    have z4 : k.val * x.session.shape.spare_keys.val ≤ t.spare.val.length := by rw [ls, hk1]; exact Nat.le_add_right _ _
    step as ⟨n, hn⟩
    step with vto as ⟨ks, s1, s2⟩
    step with openings_at_spec U.wide U.group hf as ⟨o, ho⟩
    step with vfrom as ⟨low', s3, s4⟩
    have ek : nats ks.val = (nats t.spare.val).take ((shapeOf x.session.shape).keys * (shapeOf x.session.shape).spareKeys) := by
      rw [s1, hn, hk1]; simp [nats, List.map_take, shapeOf]
    simp only [deref_val] at b2 b3
    step with put_seeds_spec v1 low' ks b1 (s3 ▸ rl.drop _) (fun a ha => by
      have := hk.2.2.2.2.1 a (ek ▸ ha); omega) (by omega) as ⟨v2, c1, c2, c3⟩
    step with gather_spec U.wide U.group high.deref t.spare.deref (by rwa [deref_val]) (by rw [deref_val]; omega) (fun a ha => by
      rw [deref_val, lh']; exact (Nat.mul_le_mul_left _ (lt a (by rwa [deref_val] at ha))).trans (Nat.le_add_right _ _)) as ⟨p, p1, p2, p3⟩
    simp only [Refine.RangeKeys.znew, Refine.RangeKeys.zref, bind_tc_ok]
    step with spot_weights_spec U.at hf as ⟨y, y1, y2⟩
    simp only [deref_val] at p2 p3
    step with sums_spec U.wide U.group hf p.deref y.deref u (by rwa [deref_val]) (by rwa [deref_val]) d2 (by rw [deref_val, p2, ls])
      (by rw [deref_val]; exact y2) (by omega) as ⟨u', u1, u2, u3⟩
    have k1 : fq v2.val = fq v.val ++ (seedsOf (fq low.val) (nats t.spare.val) ++
        seedsOf ((fq low.val).drop ((shapeOf x.session.shape).openingsAt g)) ((nats t.spare.val).take
          ((shapeOf x.session.shape).keys * (shapeOf x.session.shape).spareKeys))) := by
      rw [c3, b3, ek, s3, fq_drop, ho, List.append_assoc]
    rw [deref_val, p3] at u3
    have lb : b.val.length ≤ 128 := by rw [← nats_length, d7, List.length_take, nats_length]; omega
    split
    · have ec : (UScalar.cast .U32 i).val = i.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
      step as ⟨i8, h8⟩
      step with vpush as ⟨b', q1, _⟩
      refine ⟨_, rfl, c1, u1, by dsimp only; omega, by dsimp only; omega, k1, u3, ?_⟩
      have c : j.val < g.s.t := by scalar_tac
      rw [min_eq_left (by omega)] at d7 ⊢
      rw [eb, ← d7, q1]
      simp only [nats, List.map_append, List.map_singleton]
      rw [h8, ec, hi, Nat.sub_add_cancel m1]
    · refine (spec_ok _).2 ⟨_, rfl, c1, u1, by dsimp only; omega, by dsimp only; omega, k1, u3, ?_⟩
      have c : g.s.t ≤ j.val := by scalar_tac
      rwa [min_eq_right (by omega)] at d7 ⊢
  · rintro it it' ⟨v, u, b⟩ e ⟨d1, d2, d3, d4, d5, d6, d7⟩
    unfold party.DealEchoed.spares_loop0.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val] at d3 d4 d5 d6 d7
    dsimp only at d1 d2 d3 d4 d5 d6 d7
    rw [flat_nats] at d5 d6
    rw [min_eq_right (by simpa [echoedOf] using g5)] at d7
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, d1, d2, by show v.val.length ≤ _; omega, by show u.val.length ≤ _; omega, d5, d6, d7⟩

theorem spares_step_spec (U : On X O grp g) (req : Slice U8) (x : party.DealEchoed) (hx : Own g x.session.group (EchoedGood g x)) :
    x.spares grp req ⦃ r => Gives id (fun y => (sparedOf y.1, bytes y.2.1.val, owned y.2.2.val)) (fun y => SparedGood g y.1) r
      ((echoedOf x).spares O g (bytes req.val)) ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have a2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  unfold party.DealEchoed.spares DealEchoed.spares
  step with session_on U.group U.fit as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (echoedOf x).session.on g = _ from hr]; rfl)
  have hg := hx hr.2
  obtain ⟨⟨g1, g2, g3, g5, g4⟩, g6⟩ := id hg
  rw [show (echoedOf x).session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with links_hold_spec U.at x.held.links x.deal req g2.2.2.2.2.2.1 as ⟨r1, h1⟩
  rcases r1 with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (echoedOf x).held.links.hold O g (echoedOf x).deal _ = _ from h1]; rfl)
  rw [show (echoedOf x).held.links.hold O g (echoedOf x).deal _ = _ from h1.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with sort_all_spec U.at (x := x.session.shape) g1.2 x.deal x.counted.deref (by rw [deref_val]; exact rising_sub g3) as ⟨t, t1, t2⟩
  rw [deref_val] at t1 t2
  have fits : (shapeOf x.session.shape).Fits g := g1.2
  have lc : x.counted.val.length ≤ 128 := by simpa [echoedOf] using (rising_length g3).trans a2
  have two : shape.SPOT_TESTS.val = 2 := by unfold shape.SPOT_TESTS; rfl
  have lo : (shapeOf x.session.shape).opened ≤ 2 ^ 21 := by
    have := (fits.sizes U.group.setting.ok).2.2.2.2.2.2.2.2.2.2.2.1
    have : (shapeOf x.session.shape).keys * (shapeOf x.session.shape).spareKeys ≤ (shapeOf x.session.shape).spares := Nat.le_add_right ..
    unfold Shape.opened; omega
  step with opened_spec U.wide U.group fits as ⟨o, ho⟩
  step with Refine.RangeKeys.uadd o shape.SPOT_TESTS (by omega) as ⟨o1, ho1⟩
  have := Nat.mul_le_mul (show o1.val ≤ 2 ^ 22 by omega) lc
  step with Refine.RangeKeys.umul o1 x.counted.len (by rw [vec_len_val]; omega) as ⟨o2, _⟩
  step with Refine.RangeKeys.umul shape.SPOT_TESTS x.counted.len (by rw [vec_len_val, two]; omega) as ⟨o3, _⟩
  apply spec_bind (shares_spec U x hg t t2)
  rintro ⟨s', g', v, u, b⟩ ⟨e1, e2, v1, u1, v2, u2, v3, u3, eb⟩
  subst e1 e2
  simp only [uncurry_apply_pair]
  step with extend_spec' core.clone.CloneU32 (fun _ => rfl) v u.deref (by rw [deref_val]; omega) as ⟨v', hv⟩
  rw [deref_val] at hv
  apply spec_bind (wipe_words _)
  intro _ _
  apply spec_bind (ct.open_slice_spec _ _)
  intro _ _
  step with packed_spec U.wide v' (hv ▸ v1.append u1) (by rw [hv, List.length_append]; omega) as ⟨y, y1, _⟩
  apply spec_bind (wipe_words _)
  intro _ _
  step as ⟨e, he⟩
  unfold party.DealEchoed.spares_loop1
  apply spec_bind (Refine.RangeKeys.party_loop _ (fun k (c : alloc.vec.Vec (alloc.vec.Vec U8)) => c.val.length = k ∧
    owned c.val = (List.range' 1 k).map ((echoedOf x).covered O g (nats b.val)))
    (fun c : alloc.vec.Vec (alloc.vec.Vec U8) => owned c.val = g.s.parties.map ((echoedOf x).covered O g (nats b.val)))
    g.s.n e _ (by omega) ⟨rfl, rfl⟩ ?_ ?_)
  · intro c hc
    refine (spec_ok _).2 ⟨?_, ⟨⟨g1, g2, g3, g5, g4⟩, t2, eb⟩, g6⟩
    simp only [sparedOf, hc, y1, hv, Refine.RangeKeys.fq_append, v3, u3, eb, t1]
    rfl
  · rintro j k it it' c hj hk e' ⟨c1, c2⟩
    unfold party.DealEchoed.spares_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    step with covered_spec U x hg b.deref (by rwa [deref_val]) j (mem_parties.2 (by omega)) as ⟨y, hy⟩
    step with vpush as ⟨c', q1, q2⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [Refine.RangeKeys.upto_succ, List.map_append, ← c2, q1, List.map_singleton, ← hj, ← deref_val b, ← hy]
    simp [owned]
  · rintro it it' c e' ⟨-, c2⟩
    unfold party.DealEchoed.spares_loop1.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, c2⟩

end Refine.Freshet.Prepare.Decide
