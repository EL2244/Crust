import Refine.Freshet.Proof.Prepare.Decisions.Keys
/-! # Round 8 of a party -/
noncomputable section
namespace Refine.Freshet.Prepare.Decide
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (Within modQ Words)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings vget sget vempty zref zmut znew vext aext dext
  vto vfrom vrange srange vpush vfill vmut flatMap_range_get nats_get fq_get fq_length fq_cut fq_drop fq_take q_val)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen lagrange points numbers blend addVals)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}

theorem masters_loop (hw : Wide) (h : GroupIs grp g) (x : party.PlanEchoed) (hx : PlannedGood g x) (v : alloc.vec.Vec U32) (v1 : Red v.val)
    (v2 : v.val.length ≤ 2 ^ 20) : party.PlanEchoed.open_loop1 ⟨0#usize, x.plan.passing.len⟩ x.earlier.earlier.session.shape
      x.earlier.earlier.held.low x.plan.passing grp v ⦃ r => Red r.val ∧ r.val.length ≤ 2 ^ 21 ∧
        fq r.val = fq v.val ++ (nats x.plan.passing.val).flatMap fun i =>
          cut (heldOf x.earlier.earlier.held).low[i - 1]! ((shapeOf x.earlier.earlier.session.shape).masterAt g) 17 ⦄ := by
  obtain ⟨⟨⟨⟨g1, g2, g3, -, g4⟩, -⟩, r1, -⟩, ⟨-, -, p0, -, p1, -⟩, -⟩ := hx
  have fits : (shapeOf x.earlier.earlier.session.shape).Fits g := g1.2
  obtain ⟨l1, -⟩ := held_lengths g2
  have lp : x.plan.passing.val.length ≤ 128 := by
    rw [← nats_length]; exact (nodup_length p0 fun i hi => rising_sub g3 (p1 hi)).trans h.setting.ok.2
  unfold party.PlanEchoed.open_loop1
  refine index_loop _ (fun j (y : alloc.vec.Vec U32) => Red y.val ∧ y.val.length = v.val.length + 17 * j ∧
    fq y.val = fq v.val ++ (List.range j).flatMap fun k => cut (heldOf x.earlier.earlier.held).low[(x.plan.passing.val[k]!).val - 1]!
      ((shapeOf x.earlier.earlier.session.shape).masterAt g) 17) _ _ _ _ (by simp) (by simp [v1]) ?_ ?_
  · rintro j it it' y hj e ⟨d1, d2, d3⟩
    have hj' : j.val < x.plan.passing.val.length := by simpa using hj
    have hm := p1 (nats_mem _ hj')
    obtain ⟨m1, m2⟩ := g3.2 _ hm
    obtain ⟨i, ei, hi⟩ := less8 _ m1
    have ll : _ = (shapeOf x.earlier.earlier.session.shape).low g := (held_at g2 (g4 _ hm)).1
    simp only [Shape.low, Shape.locksAt] at ll
    unfold party.PlanEchoed.open_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget x.plan.passing rfl hj', lift, ei, zref,
      vget x.earlier.earlier.held.low.val hi (by omega)]
    step with master_at_spec hw h fits as ⟨o, ho⟩
    step with vfrom as ⟨s, q1, _⟩
    step with put_one hw y _ o 0#usize s q1 d1 (red_get r1 _) (by simp only [UScalar.ofNatCore_val_eq]; omega) (by omega) as ⟨y', u1, u2, u3⟩
    refine ⟨_, rfl, u1, by omega, ?_⟩
    rw [flat_succ, u3, d3, ho, ← rows_get, List.append_assoc]; rfl
  · rintro it it' y e ⟨d1, d2, d3⟩
    unfold party.PlanEchoed.open_loop1.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val] at d2 d3
    exact (spec_ok _).2 ⟨_, rfl, d1, by omega, by
      rw [d3, flat_nats _ fun i => cut (heldOf x.earlier.earlier.held).low[i - 1]! _ 17]⟩

theorem columns_loop (low : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) (base : alloc.vec.Vec U32)
    (a n : Usize) (z : alloc.vec.Vec (alloc.vec.Vec U32)) (r1 : AllRed low.val.val) (l1 : low.val.val.length = g.s.n)
    (hb : g.s.Rising (nats base.val)) (hl : ∀ i ∈ nats base.val, a.val + n.val ≤ (low.val.val[i - 1]!).val.length)
    (hz : z.val = .replicate g.s.n (alloc.vec.Vec.new U32)) :
    party.PlanEchoed.open_loop3 ⟨0#usize, base.len⟩ low base a n ⟨z⟩ ⦃ r => AllRed r.val.val ∧ rowsOf r.val.val =
      g.s.parties.map fun i => if i ∈ nats base.val then cut (rowsOf low.val.val)[i - 1]! a.val n.val else [] ⦄ := by
  unfold party.PlanEchoed.open_loop3
  refine index_loop _ (fun j (y : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) => AllRed y.val.val ∧ y.val.val.length = g.s.n ∧
    ∀ l, 1 ≤ l → l ≤ g.s.n → (rowsOf y.val.val)[l - 1]! =
      if l ∈ (nats base.val).take j then cut (rowsOf low.val.val)[l - 1]! a.val n.val else []) _ _ _ _ (by simp) ⟨?_, by simp [hz], ?_⟩ ?_ ?_
  · intro v hv
    rw [hz] at hv
    rw [List.eq_of_mem_replicate hv]
    exact Refine.RangeKeys.Red.nil
  · intro l h1 h2
    simp [rowsOf, hz, show l - 1 < g.s.n by omega]
  · rintro j it it' y hj e ⟨d1, d2, d3⟩
    have hj' : j.val < base.val.length := by simpa using hj
    have hm := nats_mem _ hj'
    obtain ⟨m1, m2⟩ := hb.2 _ hm
    have ll := hl _ hm
    obtain ⟨i, ei, hi⟩ := Refine.RangeKeys.less (UScalar.cast .Usize base.val[j.val]!) (k := (base.val[j.val]!).val - 1)
      (by rw [U32.cast_Usize_val_eq]; omega)
    have eb : (nats base.val).take (j.val + 1) = (nats base.val).take j.val ++ [(base.val[j.val]!).val] := by
      rw [List.take_add_one, ← nats_get, getElem!_pos _ j.val (by simpa using hj'), List.getElem?_eq_getElem (by simpa using hj')]; rfl
    have rl := red_get r1 ((base.val[j.val]!).val - 1)
    have el := rows_get low.val.val ((base.val[j.val]!).val - 1)
    unfold party.PlanEchoed.open_loop3.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget base rfl hj', lift, ei, zref, zmut, vget low.val hi (by omega), eb]
    generalize base.val[j.val]! = b at *
    generalize low.val.val[b.val - 1]! = p at *
    have b2 : p.val.length ≤ Usize.max := p.property
    step as ⟨c, hc⟩
    step with vrange p a c n.val hc (by omega) as ⟨s, q1, q2⟩
    apply spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
    intro u hu
    have eu : u.val = cut p.val a.val n.val := by rw [← q1, hu]; rfl
    step with Refine.RangeKeys.vmut' as ⟨old, back, _, q3⟩
    refine ⟨_, rfl, fun v hv => ?_, by simp [q3, d2], fun l h1 h2 => ?_⟩
    · rw [q3] at hv
      exact (List.mem_or_eq_of_mem_set hv).elim (d1 v) fun c => by rw [c, eu]; exact rl.cut _ _
    · dsimp only
      rw [q3, rowsOf, List.map_set, hi]
      by_cases c : l = b.val
      · subst c
        rw [if_pos (by simp), el, ← fq_cut, ← eu]
        simp [List.getElem!_eq_getElem?_getD, d2, show b.val - 1 < g.s.n by omega]
      · simp only [List.mem_append, List.mem_singleton, c, or_false, ← d3 l h1 h2]
        simp only [List.getElem!_eq_getElem?_getD]
        rw [List.getElem?_set_ne (by omega)]; rfl
  · rintro it it' y e ⟨d1, d2, d3⟩
    unfold party.PlanEchoed.open_loop3.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val, ← nats_length, List.take_length] at d3
    exact (spec_ok _).2 ⟨_, rfl, d1, Refine.RangeKeys.upto_ext (by simp [rowsOf, d2]) d3⟩

variable [X : Ext]
theorem nonces_loop (U : On X O grp g) (x : party.PlanEchoed) (hx : PlannedGood g x) (n : Usize)
    (hn : n.val = (shapeOf x.earlier.earlier.session.shape).nonces g x.plan.passing.val.length) :
    party.PlanEchoed.open_loop2 ⟨0#usize, n⟩ x.earlier.earlier.session.group x.earlier.earlier.session.me x.earlier.earlier.session.shape
      x.earlier.earlier.session.sid x.earlier.earlier.held.low x.earlier.earlier.held.high x.earlier.earlier.held.digests
      x.earlier.earlier.held.headers x.earlier.earlier.held.links x.earlier.earlier.held.sieves x.earlier.earlier.held.rows
      x.earlier.earlier.counted x.earlier.earlier.deal x.earlier.sorted x.earlier.base x.plan.passing x.plan.makers x.plan.sums x.digest grp
      ⟨alloc.vec.Vec.new _⟩ ⦃ r => AllRed r.val.val ∧ (∀ v ∈ rowsOf r.val.val, v.length = g.s.width) ∧
        rowsOf r.val.val = (List.range n.val).map ((plannedOf x).nonce O g) ⦄ := by
  unfold party.PlanEchoed.open_loop2
  refine index_loop _ (fun j (y : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) => y.val.val.length = j ∧ AllRed y.val.val ∧
    (∀ v ∈ rowsOf y.val.val, v.length = g.s.width) ∧ rowsOf y.val.val = (List.range j).map ((plannedOf x).nonce O g)) _ _ _ _ (by simp)
    (by simp [AllRed, rowsOf]) ?_ ?_
  · rintro j it it' y hj e ⟨d0, d1, d2, d3⟩
    have b : n.val ≤ Usize.max := by scalar_tac
    unfold party.PlanEchoed.open_loop2.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zmut]
    step with nonce_share_spec U x hx j (by omega) as ⟨v, v1, v2, v3⟩
    step with vpush as ⟨y', q1, q2⟩
    have e' : rowsOf y'.val = rowsOf y.val.val ++ [fq v.val] := by simp [q1, rowsOf]
    refine ⟨_, rfl, by dsimp only; omega, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · rw [q1] at hu
      exact (List.mem_append.1 hu).elim (d1 u) fun c => List.mem_singleton.1 c ▸ v1
    · rw [e'] at hu
      exact (List.mem_append.1 hu).elim (d2 u) fun c => by rw [List.mem_singleton.1 c, fq_length, v2]
    · rw [e', d3, v3, List.range_succ, List.map_append]; rfl
  · rintro it it' y e ⟨-, d⟩
    unfold party.PlanEchoed.open_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, d⟩

theorem words_clone (v : alloc.vec.Vec U32) : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem open_spec (U : On X O grp g) (req : Slice U8) (x : party.PlanEchoed)
    (hx : Own g x.earlier.earlier.session.group (PlannedGood g x)) : party.PlanEchoed.open x grp req ⦃ r =>
      Moves id openedOf (OpenedGood g) r ((plannedOf x).open O g (bytes req.val)) ⦄ := by
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have a2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  unfold party.PlanEchoed.open PlanEchoed.open
  step with session_on U.group U.fit as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (plannedOf x).earlier.earlier.session.on g = _ from hr]; rfl)
  have hg := hx hr.2
  obtain ⟨⟨⟨⟨g1, g2, g3, g6, g4⟩, g5, g7⟩, r1, r2, r3⟩, ⟨p0, p3, p4, p2, p1, p5⟩, p6⟩ := id hg
  rw [show (plannedOf x).earlier.earlier.session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with links_hold_spec U.at x.earlier.earlier.held.links x.digest req g2.2.2.2.2.2.1 as ⟨r1, h1⟩
  rcases r1 with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (plannedOf x).earlier.earlier.held.links.hold O g (plannedOf x).digest _ = _ from h1]; rfl)
  rw [show (plannedOf x).earlier.earlier.held.links.hold O g (plannedOf x).digest _ = _ from h1.1]
  have fits : (shapeOf x.earlier.earlier.session.shape).Fits g := g1.2
  obtain ⟨y1, y2, -, -, -, z0, -⟩ := fits.sizes U.group.setting.ok
  have y1' : 1 ≤ x.earlier.earlier.session.shape.views.val := y1
  have y2' : x.earlier.earlier.session.shape.views.val ≤ 16384 := y2
  obtain ⟨-, -, -, -, z5⟩ := Group.sizes U.group.setting.ok
  obtain ⟨-, s1, -⟩ := U.group.setting.ok.sizes
  obtain ⟨l1, -, l3, -⟩ := held_lengths g2
  have ld : x.plan.makers.val.length = g.s.f + 1 := by simpa [planOf] using p0
  have lp : x.plan.passing.val.length ≤ 128 := by
    rw [← nats_length]; exact (nodup_length p4 fun i hi => rising_sub g3 (p1 hi)).trans a2
  have eb : nats x.earlier.base.val = (nats x.earlier.earlier.counted.val).take g.s.t := g7
  have hb : g.s.Rising (nats x.earlier.base.val) := eb ▸ rising_take g3 _
  obtain ⟨m1, m2⟩ : 1 ≤ x.earlier.earlier.session.me.val ∧ x.earlier.earlier.session.me.val ≤ g.s.n := mem_parties.1 g1.1
  obtain ⟨me, eme, hme⟩ := Refine.RangeKeys.less x.earlier.earlier.session.me (k := x.earlier.earlier.session.me.val - 1) (by omega)
  simp only [branch_ok, bind_tc_ok, except_ok, znew, zref, view_eq, eme, vempty]
  step with width_spec U.group as ⟨wd, hwd⟩
  step with keys_spec U.wide U.group fits as ⟨k, hk⟩
  have := Nat.mul_le_mul z5 z0
  step with Refine.RangeKeys.umul wd k (by rw [hwd, hk]; omega) as ⟨n1, h1'⟩
  step with zero_words as ⟨z, z1, z2, z3⟩
  step with keys_spec U.wide U.group fits as ⟨k', hk'⟩
  have := Nat.mul_le_mul z0 (show x.plan.makers.val.length ≤ 43 by omega)
  step with Refine.RangeKeys.umul k' x.plan.makers.len (by rw [hk', vec_len_val]; omega) as ⟨m0, q0⟩
  rw [hk', vec_len_val] at q0
  step with Refine.RangeKeys.uadd m0 x.plan.passing.len (by rw [vec_len_val]; omega) as ⟨m3, q3⟩
  rw [vec_len_val] at q3
  step with Refine.RangeKeys.umul shape.SEED m3 (by rw [seed_val]; omega) as ⟨m4, _⟩
  rw [show alloc.vec.Vec.with_capacity U32 m4 = alloc.vec.Vec.new U32 from rfl]
  clear hk' k'
  step with keys_spec U.wide U.group fits as ⟨k', hk'⟩
  step with Refine.RangeKeys.umul k' x.plan.makers.len (by rw [hk', vec_len_val]; omega) as ⟨n2, h2⟩
  rw [hwd, hk] at h1'
  step with keys_loop U.wide U.group x hg wd n2 hwd (by rw [h2, hk', vec_len_val]) z z1 (z2.trans h1') z3 as ⟨ks, v, k1, v1, k2, v2, k3, v3⟩
  step with masters_loop U.wide U.group x hg v v1 v2 as ⟨v', u1, u2, u3⟩
  step with nonces_spec U.wide U.group fits x.plan.passing.len (by rw [vec_len_val]; omega) as ⟨n3, h3⟩
  rw [vec_len_val] at h3
  step with nonces_loop U x hg n3 h3 as ⟨ns, n4, n5, n6⟩
  step with locks_at_spec U.wide U.group fits as ⟨a, ha⟩
  step as ⟨len, hlen⟩
  step with vfill _ _ _ (words_clone _) as ⟨c0, hc0⟩
  have hl : ∀ i ∈ nats x.earlier.base.val, a.val + len.val ≤ (x.earlier.earlier.held.low.val.val[i - 1]!).val.length := fun i hi => by
    rw [(held_at g2 (g4 i (List.mem_of_mem_take (eb ▸ hi)))).1, ha, hlen]; exact Nat.le_add_right _ _
  step with columns_loop _ x.earlier.base a len c0 r1 l1 hb hl (hn ▸ hc0) as ⟨cs, c1, c2⟩
  have c3 : cs.val.val.length = g.s.n := by simpa [rowsOf, Setting.parties] using congrArg List.length c2
  have c4 : ∀ i ∈ nats x.earlier.base.val, (rowsOf cs.val.val)[i - 1]!.length = 36 * x.earlier.earlier.session.shape.views.val := fun i hi => by
    have := hl i hi
    rw [c2, Setting.parties, Refine.RangeKeys.upto_get _ (hb.2 i hi).1 (hb.2 i hi).2, if_pos hi, rows_get, Refine.RangeKeys.cut_length, fq_length]
    omega
  have c5 : (rowsOf cs.val.val)[x.earlier.earlier.session.me.val - 1]! = [] ↔ x.earlier.earlier.session.me.val ∉ nats x.earlier.base.val :=
    ⟨fun e c => by have := c4 _ c; rw [e] at this; simp at this; omega,
      fun c => by rw [c2, Setting.parties, Refine.RangeKeys.upto_get _ m1 m2, if_neg c]⟩
  have c6 : (cs.val.val[x.earlier.earlier.session.me.val - 1]!).val = [] ↔ x.earlier.earlier.session.me.val ∉ nats x.earlier.base.val := by
    rw [← c5, rows_get]; simp [fq]
  rw [ha, hlen] at c2
  have good (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) (h1 : AllRed rows.val.val)
      (h2 : Sized (rowsOf rows.val.val) (if (rowsOf cs.val.val)[x.earlier.earlier.session.me.val - 1]! = [] then 1 else g.s.f + 1)
        (36 * x.earlier.earlier.session.shape.views.val)) :
      OpenedGood g ⟨x.earlier.earlier.session, x.earlier.earlier.held.links, x.earlier.earlier.held.digests, x.earlier.sorted,
        x.earlier.base, x.plan, x.digest, ks, ns, cs, rows⟩ :=
    ⟨⟨g1, g2.2.2.2.2.2.1, ⟨p0, p3, p4, p2, fun i hi => rising_sub g3 (p1 hi), p5⟩, ⟨g5.1, fun i hi => g5.2 i (p1 (p2 hi))⟩, g2.2.2.1,
      fun i hi => (g2.2.2.2.2.2.2.2 _ (g4 i (p1 (p2 hi)))).2.2, hb,
      by show (nats x.earlier.base.val).length = _; rw [eb, List.length_take]; exact min_eq_left g6,
      by show (fq ks.val.val).length = _; rw [fq_length, k2, z2, h1']; rfl, n5, by simpa [openedOf, rowsOf] using c3, c4, h2⟩,
      p6, k1, n4, c1, h1⟩
  simp only [vget' cs.val hme (by omega), bind_tc_ok]
  by_cases c : x.earlier.earlier.session.me.val ∈ nats x.earlier.base.val
  · simp only [decide_eq_true_eq, c6, c, not_true, if_false, bind_tc_ok]
    apply spec_bind (ct.open_slice_spec _ _)
    intro _ _
    step with packed_spec U.wide v' u1 (by omega) as ⟨reply, e1, _⟩
    apply spec_bind (wipe_words _)
    intro _ _
    refine ⟨?_, good _ r3 (by rw [if_neg (fun e => c5.1 e c)]; exact g2.2.2.2.2.2.2.1)⟩
    rw [if_pos (show (plannedOf x).earlier.earlier.session.me ∈ (plannedOf x).earlier.base from c)]
    simp only [openedOf, e1, u3, v3, k3, n6, c2, h3]
    rw [← nats_length x.plan.passing.val]
    rfl
  · simp only [decide_eq_true_eq, c6, c, not_false_eq_true, if_true, bind_tc_ok]
    step with column_spec U.wide U.group x.earlier.earlier ⟨⟨g1, g2, g3, g6, g4⟩, r1, r2, r3⟩ x.earlier.base.deref (by rwa [deref_val]) _ g1.1
      as ⟨own, o1, o2, o3⟩
    apply spec_bind (ct.open_slice_spec _ _)
    intro _ _
    step with packed_spec U.wide v' u1 (by omega) as ⟨reply, e1, _⟩
    apply spec_bind (wipe_words _)
    intro _ _
    step with vfill _ _ _ (words_clone _) as ⟨rows, e2⟩
    have e3 : rows.val = [own] := e2
    refine ⟨?_, good _ (by simpa [AllRed, e3] using o1) (by rw [if_pos (c5.2 c)]; simp [Sized, rowsOf, e3, o2])⟩
    rw [if_neg (show (plannedOf x).earlier.earlier.session.me ∉ (plannedOf x).earlier.base from c)]
    rw [deref_val] at o3
    simp only [openedOf, e1, u3, v3, k3, n6, c2, h3, e3, show rowsOf [own] = [fq own.val] from rfl, o3]
    rw [← nats_length x.plan.passing.val]
    rfl

end Refine.Freshet.Prepare.Decide
