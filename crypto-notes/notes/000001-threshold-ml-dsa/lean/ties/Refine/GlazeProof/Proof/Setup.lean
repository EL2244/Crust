import Refine.GlazeProof.Proof.Poly
/-! # What the calls derive from the parameters -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)
open ControlFlow

theorem nats_at {l : List Usize} {x : List ℕ} (h : nats l = x) {i : ℕ} (hi : i < l.length) : l[i].val = x.getD i 0 := by
  subst h; simp [nats, List.getD_eq_getElem?_getD, hi]

theorem tail_len : relation.TAIL_LEN ⦃ n => n.val = 7 ⦄ := by
  unfold relation.TAIL_LEN; step*
theorem leaf_len : relation.LEAF ⦃ n => n.val = 1035 ⦄ := by
  unfold relation.LEAF
  have h1 : relation.A_DIGITS.val = 4 := by simp [relation.A_DIGITS]
  have h2 : relation.NA.val = 257 := by simp [relation.NA]
  have := usize_big
  step as ⟨i, hi⟩
  step with tail_len as ⟨j, hj⟩
  step as ⟨k, hk⟩
  rw [hk, hi, hj, h1, h2]

theorem layout_spec (s k : Usize) (hs : s.val = 16) (hk : k.val = 3) : relation.Layout.new s k ⦃ l => LayoutIs l ⦄ := by
  unfold relation.Layout.new
  have h1 : relation.A_DIGITS.val = 4 := by simp [relation.A_DIGITS]
  have h2 : relation.NA.val = 257 := by simp [relation.NA]
  have h3 : relation.NK.val = 128 := by simp [relation.NK]
  have h4 : relation.K0_DIGITS.val = 5 := by simp [relation.K0_DIGITS]
  have h5 : relation.SLACK_DIGITS.val = 10 := by simp [relation.SLACK_DIGITS]
  have h6 : relation.BLOCKS.val = 10 := by simp [relation.BLOCKS]
  have big := usize_big
  step as ⟨sd, e0⟩
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step as ⟨kd, ekd⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨dg, edg⟩
  step with core.num.Usize.div_ceil_spec relation.NA s (by omega) as ⟨i9, e9⟩
  rw [h2, hs] at e9
  step as ⟨pl, epl⟩
  step as ⟨i10, e10⟩
  step with tail_len as ⟨i11, e11⟩
  have vk : kd.val = 386 := by rw [ekd, e1, e, h3, h4, hk]
  have vd : dg.val = 59 := by omega
  have v10 : i10.val = 1088 := by rw [e10, epl, e9, h1, hs]
  generalize hz : Array.make 10#usize [i10, i11, relation.NK, kd, dg, 32#usize, 32#usize, 32#usize, 258#usize, 258#usize] _ = z
  have ez : nats z.val = [1088, 7, 128, 386, 59, 32, 32, 32, 258, 258] := by
    rw [← hz]; simp [nats, v10, e11, h3, vk, vd]
  refine spec_bind (Pₘ := fun r : Array Usize 10#usize × Array Usize 10#usize × Usize =>
    nats r.1.val = [68, 1, 8, 25, 4, 2, 2, 2, 17, 17] ∧ nats r.2.1.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129] ∧
    r.2.2.val = 146) ?_ ?_
  · unfold relation.Layout.new_loop
    refine index_loop _ (fun n (r : Array Usize 10#usize × Array Usize 10#usize × Usize) =>
      (∀ j < n, r.1.val[j]!.val = [68, 1, 8, 25, 4, 2, 2, 2, 17, 17].getD j 0) ∧
      (∀ j < n, r.2.1.val[j]!.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD j 0) ∧
      r.2.2.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129, 146].getD n 0) _ _ _ _ (by simp) ⟨by simp, by simp, rfl⟩ ?_ ?_
    · rintro b it it' ⟨c, f, a⟩ hb ne ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hb : b.val < 10 := by omega
      simp only [relation.Layout.new_loop.body, ne, bind_tc_ok]
      step as ⟨y, hy⟩
      have vy : y.val = [1088, 7, 128, 386, 59, 32, 32, 32, 258, 258].getD b.val 0 := by
        rw [hy]; exact nats_at ez (by simpa using hb)
      step with core.num.Usize.div_ceil_spec y s (by omega) as ⟨q, eq⟩
      have vq : q.val = [68, 1, 8, 25, 4, 2, 2, 2, 17, 17].getD b.val 0 := by
        rw [eq, vy, hs]; generalize b.val = m at hb; interval_cases m <;> rfl
      step as ⟨c', hc'⟩
      step as ⟨f', hf'⟩
      step as ⟨q', hq'⟩
      have eq' : q' = q := by rw [hq', hc']; simp_lists
      have sum : a.val + q.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129, 146].getD (b.val + 1) 0 ∧ a.val + q.val ≤ 146 ∧
          a.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD b.val 0 := by
        rw [g3, vq]; generalize b.val = m at hb; interval_cases m <;> decide
      subst eq'
      step as ⟨a', ha'⟩
      refine ⟨(c', f', a'), rfl, fun j hj => ?_, fun j hj => ?_, by rw [ha']; exact sum.1⟩
      · dsimp only
        rw [hc']
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [← g1 j hj]; simp_lists
        · rw [← vq]; simp_lists
      · dsimp only
        rw [hf']
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [← g2 j hj]; simp_lists
        · rw [← sum.2.2]; simp_lists
    · rintro it it' ⟨c, f, a⟩ ne ⟨g1, g2, g3⟩
      simp only [relation.Layout.new_loop.body, ne, bind_tc_ok]
      rw [h6] at g1 g2 g3
      have key : ∀ (c : Array Usize 10#usize) (x : List ℕ), x.length = 10 → (∀ j < 10, c.val[j]!.val = x.getD j 0) →
          nats c.val = x := fun c x hx h => List.ext_getElem (by simp [hx]) fun j j1 j2 => by
        have := h j (by omega)
        rw [getElem!_pos _ _ (by simp; omega), List.getD_eq_getElem _ _ j2] at this
        simpa [nats] using this
      exact (spec_ok _).2 ⟨_, rfl, key c _ rfl g1, key f _ rfl g2, g3⟩
  · rintro ⟨c, f, a⟩ ⟨g1, g2, g3⟩
    exact (spec_ok _).2 ⟨hs, hk, by dsimp only; omega, vk, vd, g2, g1, g3⟩

theorem frame_spec (L : Level) (hL : Small L) (s lp : Usize) (hs : s.val = 16) (hp : lp.val = L.points) :
    lppc.Frame.new s lp ⦃ fr => FrameIs fr L ⦄ := by
  unfold lppc.Frame.new
  have big := usize_big
  have b := hL.points
  have hd : lppc.DEGREE.val = 9 := by simp [lppc.DEGREE]
  step as ⟨i, hi⟩
  refine spec_bind (interp_spec i (by omega)) fun v hv => spec_bind hv fun rows hr => ?_
  refine spec_bind (interp_spec s (by omega)) fun v1 hv1 => spec_bind hv1 fun om ho => ?_
  rw [hs] at ho
  rw [hi, hs, hp] at hr
  refine spec_bind (from_roots_pol om.points.deref _ (by simpa using ho.points) (by simp)) ?_
  rintro van ⟨V, v1, v2, v3⟩
  step as ⟨i1, hi1⟩
  step as ⟨dw, hdw⟩
  step as ⟨i2, hi2⟩
  rw [hd] at hi2
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  refine ⟨hs, hp, hr, ho, ⟨V, v1, fun e => ?_⟩, ?_, ?_, ?_⟩
  · rw [← eval_pol, v3, Polynomial.eval_prod]
    simp only [List.length_map, List.length_range]
    exact prod_congr rfl fun j hj => by rw [getD_map_range _ (mem_range.1 hj)]; simp
  all_goals simp only [Level.dRow, Level.d1, Level.d2]; omega

theorem push_same (body : Span × alloc.vec.Vec Usize → Result (ControlFlow (Span × alloc.vec.Vec Usize) (alloc.vec.Vec Usize)))
    (x n : Usize) (v : alloc.vec.Vec Usize) (hv : v.val.length + n.val ≤ 4096)
    (hs : ∀ i it it' w, nextOf it = ok (some i, it') → body (it, w) = alloc.vec.Vec.push w x >>= fun w' => ok (cont (it', w')))
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) = ok (done w)) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => r.val = v.val ++ List.replicate n.val x ⦄ := by
  have big := usize_big
  refine index_loop body (fun k w => w.val = v.val ++ List.replicate k x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e h
    have : w.val.length = v.val.length + i.val := by simp [h]
    rw [hs i it it' w e]
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by rw [hw', h, List.replicate_succ', List.append_assoc]⟩
  · intro it it' w e h
    rw [hd it it' w e]
    exact (spec_ok _).2 ⟨w, rfl, h⟩

theorem degrees_eq (L : Level) : List.replicate 146 L.dRow ++ List.replicate L.reps L.d1 ++ List.replicate L.reps L.d2 =
    (List.range L.polys).map L.degree := by
  refine List.ext_getElem (by simp [Level.polys]; omega) fun i h1 h2 => ?_
  simp only [List.getElem_append, List.getElem_replicate, List.length_append, List.length_replicate, List.getElem_map,
    List.getElem_range, Level.degree]
  split_ifs <;> first | rfl | omega

theorem degrees_spec (p : params.Params) (L : Level) (hL : Small L) (hp : ParamsIs p L) :
    params.degrees p ⦃ v => nats v.val = (List.range L.polys).map L.degree ⦄ := by
  unfold params.degrees
  have b := hL.reps
  have r := hp.rho
  step with layout_spec _ _ hp.s hp.digits as ⟨l, hl⟩
  step with frame_spec L hL _ _ hp.s hp.lp as ⟨fr, hf⟩
  step with alloc.vec.from_elem_spec core.clone.CloneUsize fr.dw l.rows rfl as ⟨d, hd, _⟩
  rw [hl.rows] at hd
  unfold params.degrees_loop0 params.degrees_loop1
  refine spec_bind (push_same _ fr.d1 _ _ (by simp [hd]; omega) ?_ ?_) fun d1 h1 => ?_
  · intro i it it' w e; simp only [params.degrees_loop0.body, e, bind_tc_ok]; rfl
  · intro it it' w e; simp only [params.degrees_loop0.body, e, bind_tc_ok]; rfl
  refine spec_mono (push_same _ fr.dgl _ _ (by simp [h1, hd]; omega) ?_ ?_) fun d2 h2 => ?_
  · intro i it it' w e; simp only [params.degrees_loop1.body, e, bind_tc_ok]; rfl
  · intro it it' w e; simp only [params.degrees_loop1.body, e, bind_tc_ok]; rfl
  rw [← degrees_eq, h2, h1, hd]
  simp only [nats, List.map_append, List.map_replicate, hf.dw, hf.d1, hf.dgl, r]

theorem first_mono (L : Level) {i j : ℕ} (h : i ≤ j) : L.first i ≤ L.first j :=
  sum_le_sum_of_subset (range_mono h)

theorem shape_spec (L : Level) (hL : Small L) (degs : Slice Usize) (hd : nats degs.val = (List.range L.polys).map L.degree)
    (mu beta lp q eta : Usize) (k : U32) (h1 : mu.val = 16) (h2 : beta.val = 4) (h3 : lp.val = L.points)
    (h4 : q.val = L.queries) (h5 : eta.val = L.tests) (h6 : k.val = 13) :
    pcs.Shape.new degs mu beta lp q eta k ⦃ sh => ShapeIs sh L ⦄ := by
  unfold pcs.Shape.new
  have big := usize_big
  have b1 := hL.points
  have b2 := hL.reps
  have b3 := hL.nu
  have b4 := hL.width
  have ld : degs.val.length = L.polys := by simpa using congrArg List.length hd
  have lp' : L.polys ≤ 178 := by unfold Level.polys; omega
  step
  step
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize =>
    nats r.1.val = (List.range L.polys).map L.columns ∧ nats r.2.1.val = (List.range L.polys).map L.first ∧ r.2.2.val = L.nu) ?_ ?_
  · unfold pcs.Shape.new_loop
    refine index_loop _ (fun n (r : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize) =>
      nats r.1.val = (List.range n).map L.columns ∧ nats r.2.1.val = (List.range n).map L.first ∧ r.2.2.val = L.first n)
      _ _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_
    · rintro j it it' ⟨c, f, a⟩ hj ne ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hj : j.val < L.polys := by simpa [ld] using hj
      have lc : c.val.length = j.val := by simpa using congrArg List.length g1
      have lf : f.val.length = j.val := by simpa using congrArg List.length g2
      simp only [pcs.Shape.new_loop.body, ne, bind_tc_ok]
      step as ⟨d, ed⟩
      have vd : d.val = L.degree j.val := by
        rw [ed, nats_at hd (by omega), List.getD_eq_getElem _ _ (by simpa using hj)]; simp
      have rng : L.points + 16 ≤ d.val + 1 ∧ d.val ≤ 1000 ∧ (d.val + 1 = 16 + L.points ∨ L.points + 17 ≤ d.val + 1) := by
        rw [vd]; simp only [Level.degree, Level.dRow, Level.d1, Level.d2]; split_ifs <;> omega
      step as ⟨i, hi⟩
      have sat : lift (core.num.Usize.saturating_sub i lp) ⦃ r => r.val = i.val - lp.val ⦄ := by
        simp only [lift, spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
        rw [usize_mk_val _ (by omega)]; omega
      step with sat as ⟨i1, hi1⟩
      have mx : core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 1#usize = ok i1 := by
        have : ¬ i1.val < 1 := by omega
        simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body, core.cmp.impls.PartialOrdUsize.lt,
          liftFun2]
        omega
      rw [mx, bind_tc_ok]
      step with core.num.Usize.div_ceil_spec i1 mu (by omega) as ⟨cc, ec⟩
      have vc : cc.val = L.columns j.val := by rw [ec, hi1, hi, h1, h3, vd, Level.columns]; omega
      have next : L.first (j.val + 1) = L.first j.val + L.columns j.val := sum_range_succ _ _
      have le : L.first (j.val + 1) ≤ L.nu := first_mono L hj
      refine spec_bind (Pₘ := fun r => r = it') ?_ ?_
      · split
        · simp
        · rename_i hc
          have : cc.val ≤ 1 := by simpa using hc
          rw [h1] at ec
          step as ⟨i3, e3⟩
          step as ⟨i4, e4⟩
          step
      · rintro _ rfl
        step as ⟨f', hf'⟩
        step as ⟨c', hc'⟩
        step as ⟨a', ha'⟩
        refine ⟨(c', f', a'), rfl, ?_, ?_, by dsimp only; omega⟩
        · dsimp only; rw [hc', nats_append, g1, List.range_succ, List.map_append]; simp [nats, vc]
        · dsimp only; rw [hf', nats_append, g2, List.range_succ, List.map_append]; simp [nats, g3]
    · rintro it it' ⟨c, f, a⟩ ne g
      simp only [pcs.Shape.new_loop.body, ne, bind_tc_ok]
      rw [show degs.len.val = L.polys by simp [ld]] at g
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro ⟨c, f, a⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    step with core.num.Usize.div_ceil_spec a beta (by omega) as ⟨nc, enc⟩
    have vc : nc.val = L.nc := by rw [enc, g3, h2, Level.nc]; omega
    step as ⟨i3, e3⟩
    step as ⟨nr, enr⟩
    step as ⟨i4, e4⟩
    refine spec_bind (interp_spec i4 (by omega)) fun v hv => spec_bind hv fun lv hl => ?_
    rw [e4, vc, h4] at hl
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneUsize degs (fun _ _ => rfl) as ⟨v1, hv1⟩
    exact ⟨h3, h1, h2, by rw [hv1] at hd; exact hd, g1, g2, g3, vc, by rw [enr, e3, h1, h2, h3, Level.nr], h4, h5, h6, hl⟩

@[step] theorem setup_spec (p : params.Params) (L : Level) (hL : Small L) (hp : ParamsIs p L) :
    proof.Setup.new p ⦃ su => su.p = p ∧ SetupIs su L ⦄ := by
  unfold proof.Setup.new
  step with layout_spec _ _ hp.s hp.digits as ⟨l, hl⟩
  step with frame_spec L hL _ _ hp.s hp.lp as ⟨fr, hf⟩
  step with degrees_spec p L hL hp as ⟨v, hv⟩
  step with shape_spec L hL v.deref (by simpa using hv) _ _ _ _ _ _ hp.mu hp.beta hp.lp hp.queries hp.eta hp.log_n as ⟨sh, hs⟩
  exact ⟨hp, hl, hf, hs⟩

@[step] theorem at_spec (l : relation.Layout) (h : LayoutIs l) (block i : Usize) (hb : block.val < 10) :
    relation.Layout.at l block i ⦃ r c =>
      (r.val, c.val) = entry ([0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD block.val 0) i.val ⦄ := by
  unfold relation.Layout.at
  have hs := h.s
  have big := usize_big
  have top : i.val ≤ Usize.max := by scalar_tac
  step as ⟨f, hf⟩
  have vf : f.val = [0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD block.val 0 := by
    rw [hf]; exact nats_at h.first (by simpa using hb)
  have : f.val ≤ 129 := by
    rw [vf]; exact (by decide : ∀ m < 10, [0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD m 0 ≤ 129) _ hb
  step as ⟨q, hq⟩
  rw [hs] at hq
  step as ⟨r, hr⟩
  step as ⟨c, hc⟩
  rw [entry, ← vf, hr, hq, hc, hs]
@[step] theorem a_digit_spec (l : relation.Layout) (h : LayoutIs l) (k t : Usize) (hk : k.val < 4) (ht : t.val < 257) :
    relation.Layout.a_digit l k t ⦃ r c => (r.val, c.val) = aDigit k.val t.val ⦄ := by
  unfold relation.Layout.a_digit
  have hs := h.s
  have big := usize_big
  have h2 : relation.NA.val = 257 := by simp [relation.NA]
  have h0 : relation.AD.val = 0 := by simp [relation.AD]
  step with core.num.Usize.div_ceil_spec relation.NA l.s (by omega) as ⟨i, hi⟩
  rw [h2, hs] at hi
  have vi : i.val = 17 := hi
  step as ⟨i1, e1⟩
  rw [vi] at e1
  step as ⟨i2, e2⟩
  rw [hs] at e2
  step as ⟨i3, e3⟩
  refine spec_mono (at_spec l h _ i3 (by omega)) ?_
  rintro ⟨r, c⟩ e
  simp only [h0] at e
  show _ = entry 0 _
  rw [show 272 * k.val + t.val = i3.val by omega]
  exact e

theorem places_push (v : List (Usize × Usize)) (p : Usize × Usize) : places (v ++ [p]) = places v ++ [(p.1.val, p.2.val)] := by
  simp [places]
theorem places_length (v : List (Usize × Usize)) : (places v).length = v.length := by simp [places]
theorem places_spec (l : relation.Layout) (h : LayoutIs l) (v : alloc.vec.Vec (Usize × Usize)) (block n : Usize) (b first : ℕ)
    (e : block.val = b) (hb : b < 10) (hf : [0, 68, 69, 77, 102, 106, 108, 110, 112, 129].getD b 0 = first)
    (hv : v.val.length + n.val ≤ 4096) : relation.Layout.places l v block n ⦃ r =>
      places r.val = places v.val ++ (List.range n.val).map (entry first) ∧ r.val.length = v.val.length + n.val ⦄ := by
  unfold relation.Layout.places relation.Layout.places_loop
  have big := usize_big
  refine index_loop _ (fun k (w : alloc.vec.Vec (Usize × Usize)) =>
    places w.val = places v.val ++ (List.range k).map (entry first) ∧ w.val.length = v.val.length + k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' w hi ne ⟨g1, g2⟩
    simp only [relation.Layout.places_loop.body, ne, bind_tc_ok]
    refine spec_bind (at_spec l h block i (by omega)) ?_
    rintro ⟨r, c⟩ ep
    simp only [e, hf] at ep
    step as ⟨w', hw'⟩
    refine ⟨w', rfl, ?_, by simp [hw', g2]; omega⟩
    rw [hw', places_push, g1, List.range_succ, List.map_append, List.append_assoc]
    exact congrArg (_ ++ ·) (congrArg (_ ++ [·]) ep)
  · rintro it it' w ne g
    simp only [relation.Layout.places_loop.body, ne, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

@[step] theorem leaf_places_spec (l : relation.Layout) (h : LayoutIs l) :
    relation.Layout.leaf_places l ⦃ v => places v.val = leafPlaces ⦄ := by
  unfold relation.Layout.leaf_places
  have big := usize_big
  have h1 : relation.A_DIGITS.val = 4 := by simp [relation.A_DIGITS]
  have h2 : relation.NA.val = 257 := by simp [relation.NA]
  step with leaf_len as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun w : alloc.vec.Vec (Usize × Usize) =>
    places w.val = (List.range 4).flatMap (fun k => (List.range 257).map (aDigit k)) ∧ w.val.length = 257 * 4) ?_ ?_
  · unfold relation.Layout.leaf_places_loop0
    refine index_loop _ (fun m (w : alloc.vec.Vec (Usize × Usize)) =>
      places w.val = (List.range m).flatMap (fun k => (List.range 257).map (aDigit k)) ∧ w.val.length = 257 * m)
      _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro k it it' w hk ne ⟨g1, g2⟩
      simp only [relation.Layout.leaf_places_loop0.body, ne, bind_tc_ok]
      refine spec_bind (Pₘ := fun u : alloc.vec.Vec (Usize × Usize) =>
        places u.val = places w.val ++ (List.range 257).map (aDigit k.val) ∧ u.val.length = w.val.length + 257) ?_ ?_
      · unfold relation.Layout.leaf_places_loop0_loop0
        refine index_loop _ (fun m (u : alloc.vec.Vec (Usize × Usize)) =>
          places u.val = places w.val ++ (List.range m).map (aDigit k.val) ∧ u.val.length = w.val.length + m)
          _ _ _ _ (by simp) (by simp) ?_ ?_
        · rintro t jt jt' u ht ne' ⟨f1, f2⟩
          simp only [relation.Layout.leaf_places_loop0_loop0.body, ne', bind_tc_ok]
          refine spec_bind (a_digit_spec l h k t (by omega) (by omega)) ?_
          rintro ⟨r, c⟩ ep
          step as ⟨u', hu'⟩
          refine ⟨u', rfl, ?_, by simp [hu', f2]; omega⟩
          rw [hu', places_push, f1, List.range_succ, List.map_append, List.append_assoc]
          exact congrArg (_ ++ ·) (congrArg (_ ++ [·]) ep)
        · rintro jt jt' u ne' f
          simp only [relation.Layout.leaf_places_loop0_loop0.body, ne', bind_tc_ok]
          rw [h2] at f
          exact (spec_ok _).2 ⟨_, rfl, f⟩
      · rintro u ⟨f1, f2⟩
        refine (spec_ok _).2 ⟨u, rfl, ?_, by omega⟩
        rw [f1, g1, List.range_succ (n := k.val), List.flatMap_append, List.flatMap_singleton]
    · rintro it it' w ne g
      simp only [relation.Layout.leaf_places_loop0.body, ne, bind_tc_ok]
      rw [h1] at g
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro w ⟨g1, g2⟩
    step with tail_len as ⟨n, hn⟩
    refine spec_mono (places_spec l h w _ n 1 68 (by simp [relation.TAIL]) (by omega) rfl (by omega)) fun r hr => ?_
    rw [hr.1, g1, hn]; rfl
@[step] theorem post_places_spec (l : relation.Layout) (h : LayoutIs l) :
    relation.Layout.post_places l ⦃ v => places v.val = laterPlaces ⦄ := by
  unfold relation.Layout.post_places
  have big := usize_big
  have hd := h.digits
  step as ⟨i, e⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (places_spec l h _ _ _ 4 102 (by simp [relation.DIGITS]) (by omega) rfl (by simp [hd])) fun v1 ⟨a1, b1⟩ => ?_
  simp only [with_capacity_val, List.length_nil, hd] at a1 b1
  refine spec_bind (places_spec l h _ _ _ 5 106 (by simp [relation.JB]) (by omega) rfl (by simp [b1])) fun v2 ⟨a2, b2⟩ => ?_
  refine spec_bind (places_spec l h _ _ _ 6 108 (by simp [relation.JT]) (by omega) rfl (by simp [b1, b2])) fun v3 ⟨a3, b3⟩ => ?_
  refine spec_bind (places_spec l h _ _ _ 7 110 (by simp [relation.HB]) (by omega) rfl (by simp [b1, b2, b3])) fun v4 ⟨a4, b4⟩ => ?_
  refine spec_bind (places_spec l h _ _ _ 8 112 (by simp [relation.KB]) (by omega) rfl (by simp [b1, b2, b3, b4]))
    fun v5 ⟨a5, b5⟩ => ?_
  refine spec_mono (places_spec l h _ _ _ 9 129 (by simp [relation.FB]) (by omega) rfl (by simp [b1, b2, b3, b4, b5]))
    fun v6 ⟨a6, b6⟩ => ?_
  rw [a6, a5, a4, a3, a2, a1]; rfl
theorem leafPlaces_inside : leafPlaces.length = 1035 ∧ ∀ p ∈ leafPlaces, p.1 < 146 ∧ p.2 < 16 := by
  refine ⟨by simp [leafPlaces, List.length_flatMap], fun p hp => ?_⟩
  simp only [leafPlaces, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [aDigit, tail, entry] <;> omega
theorem laterPlaces_inside : laterPlaces.length = 671 ∧ ∀ p ∈ laterPlaces, p.1 < 146 ∧ p.2 < 16 := by
  refine ⟨by simp [laterPlaces], fun p hp => ?_⟩
  simp only [laterPlaces, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;>
    simp only [digit, hotJ, hotJ', hotH, vecK, vecF, entry] <;> omega

theorem shift_one (k : U32) (n : ℕ) (hk : k.val = n) (hn : n ≤ 20) : (1#usize <<< k : Result Usize) ⦃ r => r.val = 2 ^ n ⦄ := by
  have tb : k.val < UScalarTy.Usize.numBits := by
    show _ < System.Platform.numBits
    rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨i, hi⟩
  have : 2 ^ n ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) hn
  rw [hi, hk, Nat.shiftLeft_eq, Usize.size, Usize.numBits]
  simp only [UScalarTy.numBits]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> simp <;> omega

@[step] theorem point_spec (sh : pcs.Shape) (L : Level) (h : ShapeIs sh L) (p : Usize) (hp : p.val < 2 ^ 13) :
    pcs.Shape.point sh p ⦃ x => Canon x ∧ fp x = point p.val ⦄ := by
  unfold pcs.Shape.point pcs.domain_shift pcs.Shape.exponent
  have big := usize_big
  have hk := h.log_n
  have cap : pcs.CAP.val = 5 := by simp [pcs.CAP]
  simp only [bind_assoc]
  step as ⟨g, cg, eg⟩
  step as ⟨f, cf, ef⟩
  step with shift_one _ 13 hk (by omega) as ⟨i, hi⟩
  step with root_of_unity_spec i (by rw [hi]; exact ⟨13, rfl⟩) (by omega) as ⟨w, cw, ew⟩
  have mn : core.cmp.Ord.min.trait_default core.cmp.OrdU32 pcs.CAP sh.log_n ⦃ r => r.val = 5 ⦄ := by
    step*
  step with mn as ⟨m, hm⟩
  step with shift_one _ 5 hm (by omega) as ⟨size, hsz⟩
  step with shift_one _ 13 hk (by omega) as ⟨n, hn⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [hsz] at e1
  rw [hsz, hn] at e2
  have v2 : i2.val = 256 := e2
  have : i1.val < 32 := by omega
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  rw [hsz] at e4
  rw [v2] at e3
  step as ⟨i5, e5⟩
  step as ⟨j, ej⟩
  have vj : j.val = i5.val := by rw [ej]; exact usize_cast_u64 _
  step as ⟨f2, c2, e6⟩
  step as ⟨r, cr, er⟩
  refine ⟨cr, ?_⟩
  have a1 : ((field.GENERATOR.val : ℕ) : F) = 7 := by simp [field.GENERATOR]
  rw [er, e6, ef, eg, ew, hi, vj, e5, e3, e1, e4, point, a1, show 2 ^ 17 / 2 ^ 13 = 16 by norm_num,
    show 2 ^ 5 = 32 by norm_num]

theorem shift_eq : (7 : F) ^ 1000003 = ((7 ^ 1000003 % 16476570255361 : ℕ) : F) := by
  rw [← P_eq, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
theorem coset_off : ∀ j < 128, ((j + 1 : ℕ) ^ 8192 % 16476570255361 ≠ (7 ^ 1000003 % 16476570255361) ^ 8192 % 16476570255361) := by
  decide +kernel
/-- No point of the coset is one of the numbers 1 to 128. -/
theorem point_off (p j : ℕ) (hj : j < 128) : point p ≠ (j + 1 : ℕ) := fun c => by
  have no := coset_off j hj
  have one : ((148483674554 : F) ^ 16) ^ 8192 = 1 := by
    rw [← pow_mul, show 16 * 8192 = 2 ^ 16 * 2 by norm_num, pow_mul, root_half]; norm_num
  have e := congrArg (· ^ 8192) c
  rw [point, shift_eq] at e
  generalize 7 ^ 1000003 % 16476570255361 = g at e no
  simp only [mul_pow] at e
  rw [pow_right_comm ((148483674554 : F) ^ 16), one, one_pow, mul_one, ← Nat.cast_pow, ← Nat.cast_pow] at e
  exact no ((ZMod.natCast_eq_natCast_iff' _ _ Moulin.P).1 e.symm)

end Refine.Glaze.Argument
