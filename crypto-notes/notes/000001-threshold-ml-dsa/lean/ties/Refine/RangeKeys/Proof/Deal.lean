import Refine.RangeKeys.Proof.DealParts
/-! # deal.rs: the lots of a dealer and the test of a dealing -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem values_length (hg : g.Ok) (sh : Shape) (sid : Bytes) (i a : ℕ) (σ : Vals) (h : σ.length = 17) :
    (form O g sh sid i a σ).values.length = 1314 := by
  obtain ⟨a1, a2, -⟩ := form_lengths (O := O) hg sh sid i a σ
  rw [Lot.values, List.length_append, List.length_append, List.length_ofFn, a1, a2, h]
theorem bodyAt_succ (sh : Shape) (a : ℕ) :
    sh.bodyAt g (a + 1) = sh.bodyAt g a + if a < sh.keyLots then 4416 else 192 * g.b := by
  unfold Shape.bodyAt
  split_ifs with h1 h2 h2
  · omega
  · omega
  · rw [show a + 1 - sh.keyLots = 0 by omega, show sh.keyLots = a + 1 by omega]; omega
  · rw [show a + 1 - sh.keyLots = a - sh.keyLots + 1 by omega, Nat.mul_succ]; omega

@[step] theorem form_lots_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (sid : A64) (i : U8)
    (fresh : Slice U32) (hr : Red fresh.val) (hl : fresh.val.length = 17 * (shapeOf sh).lots g + 8) :
    deal.form_lots grp sh sid i fresh ⦃ r =>
      let L := formLots O g (shapeOf sh) (bytes sid.val) i.val (fq fresh.val)
      Red r.values.val ∧ r.values.val.length = (shapeOf sh).values g ∧
        fq r.values.val = L.flatMap (·.values) ++ cut (fq fresh.val) (17 * (shapeOf sh).lots g) 8 ∧
        bytes r.digests.val = L.flatMap (·.cm) ∧ r.digests.val.length = 64 * (shapeOf sh).lots g ∧
        bytes r.bodies.val = L.flatMap (·.body) ∧ r.bodies.val.length = (shapeOf sh).bodyAt g ((shapeOf sh).lots g) ⦄ := by
  unfold deal.form_lots deal.form_lots_loop
  have hG := U.group
  have hW : 2 ^ 62 ≤ Usize.max := U.wide
  have h8 := tests_val
  have hS : shape.SEED.val = 17 := by simp [shape.SEED]
  obtain ⟨-, -, -, -, -, -, b23, -, -, k, -⟩ := sizes hG.ok hs
  step as ⟨n, hn0⟩
  step as ⟨m, hm⟩
  step as ⟨v0, hv0⟩
  rw [Shape.values, ← hn0] at hm
  rw [Shape.values, formLots, ← hn0]
  rw [← hn0] at hl k
  let F a := form O g (shapeOf sh) (bytes sid.val) i.val a (cut (fq fresh.val) (17 * a) 17)
  let I (k : ℕ) (s : alloc.vec.Vec U32 × alloc.vec.Vec U8 × alloc.vec.Vec U8) : Prop :=
    Red s.1.val ∧ s.1.val.length = 1314 * n.val + 8 ∧ (fq s.1.val).take (1314 * k) = ((List.range k).map F).flatMap (·.values) ∧
      bytes s.2.1.val = ((List.range k).map F).flatMap (·.cm) ∧ s.2.1.val.length = 64 * k ∧
      bytes s.2.2.val = ((List.range k).map F).flatMap (·.body) ∧ s.2.2.val.length = (shapeOf sh).bodyAt g k ∧
      s.2.2.val.length ≤ 4416 * k
  apply spec_bind (index_loop _ I (I n.val) 0#usize n (v0, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8) (by simp)
    ⟨fun x hx => by rw [hv0] at hx; rw [List.eq_of_mem_replicate hx]; decide, by simp [hv0, hm], by simp, rfl, rfl, rfl,
      by simp [Shape.bodyAt, Shape.keyLots], by simp⟩ ?_ ?_)
  · rintro ⟨v, ds, bs⟩ ⟨a1, a2, a3, a4, a5, a6, a7, -⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7
    step as ⟨c, hc⟩
    step as ⟨p, hp⟩
    step as ⟨s, back, t1, t2, t3⟩
    step as ⟨p1, hp1⟩
    step as ⟨p2, hp2⟩
    step as ⟨p3, hp3⟩
    step as ⟨s1, u1, u2⟩
    have ep : p.val = 1314 * n.val := by rw [hp, hc]
    have e1 : s1.val = cut fresh.val (17 * n.val) 8 := by rw [u1, slice_eq_cut, hp3, hp2, hp1, hS, h8, Nat.add_sub_cancel_left]
    have l1 : s1.val.length = 8 := by rw [e1, cut_length]; omega
    have l0 : s.length = s1.length := by rw [Slice.length, Slice.length, t1, l1, List.length_drop]; omega
    step as ⟨s2, e2⟩
    have eb : (back s2).val = v.val.take (1314 * n.val) ++ s1.val := by
      rw [t3, e2, setSlice_eq _ _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil, ep]
    exact ⟨eb ▸ (a1.take _).append (e1 ▸ hr.cut _ _), by rw [eb, List.length_append, List.length_take, l1]; omega,
      by rw [eb, fq_append, fq_take, a3, e1, fq_cut], a4, a5, a6, a7⟩
  · rintro a it it' ⟨v, ds, bs⟩ ha hn ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7 a8
    unfold deal.form_lots_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨p, hp⟩
    step as ⟨c1, hc1⟩
    step as ⟨p1, hp1⟩
    step as ⟨p2, hp2⟩
    step as ⟨s, back, t1, t2, t3⟩
    step as ⟨p3, hp3⟩
    step as ⟨p4, hp4⟩
    step as ⟨p5, hp5⟩
    step as ⟨s1, u1, u2⟩
    have ep : p.val = 1314 * a.val := by rw [hp, hc]
    have e1 : s1.val = cut fresh.val (17 * a.val) 17 := by rw [u1, slice_eq_cut, hp5, hp4, hp3, hS, Nat.add_sub_cancel_left]
    have l1 : s1.val.length = 17 := by rw [e1, cut_length]; omega
    have l0 : s.length = s1.length := by rw [t2, Slice.length, l1, hp2, hp1, hc1, ep, hS, Nat.add_sub_cancel_left]
    step as ⟨s2, e2⟩
    have eb : (back s2).slice.val = v.val.take (1314 * a.val) ++ s1.val ++ v.val.drop (1314 * a.val + 17) := by
      show (back s2).val = _
      rw [t3, alloc.vec.Vec.setSlice!, vec_mk_val, Slice.setSlice!_val, show v.slice.val = v.val from rfl, e2,
        setSlice_eq _ _ _ (by omega), ep, l1]
    have lt : (v.val.take (1314 * a.val)).length = 1314 * a.val := by rw [List.length_take]; omega
    have lb : (back s2).slice.val.length = 1314 * n.val + 8 := by
      rw [eb, List.length_append, List.length_append, lt, l1, List.length_drop]; omega
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step with form_spec U sh hs sid i a (back s2).slice a bs (eb ▸ ((a1.take _).append (e1 ▸ hr.cut _ _)).append (a1.drop _))
      (by omega) (by omega) (by omega) as ⟨d, v', bs', f1, f2, f3, f4, f5⟩
    have ec : cut (fq (back s2).slice.val) (1314 * a.val) 17 = cut (fq fresh.val) (17 * a.val) 17 := by
      rw [← fq_cut, eb, cut, List.append_assoc, List.drop_left' lt, List.take_left' l1, e1, fq_cut]
    have et : (fq (back s2).slice.val).take (1314 * a.val) = (fq v.val).take (1314 * a.val) := by
      rw [← fq_take, eb, List.append_assoc, List.take_left' lt, fq_take]
    rw [ec] at f1 f4 f5
    step as ⟨ds', hds⟩
    have lv := values_length (O := O) hG.ok (shapeOf sh) (bytes sid.val) i.val a.val (cut (fq fresh.val) (17 * a.val) 17)
      (by rw [cut_length, fq_length]; omega)
    have lbd := (form_lengths (O := O) hG.ok (shapeOf sh) (bytes sid.val) i.val a.val (cut (fq fresh.val) (17 * a.val) 17)).2.2.2
    have lbs := congrArg List.length f5
    rw [bytes_length, List.length_append, bytes_length, lbd] at lbs
    refine ⟨_, rfl, f2, f3.trans lb, ?_, ?_, by simp [hds, a5]; omega, ?_, by rw [bodyAt_succ, ← a7]; exact lbs,
      by dsimp only; rw [lbs]; split <;> omega⟩
    · rw [vec_mk_val, f4, List.take_left' (by rw [List.length_append, lv, List.length_take, fq_length]; omega), et, a3,
        List.range_succ, List.map_append, List.flatMap_append]
      simp [F]
    · rw [List.range_succ, List.map_append, List.flatMap_append, ← a4, hds, bytes_append, to_slice_val, f1]; simp [F]
    · rw [List.range_succ, List.map_append, List.flatMap_append, ← a6, f5]; simp [F]
  · rintro it it' ⟨v, ds, bs⟩ hn hs
    unfold deal.form_lots_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hs⟩

theorem claimed_spec (h : GroupIs grp g) (i l : Usize) (header : Slice U8) (hi : i.val ≤ g.n) (hl : l.val ≤ g.n)
    (hh : header.val.length = g.headerLen) : deal.claimed grp i l header ⦃ r =>
      Gives id (fun v : alloc.vec.Vec U32 => fq v.val) (fun v => Red v.val ∧ v.val.length = 8) r
        (claimed g i.val l.val (bytes header.val)) ⦄ := by
  unfold deal.claimed deal.claimed_loop claimed
  obtain ⟨n128, f42⟩ := count_bounds h.ok
  have h8 := tests_val
  have big := usize_big
  have hn := h.n
  have hf := h.f
  rw [Group.headerLen] at hh
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨s, s1, _⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have es : bytes s.val = (bytes header.val).drop (128 + 64 * g.n) := by rw [s1, bytes_drop, e2, e1, hn]
  have e4' : i4.val = 8 * (g.f + 1) := by rw [e4, h8, e3, hf]
  step as ⟨r, hr⟩
  rw [es, e4'] at hr
  cases r with
  | Err k =>
    rw [show unpack _ _ = _ from hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 rfl
  | Ok all =>
    obtain ⟨r1, r2, r3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift]
    step as ⟨i5, e5⟩
    apply spec_bind (push_loop _ (fun j (y : alloc.vec.Vec U32) => y.val = cut all.val (8 * j) 8) i5 _ rfl ?_ ?_)
    · rintro rows ⟨l1, l2⟩
      refine base_weights h i l hi hl fun w w1 w2 w3 => ?_
      have lr : rows.val.length = g.f + 1 := by omega
      apply spec_bind (blend_spec rows.deref w.deref 0#usize shape.DEGREE_TESTS ?_ (by rwa [deref_val])
        (by rw [deref_val]; omega) (by rw [deref_val, deref_val]; omega) fun j hj => ?_)
      · rintro v ⟨v1, v2⟩
        have e : rowsOf rows.val = (List.range (g.f + 1)).map fun j => cut (fq all.val) (8 * j) 8 :=
          list_ext! (by simp [rowsOf, lr]) fun j hj => by
            have hj' : j < g.f + 1 := by simpa [rowsOf, lr] using hj
            rw [rowsOf_row, l2 j (by omega), range_map_get _ hj', fq_cut]
        rw [deref_val, deref_val, e, w3, h8] at v2
        exact (WP.spec_ok _).2 ⟨by rw [r1]; exact congrArg _ v2.symm, v1, by simpa using congrArg List.length v2⟩
      · intro y hy
        rw [deref_val] at hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        rw [← getElem!_pos rows.val j hj, l2 j (by omega)]
        exact r2.cut _ _
      · rw [deref_val] at hj
        rw [deref_val, l2 j (by omega), cut_length, h8]; simp; omega
    · intro j it it' x hj hn' hx
      unfold deal.claimed_loop.body
      dsimp only
      simp only [hn', bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨p1, hp1⟩
      step as ⟨p2, hp2⟩
      step as ⟨t, t1, _⟩
      step with copy32 as ⟨y, hy⟩
      step as ⟨x', hx'⟩
      exact ⟨y, x', by rw [hy, t1, slice_eq_cut, hp, hp2, hp1, h8]; congr 1; omega, hx', rfl⟩
    · intro it it' x hn'
      unfold deal.claimed_loop.body
      dsimp only
      simp only [hn', bind_tc_ok]
      exact (WP.spec_ok _).2 rfl

/-- The degree test on the points v. -/
theorem tested [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (sid : A64) (i : Usize)
    (header : Slice U8) (v e : alloc.vec.Vec U32) (hi : i.val ≤ g.n) (hh : header.val.length = g.headerLen) (hv : Red v.val)
    (lv : v.val.length = (shapeOf sh).values g) (he : Red e.val) (le : e.val.length = 8) :
    (do let i4 ← 64#usize * grp.n
        let i5 ← 128#usize + i4
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) header { «end» := i5 }
        let w ← deal.test_weights grp sh sid (UScalar.cast .U8 i) s
        let i6 ← shape.Shape.lots sh grp
        let y ← deal.scores v.deref i6 w.deref
        let b1 ← deal.same_values y.deref e.deref
        let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          (range_keys.zeroize.Zeroize.Blanket range_keys.U32.Insts.ZeroizeDefaultIsZeroes) y
        if b1 then ok (core.result.Result.Ok v) else do
          let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            (range_keys.zeroize.Zeroize.Blanket range_keys.U32.Insts.ZeroizeDefaultIsZeroes) v
          ok (core.result.Result.Err Abort.Dealers)) ⦃ r =>
      Gives id (fun v : alloc.vec.Vec U32 => fq v.val) (fun v => Red v.val ∧ v.val.length = (shapeOf sh).values g) r
        (if scores (fq v.val) ((shapeOf sh).lots g) (testWeights O g (shapeOf sh) (bytes sid.val) i.val
          ((bytes header.val).take (128 + 64 * g.n))) = fq e.val then .ok (fq v.val) else .error .Dealers) ⦄ := by
  have hX := U.runs
  have hG := U.group
  have hn := hG.n
  have big := usize_big
  obtain ⟨-, n128, -, -, -, -, -, -, -, k, -⟩ := sizes hG.ok hs
  rw [Group.headerLen] at hh
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨s, s1, s2⟩
  apply spec_bind (test_weights_spec U sh hs sid _ s (by simp only [Slice.length] at s2; omega))
  rintro w ⟨w1, w2, w3⟩
  step as ⟨n, hn'⟩
  apply spec_bind (scores_spec v.deref n w.deref (by rwa [deref_val]) (by rwa [deref_val]) (by omega)
    (by rw [deref_val, lv, hn', Shape.values]) (by rw [deref_val, w2, hn']))
  rintro y ⟨y1, y2, y3⟩
  apply spec_bind (same_values_spec hX y.deref e.deref (by rwa [deref_val]) (by rwa [deref_val]) (by simp [y2, le]))
  intro b hb
  rw [deref_val, deref_val, y3, deref_val, deref_val, w3, hn', small_cast8 i (by omega), s1, slice_zero, bytes_take, e5, e4,
    hn] at hb
  step
  split
  · exact (WP.spec_ok _).2 ⟨if_pos (hb.1 ‹_›), hv, lv⟩
  · step
    exact if_neg fun c => ‹¬ _› (hb.2 c)

theorem receive_eq {sh : Shape} {sid header pc secret : Bytes} {i l : ℕ} {e : Vals} (h : claimed g i l header = .ok e) :
    receive O g sh sid i l header pc secret = (if g.Streams i l then .ok (stream O sid i l secret (sh.values g))
      else (unpack (pc.drop 1568) (sh.values g)).map (addVals (stream O sid i l secret (sh.values g)))).bind fun v =>
      if scores v (sh.lots g) (testWeights O g sh sid i (header.take (128 + 64 * g.n))) = e then .ok v else .error .Dealers := by
  rw [receive, h]
  by_cases c : g.Streams i l <;> simp only [c, if_true, if_false, Bind.bind, Except.bind] <;> rfl

@[step] theorem receive_spec [X : Ext] (U : Under X O grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (sid : A64) (i l : Usize)
    (header pc : Slice U8) (s : A32) (hi : i.val ≤ g.n) (hl : l.val ≤ g.n) (hh : header.val.length = g.headerLen)
    (hp : 1568 ≤ pc.val.length) : deal.receive grp sh sid i l header pc s ⦃ r =>
      Gives id (fun v : alloc.vec.Vec U32 => fq v.val) (fun v => Red v.val ∧ v.val.length = (shapeOf sh).values g) r
        (receive O g (shapeOf sh) (bytes sid.val) i.val l.val (bytes header.val) (bytes pc.val) (bytes s.val)) ⦄ := by
  unfold deal.receive
  have hX := U.runs
  have hG := U.group
  have hc := ct_val
  have big := usize_big
  obtain ⟨-, n128, -, -, -, -, -, -, -, k, -⟩ := sizes hG.ok hs
  step as ⟨n, hn⟩
  have nb : n.val ≤ 1314 * 10240 + 8 := by rw [hn, Shape.values]; omega
  apply spec_bind (claimed_spec hG i l header hi hl hh)
  intro r hr
  cases r with
  | Err k =>
    rw [receive, show claimed _ _ _ _ = Except.error k from hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 rfl
  | Ok e =>
    obtain ⟨r1, r2, r3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    rw [receive_eq r1]
    unfold deal.item_in
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (streams_spec hG i l hi hl)
    simp only [eb, bind_tc_ok]
    split
    · simp only [bind_tc_ok]
      step as ⟨st, s1, s2, s3⟩
      rw [small_cast8 i (by omega), small_cast8 l (by omega), hn] at s3
      rw [if_pos (hb.1 ‹_›), ← s3]
      exact tested U sh hs sid i header st e hi hh s1 (s2.trans hn) r2 r3
    rw [if_neg fun c => ‹¬ _› (hb.2 c)]
    step as ⟨t, t1, _⟩
    step as ⟨r', hr'⟩
    rw [t1, hc, bytes_drop, hn] at hr'
    cases r' with
    | Err k =>
      rw [show unpack _ _ = _ from hr']
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (WP.spec_ok _).2 rfl
    | Ok item =>
      obtain ⟨q1, q2, q3⟩ := hr'
      simp only [bind_tc_ok]
      step as ⟨st, s1, s2, s3⟩
      rw [small_cast8 i (by omega), small_cast8 l (by omega), hn] at s3
      apply spec_bind (add_values_spec st.slice item.deref s1 (by rwa [deref_val]) (by rw [deref_val, q3, ← hn]; exact s2.le))
      rintro y ⟨y1, y2, y3⟩
      rw [deref_val] at y3
      rw [q1, ← s3]
      have y4 : addVals (fq st.val) (fq item.val) = fq y.val := y3.symm
      simp only [Except.map, Except.bind, y4]
      exact tested U sh hs sid i header ⟨y⟩ e hi hh y1 (y2.trans (s2.trans hn)) r2 r3

end Refine.RangeKeys
