import Refine.RangeKeys.Proof.DecidePlan
import Refine.RangeKeys.Proof.Deal
import Refine.RangeKeys.Statement.Unsigned
/-! # Rounds 8 and 9 of key generation -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label Within modQ field)
variable {O : Oracles} {g : Group} {grp : shape.Group}

/-- The party holds lot a of dealer i. -/
def Lies (h : keygen.Holdings) (i a : ℕ) : Prop := 1 ≤ i ∧ a < 10240 ∧ ∃ (h1 : i - 1 < h.points.val.val.length)
  (h2 : i - 1 < h.digests.val.length), 1314 * (a + 1) ≤ h.points.val.val[i - 1].val.length ∧
    64 * (a + 1) ≤ h.digests.val[i - 1].val.length ∧ Red h.points.val.val[i - 1].val
theorem lies_of (hg : g.Ok) {x : keygen.DealEchoed} (hx : EchoedGood g x) {i a : ℕ} (hi : i ∈ nats x.counted.val)
    (ha : a < (shapeOf x.session.shape).lots g) : Lies x.held i a := by
  obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hx
  obtain ⟨m1, m2⟩ := g3.2 i hi
  obtain ⟨l1, l2, -⟩ := held_lengths g2
  obtain ⟨p1, p2⟩ := g2.2.2.2 _ (g4 i hi)
  have := (sizes hg g1.1).2.2.2.2.2.2.2.2.2.1
  have e1 : (echoedOf x).held.points[i - 1]! = _ := rows_at x.held.points.val.val (by omega)
  have e2 : (echoedOf x).held.digests[i - 1]! = _ := owned_at x.held.digests.val (by omega)
  rw [e1, fq_length] at p1
  rw [e2, bytes_length] at p2
  have p1 : _ = 1314 * (shapeOf x.session.shape).lots g + 8 := p1
  have p2 : _ = 64 * (shapeOf x.session.shape).lots g := p2
  exact ⟨m1, ha.trans_le this, by omega, by omega, by omega, by omega, g5 _ (List.getElem_mem _)⟩
/-- The three lists hold the party's shares of the lots L. -/
def Gathered (h : keygen.Holdings) (L : List (ℕ × ℕ)) (s o : List U32) (d : List U8) : Prop :=
  (fq s, fq o, bytes d) = (heldOf h).gather L ∧ Red s ∧ Red o ∧ s.length = 1280 ∧ o.length = 17 * L.length ∧ d.length = 64 * L.length
theorem Gathered.start (h : keygen.Holdings) : Gathered h [] (List.replicate 1280 0#u32) [] [] := by
  refine ⟨?_, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide, by simp, List.length_replicate, rfl, rfl⟩
  simp only [Holdings.gather, List.map_nil, List.sum_nil, List.flatMap_nil, fq, List.map_replicate, List.map_const', List.length_range]
  rfl
theorem Gathered.next {h : keygen.Holdings} {L s o d} (hG : Gathered h L s o d) {i a : ℕ} {p s' : List U32} {c : List U8}
    (e1 : (heldOf h).points[i - 1]! = fq p) (e2 : (heldOf h).digests[i - 1]! = bytes c) (l1 : 1314 * (a + 1) ≤ p.length)
    (l2 : 64 * (a + 1) ≤ c.length) (r : Red p) (r' : Red s') (e : fq s' = addVals (fq s) (fq (cut p (1314 * a + 34) 1280))) :
    Gathered h (L ++ [(i, a)]) s' (o ++ cut p (1314 * a + 17) 17) (d ++ cut c (64 * a) 64) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG
  simp only [Holdings.gather, Prod.mk.injEq] at h1
  have l : (fq s').length = 1280 := by rw [e, addVals, List.length_zipWith, fq_length, fq_length, cut_length]; omega
  refine ⟨?_, r', h3.append (r.cut _ _), by rwa [fq_length] at l, by simp [h5]; omega, by simp [h6]; omega⟩
  simp only [Holdings.gather, List.flatMap_append, List.flatMap_singleton, e1, e2, fq_append, bytes_append, ← h1.2.1, ← h1.2.2, fq_cut,
    bytes_cut, Prod.mk.injEq, and_true, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  refine list_ext! (by rw [l, List.length_map, List.length_range]) fun k hk => ?_
  rw [l] at hk
  have b1 : k < (fq s).length := by rw [fq_length]; omega
  have b2 : k < (cut (fq p) (1314 * a + 34) 1280).length := by rw [cut_length, fq_length]; omega
  rw [range_map_get _ hk, ← range_map_get (fun k => (L.map fun e => ((heldOf h).points[e.1 - 1]!)[1314 * e.2 + 34 + k]!).sum) hk,
    ← h1.1, ← cut_get _ _ _ _ hk, e, addVals, fq_cut, getElem!_pos _ k (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    getElem!_pos _ k b1, getElem!_pos _ k b2]

attribute [local step] deref_mut_spec extend32
theorem gather_spec [X : Ext] (U : Under X O grp g) (h : keygen.Holdings) (y : lot.Layout) (hy : (layoutOf y).Ok g) (marks : Slice U8)
    (v : Usize) (hv : v.val < y.nonces.val) (hm : 32 * (v.val + 1) ≤ marks.val.length)
    (hl : ∀ j < g.f + 1, Lies h ((layoutOf y).place v.val j).1 ((layoutOf y).place v.val j).2) :
    keygen.gather grp h y marks v ⦃ e => nonceOf e = (heldOf h).nonce O g (layoutOf y) (bytes marks.val) v.val ∧
      (nonceOf e).Ok g ∧ Red e.share.val ∧ Red e.openings.val ⦄ := by
  have big := usize_big
  have hf := U.group.f
  have hX := U.runs
  have hw : y.width.val = g.f + 1 := hy.1
  obtain ⟨-, -, -, -, a5, -⟩ := group_sizes U.group.ok
  have hS : shape.SEED = 17#usize := by unfold shape.SEED; rfl
  unfold keygen.gather keygen.gather_loop
  rw [hS]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨z, hz⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨d, hd⟩
  let I (j : ℕ) (x : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U8) :=
    Gathered h ((List.range j).map ((layoutOf y).place v.val)) x.1.val x.2.1.val x.2.2.val
  apply spec_bind (index_loop _ I (I (g.f + 1)) _ _ _ (by simp) ?_ ?_ ?_)
  · rintro ⟨s, o, c⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [uncurry_apply_pair, List.length_map, List.length_range] at h1 h2 h3 h4 h5 h6 ⊢
    step as ⟨a, ha⟩
    step as ⟨i6, hi6⟩
    step as ⟨m, hm'⟩
    unfold signer.Nonce.new
    refine (spec_ok _).2 ⟨?_, ⟨by simp [nonceOf, h4], by simp [nonceOf, h5], fun _ => by simp [nonceOf, h4], by simp [nonceOf]⟩, h2, h3⟩
    simp [nonceOf, Holdings.nonce, ← h1, ha, hm', hi6, zeros]
  · have : z.val = List.replicate 1280 0#u32 := by rw [hz]; congr 1; omega
    simp only [I, this]
    exact Gathered.start h
  · rintro j it it' ⟨sh, o, c⟩ hj e hI
    unfold keygen.gather_loop.body
    simp only [e, bind_tc_ok, hS, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with place_spec U.group.ok y hy v j hv (by omega) as ⟨p, a, hp⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ : Lies h p.val a.val := by have := hl j.val (by omega); rwa [← hp] at this
    obtain ⟨-, g2, g3, g4, g5, g6⟩ := id hI
    simp only [List.length_map, List.length_range] at g2 g3 g4 g5 g6
    step*
    all_goals
      have hu : (UScalar.cast .Usize p).val = p.val := by simp
      have e2 : v2 = h.points.val.val[p.val - 1] := by simp only [v2_post, i3_post, i2_post, hu]
      have e1 : s1.val = cut v2.val (1314 * a.val + 34) 1280 := by
        rw [s1_post, slice_eq_cut]; congr 1 <;> scalar_tac
    · rw [e1, e2]; exact m7.cut _ _
    · scalar_tac
    · scalar_tac
    · have e4 : v4 = v2 := by simp only [e2, v4_post, i9_post, i8_post, hu]
      have e5 : v5 = h.digests.val[p.val - 1] := by simp only [v5_post, i14_post, i13_post, hu]
      refine ⟨_, rfl, ?_⟩
      simp only [I, List.range_succ, List.map_append, List.map_singleton, ← hp, s_post1, openings1_post, digests1_post]
      rw [show s3.val = cut v2.val (1314 * a.val + 17) 17 by rw [s3_post, e4, slice_eq_cut]; congr 1 <;> scalar_tac,
        show s4.val = cut v5.val (64 * a.val) 64 by rw [s4_post, slice_eq_cut]; congr 1 <;> scalar_tac]
      exact hI.next (e2 ▸ rows_at _ m3) (e5 ▸ owned_at _ m4) (e2 ▸ m5) (e5 ▸ m6) (e2 ▸ m7) s2_post (by rw [s2_post2, s_post, e1])
  · rintro it it' ⟨s, o, c⟩ e hI
    unfold keygen.gather_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hd, hf] at hI⟩

theorem key_lots_loop [X : Ext] (U : Under X O grp g) (x : keygen.DealEchoed) (hx : EchoedGood g x) (K : alloc.vec.Vec U8)
    (hK : K.val.length ≤ 128) (hin : ∀ i ∈ nats K.val, i ∈ nats x.counted.val) (z : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hz : z.val.val = List.replicate 1280 0#u32) :
    keygen.PlanEchoed.open_loop0 ⟨0#usize, K.len⟩ x.deal K grp x.session.shape x.held z (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new U8) ⦃ h s o l d =>
        let lots := (nats K.val).map fun i => (sort O g (shapeOf x.session.shape) (bytes x.deal.val) i).key
        h = x.held ∧ nats l.val = lots ∧ Gathered x.held ((nats K.val).zip lots) s.val.val o.val d.val ⦄ := by
  have big := usize_big
  have hs : (shapeOf x.session.shape).Fits g := hx.1.1.1
  have hS : shape.SEED = 17#usize := by unfold shape.SEED; rfl
  let key (i : ℕ) := (sort O g (shapeOf x.session.shape) (bytes x.deal.val) i).key
  unfold keygen.PlanEchoed.open_loop0
  refine index_loop _ (fun j (y : zeroize.Zeroizing (alloc.vec.Vec U32) × alloc.vec.Vec U32 × alloc.vec.Vec Usize × alloc.vec.Vec U8) =>
    nats y.2.2.1.val = (List.range j).map (fun k => key (nats K.val)[k]!) ∧ Gathered x.held
      ((List.range j).map fun k => ((nats K.val)[k]!, key (nats K.val)[k]!)) y.1.val.val y.2.1.val y.2.2.2.val) _ _ _ _ (by simp)
    ⟨rfl, by rw [hz]; exact Gathered.start _⟩ ?_ ?_
  · rintro j it it' ⟨sh, o, l, c⟩ hj e ⟨hl, hI⟩
    have hj' : j.val < K.val.length := by simpa using hj
    unfold keygen.PlanEchoed.open_loop0.body
    simp only [e, bind_tc_ok, hS, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨u, hu⟩
    have hu : u.val = p.val := by rw [hu]; simp
    step as ⟨p', hp'⟩
    obtain rfl : p' = p := UScalar.eq_of_val_eq (by rw [hp', u8_cast_val _ (by scalar_tac), hu])
    step with sort_spec U _ hs as ⟨t, ht⟩
    have ek : key p'.val = t.key.val := (congrArg Sorted.key ht).symm
    have ej : (nats K.val)[j.val]! = p'.val := by rw [nats_at _ hj', hp]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ : Lies x.held p'.val t.key.val :=
      lies_of U.group.ok hx (hin _ (hp ▸ List.mem_map_of_mem (List.getElem_mem hj'))) (by
        have := (sort_facts (O := O) U.group.ok hs (bytes x.deal.val) p'.val).1
        simp only [Shape.lots, ← ek, key]; omega)
    obtain ⟨-, g2, g3, g4, g5, g6⟩ := id hI
    have g7 := congrArg List.length hl
    simp only [List.length_map, List.length_range, nats_length] at g2 g3 g4 g5 g6 g7
    step*
    all_goals
      have e2 : v3 = x.held.points.val.val[p'.val - 1] := by simp only [v3_post, i3_post, hu]
      rw [i4_post] at i5_post
      rw [i8_post] at i9_post
      have e1 : s3.val = cut v3.val (1314 * t.key.val + 34) 1280 := by
        rw [s3_post, slice_eq_cut]; congr 1 <;> omega
    · rw [e1, e2]; exact m7.cut _ _
    · rw [s2_post, g4, show s3.val.length = _ from s3_post1]; omega
    · rw [i13_post] at i14_post
      rw [i16_post] at i17_post
      rw [show s5.val.length = _ from s5_post1]; omega
    · rw [i13_post] at i14_post
      rw [i16_post] at i17_post
      have e4 : v5 = v3 := by simp only [e2, v5_post, i12_post, hu]
      have e5 : v6 = x.held.digests.val[p'.val - 1] := by simp only [v6_post, i20_post, hu]
      refine ⟨_, rfl, ?_⟩
      simp only [List.range_succ, List.map_append, List.map_singleton, ej, ek, s2_post1, openings1_post, digests1_post, lots1_post]
      rw [show s5.val = cut v3.val (1314 * t.key.val + 17) 17 by rw [s5_post, e4, slice_eq_cut]; congr 1 <;> omega,
        show s6.val = cut v6.val (64 * t.key.val) 64 by rw [s6_post, slice_eq_cut]; congr 1; omega]
      exact ⟨by rw [← hl]; simp [nats], hI.next (e2 ▸ rows_at _ m3) (e5 ▸ owned_at _ m4) (e2 ▸ m5) (e5 ▸ m6) (e2 ▸ m7) s4_post
        (by rw [s4_post2, s2_post, e1])⟩
  · rintro it it' ⟨sh, o, l, c⟩ e ⟨hl, hI⟩
    unfold keygen.PlanEchoed.open_loop0.body
    simp only [e, bind_tc_ok]
    rw [vec_len_val, ← nats_length K.val, map_range_get (nats K.val) key] at hl
    rw [vec_len_val, ← nats_length K.val, map_range_get (nats K.val) fun i => (i, key i), List.map_prod_left_eq_zip] at hI
    exact (spec_ok _).2 ⟨_, rfl, rfl, hl, hI⟩

theorem open_plan_spec [X : Ext] (U : Under X O grp g) (req : Slice U8) (x : keygen.PlanEchoed)
    (hx : Own g x.earlier.session.group (PlannedGood g x)) : keygen.PlanEchoed.open x grp req ⦃ r =>
      Moves id openedOf (OpenedGood g) r ((plannedOf x).open O g (bytes req.val)) ⦄ := by
  have big := usize_big
  obtain ⟨-, a2, -, -, a5, -⟩ := group_sizes U.group.ok
  have hS : shape.SEED = 17#usize := by unfold shape.SEED; rfl
  unfold keygen.PlanEchoed.open PlanEchoed.open keygen.PlanEchoed.open_loop1
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (plannedOf x).earlier.session.on g = _ from hr]; rfl)
  obtain ⟨hg, ⟨p1, p2, p3, p4, p5⟩, p6, p7⟩ := hx hr.2
  have g1 := hg.1.1
  rw [show (plannedOf x).earlier.session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok, hS]
  step with links_hold_spec U _ g1.2.2 as ⟨r1, h1⟩
  rcases r1 with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (plannedOf x).earlier.session.links.hold O g (plannedOf x).digest _ = _ from h1]; rfl)
  rw [show (plannedOf x).earlier.session.links.hold O g (plannedOf x).digest _ = _ from h1.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  have l1 : x.plan.makers.val.length = g.f + 1 := by simpa [planOf] using p1
  have l2 : x.plan.passing.val.length ≤ 128 := by
    simpa [planOf] using ((List.subperm_of_subset p3 p5).length_le.trans (rising_length hg.1.2.2.1)).trans a2
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨v, hv⟩
  step as ⟨z, hz⟩
  step as ⟨room, hroom⟩
  rw [show alloc.vec.Vec.with_capacity U32 room = alloc.vec.Vec.new U32 from rfl]
  step with key_lots_loop U x.earlier hg x.plan.makers (by omega) (fun i hi => p5 i (p4 i hi)) z (by
    rw [hz]; show v.val = _; rw [hv]; congr 1; omega) as ⟨h, s, o, l, d, e1, e2, e3⟩
  subst e1
  obtain ⟨e3, r1, r2, q1, q2, q3⟩ := e3
  simp only [List.length_zip, List.length_map, nats_length, min_self, l1] at q2 q3
  step with layout_new_spec U x.earlier.session.shape g1.1 x.earlier.deal x.plan.passing.deref (by simp; omega) as ⟨y, hy⟩
  rw [deref_val] at hy
  have oy : (layoutOf y).Ok g := hy ▸ layout_ok U.group.ok g1.1 _ _
  have ny : 32 * y.nonces.val = x.plan.marks.val.length := by
    rw [p7, show y.nonces.val = _ from congrArg Layout.nonces hy]; simp [layout]
  let I (j : ℕ) (ns : alloc.vec.Vec signer.Nonce) := ns.val.map nonceOf = (List.range j).map
    ((heldOf x.earlier.held).nonce O g (layoutOf y) (bytes x.plan.marks.val)) ∧
      ∀ e ∈ ns.val, (nonceOf e).Ok g ∧ Red e.share.val ∧ Red e.openings.val
  apply spec_bind (index_loop _ I (I y.nonces.val) _ _ _ (by simp) (by simp [I]) ?_ ?_)
  · rintro ns ⟨n1, n2⟩
    step with put_values_spec (alloc.vec.Vec.new U8) o.deref (by rwa [deref_val]) (by simp [packedLen]; omega) as ⟨reply, hrep⟩
    apply spec_bind (Refine.Nilas.vec_zeroize_spec _ o)
    intro _ _
    refine (spec_ok _).2 ⟨?_, g1, l1, by simpa [l1] using congrArg List.length e2, q3, p6, q1, r1, oy, by simpa using congrArg List.length n1, n2⟩
    simp only [plannedOf, echoedOf, sessionOf, planOf, openedOf, ← hy, ← e3, n1, hrep, deref_val, e2]
    rfl
  · rintro j it it' ns hj e ⟨n1, n2⟩
    have n3 : ns.val.length = j.val := by simpa using congrArg List.length n1
    have n4 : y.nonces.val ≤ 8192 := oy.2.2.1
    unfold keygen.PlanEchoed.open_loop1.body
    simp only [e, bind_tc_ok]
    step with gather_spec U x.earlier.held y oy x.plan.marks.deref j hj (by rw [deref_val]; omega) (fun k hk => by
      obtain ⟨c1, L, c2, c3⟩ := place_mem oy (v := j.val) hj (oy.1 ▸ hk)
      refine lies_of U.group.ok hg (p5 _ (by rwa [hy] at c1 ⊢)) ?_
      rw [show (layoutOf y).kept = _ from congrArg Layout.kept hy] at c2
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 c2
      exact ((sort_facts U.group.ok g1.1 _ i).2.2.2.2.2.1 _ c3).2) as ⟨n, c1, c2, c3, c4⟩
    step as ⟨ns', hn⟩
    refine ⟨_, rfl, by simp [hn, n1, c1, List.range_succ], fun e he => ?_⟩
    rw [hn] at he
    exact (List.mem_append.1 he).elim (n2 e) fun c => List.mem_singleton.1 c ▸ ⟨c2, c3, c4⟩
  · rintro it it' ns e h
    unfold keygen.PlanEchoed.open_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem vouch_unsigned_spec [X : Ext] (U : Under X O grp g) (pub req : Slice U8) (x : keygen.KeyOpened)
    (hx : Own g x.session.group (OpenedGood g x)) : keygen.KeyOpened.vouch_unsigned x grp pub req ⦃ r =>
      Moves id signerOf (SignerGood g) r ((openedOf x).vouchUnsigned O g (bytes pub.val) (bytes req.val)) ⦄ := by
  obtain ⟨-, -, -, -, a5, -⟩ := group_sizes U.group.ok
  unfold keygen.KeyOpened.vouch_unsigned KeyOpened.vouchUnsigned
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show (openedOf x).session.on g = _ from hr]; rfl)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hx hr.2
  rw [show (openedOf x).session.on g = _ from hr.1]
  simp only [branch_ok, bind_tc_ok, except_ok, lift]
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have m1 : 1 ≤ x.session.links.me.val := g1.2.2.1
  have m2 : x.session.links.me.val ≤ g.n := g1.2.2.2.1
  have cm : (UScalar.cast .U8 x.session.links.me).val = x.session.links.me.val := u8_cast_val _ (by omega)
  apply spec_bind (list_key_spec U.group _ (by omega) (by omega))
  intro s hs
  apply spec_bind (equal_spec U.runs s pub)
  intro b1 hb1
  rw [hs, cm] at hb1
  split
  swap
  · rename_i c
    have ne : g.key (openedOf x).session.links.me ≠ bytes pub.val := fun e => c (hb1.2 e)
    exact (spec_ok _).2 (if_pos ne)
  rw [if_neg (not_not.2 (show g.key (openedOf x).session.links.me = bytes pub.val from hb1.1 ‹_›))]
  step with open_key_spec U.runs x.session.sid x.plan.makers.deref x.lots.deref x.digests.deref req x.plan.sum (by simp; omega)
    (by simp; omega) (by simp; omega) g5 as ⟨r1, h1⟩
  simp only [deref_val] at h1
  rcases r1 with t | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show openKey O (openedOf x).session.sid (openedOf x).plan.makers (openedOf x).lots
      (openedOf x).digests _ (openedOf x).plan.sum = _ from h1]; rfl)
  rw [show openKey O (openedOf x).session.sid (openedOf x).plan.makers (openedOf x).lots
    (openedOf x).digests _ (openedOf x).plan.sum = _ from h1.1]
  simp only [branch_ok, bind_tc_ok, except_ok]
  step with public_key_spec U.group t h1.2 as ⟨pk, k1, k2⟩
  have lt : x.session.terms.note.val.length ≤ 255 := by simpa [sessionOf, Refine.Nilas.terms] using g1.2.1
  step with statement_spec U.group U.wide pk.deref x.session.terms (by simp; omega) (by omega) as ⟨m, hm⟩
  rw [deref_val] at hm
  rw [← k1]
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with new_spec U.runs x.session x.digest pk x.share.val.deref x.layout x.nonces (by rwa [deref_val]) (by rwa [deref_val])
    as ⟨y, y1, y2, y3, y4, y5, y6⟩
  refine ⟨by simp only [y6, deref_val, hm]; rfl, y1 ▸ g1, y4, y5, by rw [y2, y3]; exact g8, fun j => ?_⟩
  rw [show Refine.Nilas.sums y.ledger = 0 from congrArg Signer.ledger y6]
  exact Nat.zero_le _

theorem vouch_then (id : Identity) (req rnd : Bytes) (x : KeyOpened) : x.vouch O g id req rnd = (do
    let y ← x.vouchUnsigned O g id.pub req
    let σ ← id.sign O "range-keys/vouch" y.2 rnd
    pure (y.1, σ)) := by
  unfold KeyOpened.vouch KeyOpened.vouchUnsigned
  cases x.session.on g
  · rfl
  split_ifs
  · rfl
  · cases openKey O x.session.sid x.plan.makers x.lots x.digests req x.plan.sum <;> rfl

theorem vouch_spec [X : Ext] (U : Under X O grp g) (req : Slice U8) (x : keygen.KeyOpened) (id' : nilas.certificate.Identity)
    (rnd : A32) (hx : Own g x.session.group (OpenedGood g x)) : keygen.KeyOpened.vouch x grp id' req rnd ⦃ r =>
      Moves id signerOf (SignerGood g) r ((openedOf x).vouch O g (identityOf id') (bytes req.val) (bytes rnd.val)) ⦄ := by
  rw [vouch_then]
  unfold keygen.KeyOpened.vouch
  apply spec_bind (Refine.Nilas.public_key_spec id')
  intro s hs
  apply spec_bind (vouch_unsigned_spec U s req x hx)
  rw [hs, show bytes id'.public.val = (identityOf id').pub from rfl]
  rintro (⟨y, m⟩ | e) hr
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show KeyOpened.vouchUnsigned O g _ _ _ = _ from hr]; rfl)
  obtain ⟨e1, good⟩ := hr
  rw [e1]
  simp only [branch_ok, bind_tc_ok, lift]
  step with sign_spec U.runs id' card.VOUCH.to_slice m.deref rnd "range-keys/vouch"
    (by rw [to_slice_val]; unfold card.VOUCH; decide) (by simp) (by decide) as ⟨r2, h2⟩
  rw [deref_val] at h2
  rcases r2 with σ | k
  · simp only [branch_ok, bind_tc_ok]
    refine (spec_ok _).2 ⟨?_, good⟩
    show (Identity.sign O _ _ _ _ >>= _) = _
    rw [h2.1]
    rfl
  · simp only [branch_err, residual_err, bind_tc_ok]
    refine (spec_ok _).2 ?_
    show (Identity.sign O _ _ _ _ >>= _) = _
    rw [show Identity.sign O _ _ _ _ = _ from h2]
    rfl

end Refine.RangeKeys
