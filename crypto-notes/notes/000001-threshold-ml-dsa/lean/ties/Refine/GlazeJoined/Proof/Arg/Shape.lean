import Refine.GlazeJoined.Proof.Arg.Bounds
import Refine.GlazeJoined.Proof.Ntt.Basis
/-! # The shape of a commitment, and the setup of an argument -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (nats_at)

theorem shape_spec (S : Sizes) (f : Fine S) (degs : Slice Usize) (hd : nats degs.val = (List.range (S.rows + 1 + S.mixes)).map (degAt S))
    (mu beta lp q eta : Usize) (k : U32) (h1 : mu.val = 17) (h2 : beta.val = S.layers) (h3 : lp.val = S.points)
    (h4 : q.val = S.positions) (h5 : eta.val = S.tests) (h6 : k.val = 14) :
    glaze_proof.pcs.Shape.new degs mu beta lp q eta k ⦃ sh => ShapeIs sh S ∧ Based sh.lvcs S.span ⦄ := by
  unfold glaze_proof.pcs.Shape.new
  have big := usize_big
  obtain ⟨-, b1, b2, b3, b4, b5, -, b7, b8, b9, -, b11, b12, -, b14⟩ := f.bounds
  have ld : degs.val.length = S.rows + 1 + S.mixes := by simpa using congrArg List.length hd
  step
  step
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize =>
    nats r.1.val = (List.range (S.rows + 1 + S.mixes)).map (colAt S) ∧ nats r.2.1.val = (List.range (S.rows + 1 + S.mixes)).map (firstAt S) ∧
      r.2.2.val = S.columns) ?_ ?_
  · unfold glaze_proof.pcs.Shape.new_loop
    refine index_loop _ (fun n (r : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize) =>
      nats r.1.val = (List.range n).map (colAt S) ∧ nats r.2.1.val = (List.range n).map (firstAt S) ∧ r.2.2.val = firstAt S n)
      _ _ _ _ (by simp) ⟨rfl, rfl, by simp [firstAt]⟩ ?_ ?_
    · rintro j it it' ⟨c, g, a⟩ hj ne ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hj : j.val < S.rows + 1 + S.mixes := by simpa [ld] using hj
      have lc : c.val.length = j.val := by simpa using congrArg List.length g1
      have lf : g.val.length = j.val := by simpa using congrArg List.length g2
      simp only [glaze_proof.pcs.Shape.new_loop.body, ne, bind_tc_ok]
      step as ⟨d, ed⟩
      have vd : d.val = degAt S j.val := by
        rw [ed, nats_at hd (by omega), List.getD_eq_getElem _ _ (by simpa using hj)]; simp
      have rng : d.val + 1 = 17 + S.points ∧ colAt S j.val = 1 ∨ d.val = 48 + 2 * S.points ∧ colAt S j.val = 4 := by
        rw [vd]; simp only [degAt, colAt]; split_ifs <;> omega
      have : d.val ≤ 100 := by omega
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
      rw [h1] at ec
      have vc : cc.val = colAt S j.val := by omega
      have next : firstAt S (j.val + 1) = firstAt S j.val + colAt S j.val ∧ firstAt S j.val ≤ 200 := by
        simp only [firstAt, colAt]; split_ifs <;> omega
      refine spec_bind (Pₘ := fun r => r = it') ?_ ?_
      · split
        · simp
        · rename_i hc
          have : cc.val ≤ 1 := by simpa using hc
          step as ⟨i3, e3⟩
          step as ⟨i4, e4⟩
          have : i3 = i4 := UScalar.eq_of_val_eq (by omega)
          step
      · rintro _ rfl
        step as ⟨f', hf'⟩
        step as ⟨c', hc'⟩
        step as ⟨a', ha'⟩
        refine ⟨(c', f', a'), rfl, ?_, ?_, by dsimp only; omega⟩
        · dsimp only; rw [hc', nats_append, g1, List.range_succ, List.map_append]; simp [nats, vc]
        · dsimp only; rw [hf', nats_append, g2, List.range_succ, List.map_append]; simp [nats, g3]
    · rintro it it' ⟨c, g, a⟩ ne ⟨g1, g2, g3⟩
      simp only [glaze_proof.pcs.Shape.new_loop.body, ne, bind_tc_ok]
      rw [show degs.len.val = S.rows + 1 + S.mixes by simp [ld]] at g1 g2 g3
      exact (spec_ok _).2 ⟨_, rfl, g1, g2, by rw [g3, firstAt, if_neg (by omega)]; omega⟩
  · rintro ⟨c, g, a⟩ ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    step with core.num.Usize.div_ceil_spec a beta (by omega) as ⟨nc, enc⟩
    have vc : nc.val = S.across := by rw [enc, g3, h2, Sizes.across]
    step as ⟨i3, e3⟩
    have : beta.val * i3.val ≤ 3 * 23 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨nr, enr⟩
    step as ⟨i4, e4⟩
    refine spec_bind (interp_based i4 (by omega)) fun v hv => spec_bind hv fun lv hl => ?_
    rw [e4, vc, h4, ← b14] at hl
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneUsize degs (fun _ _ => rfl) as ⟨v1, hv1⟩
    exact ⟨⟨h3, h1, h2, by rw [hv1] at hd; exact hd.trans (two_parts ..).symm, by rw [g1, b7]; exact (two_parts ..).symm,
      g2.trans (firsts_eq f).symm, g3, vc, by rw [enr, e3, h1, h2, h3, Sizes.lines, b8], h4, h5, h6, hl.1⟩, hl.2⟩

theorem setup_new' (p : form.Params) (S : Sizes) (f : Fine S) (h : SizesAre p S) (v : alloc.vec.Vec (Usize × Usize))
    (hv : v.length ≤ 128 ∧ ∀ x ∈ pairsOf v.val, x.1 < S.rows ∧ x.2 < S.rows) :
    argument.Setup.new p v ⦃ su => SetupIs su S (pairsOf v.val) ∧ su.p = p ⦄ := by
  unfold argument.Setup.new
  have big := usize_big
  obtain ⟨-, b1, b2, b3, b4, b5, -, b7, b8, b9, -, b11, b12, -, b14⟩ := f.bounds
  have := h.rows
  have := h.mixes
  step with layer_spec f h as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneUsize i1 i2 rfl as ⟨d, hd, _⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step with degree_spec f h as ⟨i5, h5⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneUsize d i4 i5 (by simp) as ⟨d1, hd1⟩
  have e : nats d1.val = (List.range (S.rows + 1 + S.mixes)).map (degAt S) := by
    rw [hd1, hd, List.resize, if_pos (by simp), List.take_of_length_le (by simp; omega), nats_append]
    simp only [nats, List.map_replicate, List.length_replicate]
    rw [show i4.val - i2.val = S.mixes by omega, show i2.val = S.rows + 1 by omega, h5, show i1.val = S.layer - 1 by omega]
    exact two_parts ..
  step with shape_spec S f d1.deref (by simpa using e) _ _ _ _ _ _ h.width h.layers h.points h.positions h.tests h.leaves as ⟨sh, s1, s2⟩
  step with layer_spec f h as ⟨i6, h6⟩
  refine spec_bind (interp_based i6 (by omega)) fun _ hw => spec_bind hw fun row hr => ?_
  refine spec_bind (interp_based p.width (by have := h.width; omega)) fun _ hw => spec_bind hw fun pl hp => ?_
  rw [h6] at hr
  rw [h.width] at hp
  exact (spec_ok _).2 ⟨⟨f, h, rfl, ⟨by simpa [pairsOf] using hv.1, hv.2⟩, s1, hr.1, hp.1, hr.2, hp.2, s2⟩, rfl⟩
theorem setup_new (p : form.Params) (S : Sizes) (f : Fine S) (h : SizesAre p S) (v : alloc.vec.Vec (Usize × Usize))
    (hv : v.length ≤ 128 ∧ ∀ x ∈ pairsOf v.val, x.1 < S.rows ∧ x.2 < S.rows) : argument.Setup.new p v ⦃ su => SetupIs su S (pairsOf v.val) ⦄ :=
  spec_mono (setup_new' p S f h v hv) fun _ h => h.1

/-- A loop on a..b that adds the pairs g i. -/
theorem pairs_loop (body : Span × alloc.vec.Vec (Usize × Usize) → Result (ControlFlow (Span × alloc.vec.Vec (Usize × Usize)) (alloc.vec.Vec (Usize × Usize))))
    (g : ℕ → List (ℕ × ℕ)) (a b : Usize) (v : alloc.vec.Vec (Usize × Usize)) (hab : a.val ≤ b.val) (hl : ∀ i, (g i).length ≤ 1) (hb : v.length + b.val ≤ 200)
    (hs : ∀ (i : Usize) it it' (w : alloc.vec.Vec (Usize × Usize)), i.val < b.val → nextOf it = ok (some i, it') → w.val.length ≤ 200 →
      body (it, w) ⦃ r => ∃ w', r = .cont (it', w') ∧ pairsOf w'.val = pairsOf w.val ++ g i.val ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) = ok (.done w)) :
    loop body (⟨a, b⟩, v) ⦃ r => pairsOf r.val = pairsOf v.val ++ (List.range' a.val (b.val - a.val)).flatMap g ⦄ := by
  refine index_loop body (fun k w => pairsOf w.val = pairsOf v.val ++ (List.range' a.val (k - a.val)).flatMap g ∧ w.val.length ≤ v.length + k ∧ a.val ≤ k)
    _ a b v hab ⟨by simp, by simp, le_rfl⟩ ?_ ?_
  · intro i it it' w h2 e ⟨g1, g2, h1⟩
    refine spec_mono (hs i it it' w h2 e (by omega)) ?_
    rintro _ ⟨w', rfl, h⟩
    refine ⟨w', rfl, by rw [h, g1, show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat]; simp [Nat.add_sub_cancel' h1], ?_, by omega⟩
    have := congrArg List.length h
    have := hl i.val
    simp [pairsOf] at *; omega
  · intro it it' w e g
    rw [hd it it' w e]
    exact (spec_ok _).2 ⟨w, rfl, g.1⟩
theorem key_setup {l L} (h : LayoutIs l L) : keyblock.setup l ⦃ su => SetupIs su L.key keyPairs ∧ su.p = l.key ⦄ := by
  unfold keyblock.setup keyblock.setup_loop
  have big := usize_big
  have r : L.key.rows = 76 := by rcases h.known with rfl | rfl <;> rfl
  have r' := h.key.rows
  refine spec_bind (pairs_loop _ (fun i => [(i, i)]) _ _ _ (by simp) (by simp) (by simp; omega) ?_ ?_) fun v hv => ?_
  · intro i it it' w hi e hw
    simp only [keyblock.setup_loop.body, e, bind_tc_ok]
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by simp [pairsOf, hw']⟩
  · intro it it' w e; simp only [keyblock.setup_loop.body, e, bind_tc_ok]; rfl
  have e : pairsOf v.val = keyPairs := by rw [hv, r', r]; rfl
  have := setup_new' l.key L.key h.fine.2 h.key v ⟨by simpa [pairsOf, keyPairs] using (congrArg List.length e).le.trans (by decide), by rw [e, r]; decide⟩
  rwa [e] at this
theorem block_setup {l L} (h : LayoutIs l L) : relation.setup l ⦃ su => SetupIs su L.block L.pairs ∧ su.p = l.block ⦄ := by
  unfold relation.setup relation.setup_loop0 relation.setup_loop1 relation.setup_loop2
  have big := usize_big
  have r : L.block.rows = 49 ∧ L.rows ≤ 82 := by rcases h.known with rfl | rfl <;> decide
  have r' := h.block.rows
  have w' := h.block.width
  have t := h.test.1
  refine spec_bind (pairs_loop _ (fun i => [(i, i)]) _ _ _ (by simp) (by simp) (by simp) ?_ ?_) fun v hv => ?_
  · intro i it it' w hi e hw
    simp only [relation.setup_loop0.body, e, bind_tc_ok]
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by simp [pairsOf, hw']⟩
  · intro it it' w e; simp only [relation.setup_loop0.body, e, bind_tc_ok]; rfl
  have l1 : v.val.length = 8 := by simpa [pairsOf] using congrArg List.length hv
  refine spec_bind (pairs_loop _ (fun i => [(i, i + 8)]) _ _ _ (by simp) (by simp) (by simp [l1]) ?_ ?_) fun v1 hv1 => ?_
  · intro i it it' w hi e hw
    have hi : i.val < 8 := hi
    simp only [relation.setup_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨w', hw'⟩
    exact ⟨w', rfl, by simp [pairsOf, hw', hj]⟩
  · intro it it' w e; simp only [relation.setup_loop1.body, e, bind_tc_ok]; rfl
  have l2 : v1.val.length = 16 := by simpa [pairsOf, l1] using congrArg List.length hv1
  refine spec_bind (pairs_loop _ (fun i => if i ≤ 31 ∨ L.bits / 17 ≤ i then [(i, i)] else []) _ _ _ (by simp; omega)
    (fun i => by split <;> simp) (by simp [l2]; omega) ?_ ?_) fun v2 hv2 => ?_
  · intro i it it' w hi e hw
    have mu : relation.at.MU.val = 529 := by simp [relation.at.MU]
    have y : relation.at.Y.val = 533 := by simp [relation.at.Y]
    simp only [relation.setup_loop2.body, relation.bits_at, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [w'] at hb
    split
    · step as ⟨w', hw'⟩
      exact ⟨w', rfl, by rw [if_pos (.inl (by scalar_tac))]; simp [pairsOf, hw']⟩
    · step as ⟨c, hc⟩
      step as ⟨d, hd⟩
      rw [w', hc, y, t] at hd
      split
      · step as ⟨w', hw'⟩
        exact ⟨w', rfl, by rw [if_pos (.inr (by unfold Layout.bits; scalar_tac))]; simp [pairsOf, hw']⟩
      · exact (spec_ok _).2 ⟨w, rfl, by rw [if_neg (by unfold Layout.bits; scalar_tac)]; simp⟩
  · intro it it' w e; simp only [relation.setup_loop2.body, e, bind_tc_ok]; rfl
  have e : pairsOf v2.val = L.pairs := by
    rw [hv2, hv1, hv, r', r.1]
    rcases h.known with rfl | rfl <;> decide
  have := setup_new' l.block L.block h.fine.1 h.block v2 (by
    rw [show v2.length = (pairsOf v2.val).length by simp [pairsOf], e]; rcases h.known with rfl | rfl <;> decide)
  rwa [e] at this

end Refine.GlazeJoined
