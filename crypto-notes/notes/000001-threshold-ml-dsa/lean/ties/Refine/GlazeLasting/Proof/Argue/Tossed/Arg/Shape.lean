import Refine.GlazeJoined.Proof.Arg.Shape
import Refine.GlazeLasting.Proof.Argue.Tossed.Arg.Bounds
import Refine.GlazeJoined.Proof.Ntt.Basis
/-! # The shape of a commitment, and the setup of an argument -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (nats_at)

theorem shape_spec (S : Sizes) (f : Fine S) (degs : Slice Usize) (hd : nats degs.val = (List.range (S.rows + 1 + S.mixes)).map (degAt S))
    (mu beta lp q eta : Usize) (k : U32) (h1 : mu.val = 26) (h2 : beta.val = S.layers) (h3 : lp.val = S.points)
    (h4 : q.val = S.positions) (h5 : eta.val = S.tests) (h6 : k.val = 13) :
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
      have rng : d.val + 1 = 26 + S.points ∧ colAt S j.val = 1 ∨ d.val = 75 + 2 * S.points ∧ colAt S j.val = 4 := by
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
    have : beta.val * i3.val ≤ 3 * 32 := Nat.mul_le_mul (by omega) (by omega)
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

end Refine.GlazeLasting.Argue.Tossed
