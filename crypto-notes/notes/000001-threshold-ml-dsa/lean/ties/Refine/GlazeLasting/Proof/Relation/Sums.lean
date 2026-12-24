import Refine.GlazeLasting.Proof.Relation.Total
import Refine.GlazeLasting.Proof.Relation.Placed
import Refine.GlazeLasting.Proof.Relation.Shell
import Refine.GlazeLasting.Proof.Relation.Transcript
/-! # The combinations of all laws of a block -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

variable {W L : ℕ}
section
variable {p} {S : Sizes W L} (lay : Lay p S) {s : relation.Statement} (hs : InputOk s) (g : Slice Fp) {γ : ℕ → F} (hg : Has g.val 1844 γ)
include lay hs hg
theorem links_loop (out : glaze_joined.argument.Sum) {G : Law} (ho : Holding W S.rows out G) : let x := input s
    relation.sum_loop0 ⟨0#usize, 4#usize⟩ s g out ⦃ o => Holding W S.rows o (G +
      ∑ j : Fin 4, γ (356 + j) • (entry (264 + j) + x.lambda j • entry 263 - const (x.link j))) ⦄ := by
  intro x
  unfold relation.sum_loop0
  obtain ⟨-, w2, w4⟩ := words_of hs
  obtain ⟨-, -, -, -, -, -, pe, -, -, -, -, -, pm, -⟩ := places_val
  obtain ⟨-, -, k3, -⟩ := constants
  have sz := lay.known.size
  let d (j : ℕ) : Law := γ (356 + j) • (entry (264 + j) + x.lambda (Fin.ofNat 4 j) • entry 263 - const (x.link (Fin.ofNat 4 j)))
  refine spec_mono (law_loop (Holding W S.rows) id _ G d _ out ho ?_ ?_) ?_
  · intro j it it' w g' hj e q
    have hj : j.val < 4 := hj
    have fj : Fin.ofNat 4 j.val = ⟨j.val, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    simp only [relation.sum_loop0.body, e, bind_tc_ok, k3]
    step as ⟨i4, h4⟩
    step with vec_at w.lin i4 q.lin (by omega) as ⟨f, back, o⟩
    have := o.canon
    step as ⟨i1, h1⟩
    step with slice_get g i1 hg (by omega) as ⟨lk, cl, vl⟩
    step as ⟨f1, c1, v1⟩
    have q := q.on_lin (p := 264 + j.val) ((show i4.val = 264 + j.val by omega) ▸ o.bump f1 _ c1 v1)
    step with vec_at _ relation.at.E q.lin (by omega) as ⟨f2, back1, o1⟩
    have := o1.canon
    step as ⟨i3, h3⟩
    step with slice_get g i3 hg (by omega) as ⟨ti, ct, vt⟩
    step with four_at s.lambda w2 j hj as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step as ⟨f3, c3, v3⟩
    have q := q.on_lin (pe ▸ o1.bump f3 _ c3 v3)
    step as ⟨i6, h6⟩
    step with slice_get g i6 hg (by omega) as ⟨f8, c8, v8⟩
    step with four_at s.link w4 j hj as ⟨f6, c6, v6⟩
    step as ⟨f7, c7, v7⟩
    step with Glaze.add_assign_spec w.target f7 q.canon c7 as ⟨f9, c9, v9⟩
    refine ⟨_, rfl, (q.on_target c9 v9).of_eq ?_⟩
    simp only [d, fj, v5, v7, v4, v6, vl, vt, v8, h1, h3, h6]
    rw [const_smul (x.link _)]
    show _ = g' + _ • (_ + fourOf s.lambda ⟨j.val, hj⟩ • _ - fourOf s.link ⟨j.val, hj⟩ • _)
    module
  · intro it it' w e
    simp [relation.sum_loop0.body, e]
  · rintro o' ⟨o, eo, q⟩
    obtain rfl : o = o' := eo.symm
    refine q.of_eq ?_
    rw [show (4#usize).val = 4 from rfl, sum_range]
    simp only [d, Fin.ofNat_val_eq_self]
variable {m ctx M} (hm : SentIs m S ctx M)
include hm
theorem tests_loop (out : glaze_joined.argument.Sum) {G : Law} (ho : Holding W S.rows out G) : relation.sum_loop1 ⟨0#usize, m.z.len⟩ m.z g out ⦃ o =>
    Holding W S.rows o (G + ∑ j ∈ range 70, γ (360 + j) • (entry (268 + j) - const (M.z[j]! : ℤ))) ⦄ := by
  unfold relation.sum_loop1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, py, -⟩ := places_val
  have k5 := constants.2.2.2.1
  have sz := lay.known.size
  have lz : m.z.val.length = 70 := by rw [← hm.z.2.1, ← hm.z.1, ints_length]
  refine spec_mono (law_loop (Holding W S.rows) id _ G (fun j => γ (360 + j) • (entry (268 + j) - const (M.z[j]! : ℤ))) _ out ho ?_ ?_) ?_
  · intro j it it' w g' hj e q
    have hj : j.val < m.z.val.length := by simpa using hj
    have : j.val < 82 := by omega
    simp only [relation.sum_loop1.body, e, bind_tc_ok, k5]
    step as ⟨i, hi⟩
    step with vec_at w.lin i q.lin (by omega) as ⟨f, back, o⟩
    have := o.canon
    step as ⟨i2, h2⟩
    step with slice_get g i2 hg (by omega) as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    have q := q.on_lin (p := 268 + j.val) ((show i.val = 268 + j.val by omega) ▸ o.bump f2 _ c2 v2)
    step as ⟨i4, h4⟩
    step with slice_get g i4 hg (by omega) as ⟨f3, c3, v3⟩
    step as ⟨z, hz⟩
    have vz : z.val = M.z[j.val]! := by rw [← hm.z.1, ints, getElem!_pos (List.map _ _) _ (by simpa using hj), List.getElem_map, hz]
    step with Glaze.from_i64_spec z (lt_of_le_of_lt (hm.z.2.2 _ (hm.z.1 ▸ List.mem_map_of_mem (hz ▸ List.getElem_mem _))) (by norm_num)) as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step with Glaze.add_assign_spec w.target f5 q.canon c5 as ⟨f6, c6, v6⟩
    refine ⟨_, rfl, (q.on_target c6 v6).of_eq ?_⟩
    rw [v5, v3, v4, v1, h2, h4, vz, const_smul ((M.z[j.val]! : ℤ) : F)]
    module
  · intro it it' w e
    simp [relation.sum_loop1.body, e]
  · rintro o' ⟨o, e, q⟩
    obtain rfl : o = o' := e.symm
    simpa [lz] using q
theorem bits_loop (lin quad : Fps) (t : Fp) {G : Law} (ho : Parts W S.rows lin.val quad.val t G) (on : Std.Array Fp 215#usize) {B : ℕ → F} (hb : Has on.val 215 B) :
    relation.sum_loop2 ⟨0#usize, 215#usize⟩ m.flips g p lin quad t on ⦃ a b c => Parts W S.rows a.val b.val c
      (G + (∑ i ∈ range 215, γ i • (times (595 + i) (595 + i) - entry (595 + i)) + lifted (bitAt M) B)) ⦄ := by
  unfold relation.sum_loop2
  have pb := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sz := lay.known.size
  have lf : m.flips.val.length = 215 := by rw [← hm.flips.2.1, ← hm.flips.1, nats_length]
  rw [← bits_eq]
  refine spec_mono (law_loop (fun (w : Fps × Fps × Fp) g => Parts W S.rows w.1.val w.2.1.val w.2.2 g) id _ G (fun i => γ i • times (595 + i) (595 + i) +
    (B i - B i * (M.flips[i]! : ℕ) - B i * (M.flips[i]! : ℕ) - γ i) • entry (595 + i) - (-(B i * (M.flips[i]! : ℕ))) • const 1) _ (lin, quad, t) ho ?_ ?_) ?_
  · rintro i it it' ⟨a, b, c⟩ g' hi e q
    have hi : i.val < 215 := hi
    dsimp only at q
    simp only [relation.sum_loop2.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step with square_spec lay i1 (by omega) as ⟨i2, h2, s2⟩
    step with quad_at lay.known b i2 q.quad h2 (595 + i.val, 595 + i.val) (by rw [s2, h1, pb]) as ⟨f1, back, c1, put⟩
    step with slice_get g i hg (by omega) as ⟨f2, c2, v2⟩
    step as ⟨f3, c3, v3⟩
    have q := q.on_quad (put f3 _ c3 v3)
    step with array_get on i hb hi as ⟨f4, c4, v4⟩
    step as ⟨d, hd⟩
    step as ⟨d', hd'⟩
    have vd : d'.val = M.flips[i.val]! := by
      rw [← hm.flips.1, nats, getElem!_pos (List.map _ _) _ (by simpa [lf] using hi), List.getElem_map, hd', ← hd]; simp
    step as ⟨f5, c5, v5⟩
    step as ⟨fl, cf, vf⟩
    step as ⟨i5, h5⟩
    step with vec_at a i5 q.lin (by omega) as ⟨f6, back1, o⟩
    have := o.canon
    step with array_get on i hb hi as ⟨f7, c7, v7⟩
    step as ⟨f8, c8, v8⟩
    step as ⟨f9, c9, v9⟩
    step with slice_get g i hg (by omega) as ⟨f10, c10, v10⟩
    step as ⟨f11, c11, v11⟩
    step as ⟨f12, c12, v12⟩
    have q := q.on_lin (p := 595 + i.val) ((show i5.val = 595 + i.val by omega) ▸ o.bump f12 _ c12 v12)
    step with Glaze.sub_assign_spec c fl q.canon cf as ⟨f13, c13, v13⟩
    refine ⟨_, rfl, (q.on_target (a := -fp fl) c13 (by rw [v13, sub_eq_add_neg])).of_eq ?_⟩
    rw [v11, v9, v8, v7, v10, vf, v4, v5, vd, v2, add_assoc, add_sub_assoc]
  · rintro it it' ⟨a, b, c⟩ e
    simp [relation.sum_loop2.body, e]
  · rintro _ ⟨⟨a, b, c⟩, rfl, q⟩
    exact q
omit hg lay in
theorem sum_spec (hf : (input s).Formed) {su} (hu : Ready su S) (c : Slice Fp) (hc : Has c.val 256 fun j => chal (input s) (zeta j)) (G : Slice I16)
    (hG : G.length = 70 * 257) (Γ : List F) (hΓ : Holds g.val Γ ∧ Γ.length = 1844) :
    relation.sum su s c G m g ⦃ o => SumOn W S.rows o (moved W (mixed (laws (input s) (ints G.val) M) Γ)) ⦄ := by
  unfold relation.sum
  have hg := Has.of_holds' hΓ.1 hΓ.2
  have lay := hu.lay
  have sz := lay.known.size; have cnt := (spots lay.known).count
  obtain ⟨-, k2, -, k4, k5, -, -, k8, k9⟩ := constants
  simp only [k2, k4, k5, k8, k9, bind_tc_ok, lift, Array.to_slice_mut, add_columns_eq]
  have e0 := hu.empty
  step with e0 as ⟨o0, q0⟩
  replace q0 : Holding W S.rows o0 0 := ⟨q0.1, by have := q0.2.1; rwa [quad_eq (by omega), cnt] at this, q0.2.2.1, q0.2.2.2⟩
  step with from_at g hg 215#usize (by simp) as ⟨g1, h1⟩
  generalize hz : Array.repeat 215#usize glaze_proof.field.Fp.ZERO = z
  step with sum_shell_spec lay s hf g1 h1 o0 q0 z.to_slice (B := 0) (by rw [to_slice_val, ← hz, Array.repeat_val]; exact Has.zeros _) (by simp) as ⟨o1, b1, q1, a1⟩
  have fs (a : Std.Array Fp 215#usize) (b : Slice Fp) {B} (h : Has b.val 215 B) : (a.from_slice b).val = b.val := by
    rw [Array.from_slice_val _ _ h.length]
  step with sum_roots_spec lay s hf g hg o1 q1 (z.from_slice b1).to_slice (by rw [to_slice_val, fs _ _ a1]; exact a1) (by omega) c hc as ⟨o2, b2, q2, a2⟩
  step as ⟨i1, hi1⟩
  step with from_at g hg i1 (by omega) as ⟨g2, h2⟩
  rw [show i1.val = 353 by omega] at h2
  step with sum_score_spec lay s hf g2 h2 o2 q2 ((z.from_slice b1).from_slice b2).to_slice (by rw [to_slice_val, fs _ _ a2]; exact a2) (by omega) (words_of hs).1 as ⟨o3, b3, q3, a3⟩
  step with sum_kappa_spec lay g hg o3 q3 le_rfl as ⟨o3', q3'⟩
  step with links_loop lay hs g hg o3' q3' as ⟨o4, q4⟩
  step with tests_loop lay hs g hg hm o4 q4 as ⟨o5, q5⟩
  have lg := hg.length
  step as ⟨g3, e3, l3⟩
  have h3 : Has g3.val 70 fun i => Γ.getD (360 + i) 0 := Has.of_at (by simpa using l3) fun i hi => by
    simp only [e3, List.slice, List.getElem_take, List.getElem_drop]; exact hg.at _
  step with columns_at lay.known _ q5 as ⟨s9, back, c1, c2⟩
  step with add_columns_spec G g3 _ _ h3 ⟨by omega, hG.ge⟩ _ Glaze.one_canon s9 _ c1 as ⟨s10, c3⟩
  have q6 := c2 s10 _ c3
  step with bits_loop lay hs g hg hm _ _ _ q6 (((z.from_slice b1).from_slice b2).from_slice b3) (by rw [fs _ _ a3]; exact a3) as ⟨a, b, t, q7⟩
  have q8 : Parts W S.rows a.val b.val t (mixed (laws (input s) (ints G.val) M) Γ) := by
    refine q7.of_eq ?_
    have e1 := shell_eq (bitAt M) (fun i => Γ.getD (215 + i) 0) (input s).shifts
    have e2 := roots_eq (bitAt M) (Γ.getD · 0) (input s).row.b (input s).rotation (chal (input s))
    have e3 := score_eq (bitAt M) (fun i => Γ.getD (353 + i) 0) (input s).row (input s).score
    have e4 := kappa_eq (fun i => Γ.getD (430 + i) 0) coefficient
    rw [mixed_laws, rows_sum, Glaze.one_fp, one_smul]
    simp only [turned, Nat.reduceAdd, Nat.add_zero, show (215#usize).val = 215 from rfl] at e1 e2 e3 ⊢
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [lifted_add, lifted_zero, smul_sub (Γ.getD (360 + _) 0), smul_add (Γ.getD (360 + _) 0), sum_add_distrib, sum_sub_distrib]
    abel
  generalize mixed _ Γ = Z at q8 ⊢
  step with placed_spec lay a.deref (by rw [deref_val]; exact q8.lin) as ⟨v, hv⟩
  have e5 := (spec_ok _).1 (deref_mut_spec a)
  generalize a.deref_mut = pr at e5 ⊢
  obtain ⟨s5, bk⟩ := pr
  obtain ⟨b1', b2'⟩ := e5
  simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have : s5.length = v.val.deref.length := by rw [Slice.length, Slice.length, b1', deref_val, hv.length, q8.lin.length]
  step as ⟨y, hy⟩
  refine ⟨by rw [b2', hy, deref_val]; exact hv, ?_, q8.canon, q8.target⟩
  rw [quad_eq (by omega), cnt]
  exact q8.quad
end
theorem sums_runs {s su} {S : Sizes W L} (hs : InputOk s) (hf : (input s).Formed) (hu : Ready su S) (g : Slice I16)
    (hg : g.length = 70 * 257) {m ctx M} (hm : SentIs m S ctx M) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) :
    Runs (relation.sums su s g m t) (combinations cshake S ((laws (input s) (ints g.val) M).map (moved W)) l T) fun r y =>
      y.length = S.mixes ∧ List.Forall₂ (SumOn W S.rows) r.val y := by
  unfold relation.sums relation.sums_loop combinations
  simp only [constants.2.2.2.2.2.2.1, bind_tc_ok, residues_eq, at_roots_eq]
  rw [List.length_map, laws_length]
  refine Glaze.Runs.map (hu.draws t ht 1844#usize) fun γ Γ eΓ hγ => ?_
  obtain ⟨l1, l2⟩ := matrix_sized eΓ
  have := hu.mixes
  have big := @usize_big
  step as ⟨c0, e0⟩
  step with residues_spec c0 (fun x q => lt_of_le_of_lt (hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x.val (by
    rw [← Vector.mem_toList_iff]; show _ ∈ (ip s.c).toList; rw [ip_toList]; exact List.mem_map_of_mem (by simpa [e0] using q))) (by norm_num)) as ⟨v, hv⟩
  step with at_roots_spec v _ hv (by simp [residues, e0]) as ⟨c, hc⟩
  rw [e0, to_slice_val, ← ip_toList] at hc
  refine spec_mono (sums_loop _ (fun x γ => SumOn W S.rows x (mixed ((laws (input s) (ints g.val) M).map (moved W)) γ)) Γ _ (by simpa using hγ.length_eq) _ rfl ?_ ?_)
    fun r hr => ⟨by rw [List.length_map, l1], List.forall₂_map_right_iff.2 hr⟩
  · intro k it it' w hk e lw
    have lg := hγ.length_eq
    simp only [relation.sums_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with sum_spec hs x.deref hm hf hu c.deref (by rw [deref_val]; exact hc) g hg Γ[k.val]
      ⟨by rw [deref_val, hx]; exact List.Forall₂.get hγ _ _, l2 _ (List.getElem_mem _)⟩ as ⟨o, ho⟩
    step as ⟨w', hw⟩
    exact ⟨o, w', moved_mixed .. ▸ ho, hw, rfl⟩
  · intro it it' w e
    simp [relation.sums_loop.body, e]

end Refine.GlazeLasting.Rel
