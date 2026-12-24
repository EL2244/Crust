import Refine.SeedEngineFirm.Proof.Slots.Laws
/-! # The points of G in one slot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test}

theorem side_values (W : Words64) {B : check.Big T} (h : Laws C P B) (ht : TestOk C P t) {s x} (hs : Stands P s x)
    {l c p} (hc : Side C P t l c p) (hl : l < t.blocks.val.length) (hg : GroupsThere P t x l) (b : Usize) (hb : b.val = blocks t l) :
    check.Side.values B c P s b ⦃ r => Are C.good C.el r.val ((p x.points).values C.toChecks b.val) ⦄ := by
  obtain ⟨b2, b8⟩ := hb ▸ ht.at hl
  have hP := ht.base
  obtain ⟨z, hz, zero⟩ := h.whole.zero
  obtain ⟨-, gx, gy, gf, -⟩ := hc.goods
  obtain ⟨ex, ey, -, -⟩ := hc.main x.points
  obtain ⟨e1, e2⟩ := hc.parts x.points
  have near := hc.near h.pack.2.1 x.points b.val
  have bb : b.val * b.val ≤ 64 := by nlinarith
  unfold check.Side.values
  simp only [hz, bind_tc_ok]
  refine spec_bind (mul_ok W b b (by omega)) fun i ei => spec_bind (fromElem_spec _ z (h.whole.clone z) i) fun q ep => ?_
  refine spec_bind (mul_ok W b b (by omega)) fun i1 ei1 => spec_bind (fromElem_spec _ z (h.whole.clone z) i1) fun sums es => ?_
  have ap : Are C.good C.el q.val (List.replicate i.val 0) := ep ▸ are_replicate zero _
  have asm : Are C.good C.el sums.val (List.replicate i1.val 0) := es ▸ are_replicate zero _
  have lp : q.val.length = b.val * b.val := by rw [ep, List.length_replicate, ei]
  have ls : sums.val.length = b.val * b.val := by rw [es, List.length_replicate, ei1]
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b1 eb1 => ?_
  refine spec_bind (Pₘ := fun r => r.1.val.length = b.val * b.val ∧ r.2.val.length = b.val * b.val ∧ (∀ a ∈ r.1.val, C.good a) ∧
    (∀ a ∈ r.2.val, C.good a) ∧ Forms b.val (fun m n => (r.1.val.map C.el).getD (m * b.val + n) 0 + gain (r.2.val.map C.el) b.val m n)
      (cross (p x.points).xs (p x.points).ys ((p x.points).near C.toChecks b.val))) ?_ ?_
  · rcases hc.cases ht with ⟨k1, k2⟩ | ⟨k1, k2, -, k3, w⟩ | ⟨k1, k2, -, k3, w, k4⟩
    · simp only [eb1, k2, List.isEmpty_nil, if_true, alloc.vec.Vec.is_empty, k1, bind_tc_ok, spec_ok]
      refine ⟨lp, ls, ap.1, asm.1, (forms_self _ _).congr fun m _ n _ => ?_⟩
      rw [ap.2, asm.2, getD_zeros, gain_zeros, (e1 k2).1]
      simp [cross, leftLanes, k1]
    · have : c.groups.entries.val.isEmpty = false := by simpa using k1
      simp only [eb1, k2, List.isEmpty_nil, if_true, alloc.vec.Vec.is_empty, this, bind_tc_ok, Bool.false_eq_true, if_false]
      refine spec_bind (h.cross s x hP hs _ (hc.ready hg k1)) fun v hv => (spec_ok _).2 ?_
      have b8 : b.val = 8 := hb.trans k3
      refine ⟨by rw [b8]; exact hv.1, ls, hv.2.1, asm.1, ?_⟩
      rw [near, if_pos k2, (e1 k2).1, (e1 k2).2, b8, ← hc.grouped.1]
      exact hv.2.2.congr fun m hm n hn => by rw [asm.2, gain_zeros, add_zero]
    · have k5 : c.first.val ≠ [] := List.ne_nil_of_length_pos (by omega)
      have : c.first.val.isEmpty = false := by simpa using k5
      have b8 : b.val = 8 := hb.trans k3
      simp only [eb1, this, Bool.false_eq_true, if_false, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine spec_bind (h.second s x hP hs _ (hc.ready hg k1) k4 c.first.deref _ (by simpa using k2) (by simpa using gf)
        (by rw [b8] at ls; exact ls) asm.1) fun v hv => (spec_ok _).2 ?_
      refine ⟨lp, hv.1.trans ls, ap.1, hv.2.1, (forms_tri _ _).congr fun m hm n hn => ?_⟩
      have := gain_paired hv (b8 ▸ hm) (b8 ▸ hn)
      dsimp only
      rw [ap.2, getD_zeros, zero_add, near, if_neg k5, (e2 k5).1, (e2 k5).2, b8]
      refine this.trans ?_
      rw [show sums.slice.val.map C.el = _ from asm.2, gain_zeros, zero_add]; simp
  rintro ⟨p1, s1⟩ ⟨l1, l2, g1, g2, form⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  refine spec_bind (core.num.Usize.div_ceil_spec _ b (by omega)) fun far efar => ?_
  have efar : far.val = (p x.points).far b.val := by rw [efar, Parts.far, ex, List.length_map]; simp [upto]
  have : far.val ≤ c.x.val.length := by rw [efar, Parts.far, ex, List.length_map]; exact upto_le _ (by omega)
  have := hc.lengths.2.1
  refine spec_bind (h.pairs c.x.deref c.y.deref _ b far (by simpa using gx) (by simpa using gy) (by simpa using hc.lengths.1) (by omega) b8
    (by simp; omega) (by rw [efar, Parts.far, ex, List.length_map]; simp) l2 g2) fun s2 h2 => ?_
  refine spec_bind (gains_spec W h.whole b8 (sums := ⟨s2⟩) (are_self h2.2.1) (h2.1.trans l2) p1 (are_self g1) l1) fun p2 hp2 => ?_
  have form2 : Forms b.val (fun m n => (p2.val.map C.el).getD (m * b.val + n) 0) (both C.toChecks (p x.points) b.val) :=
    (form.add (forms_tri _ _)).congr fun m hm n hn => by
      rw [(hp2.2.2 m hm n hn).1 trivial]
      have := gain_paired h2 hm hn
      simp only [deref_val, ← ex, ← ey, efar] at this
      exact (congrArg _ this).trans (add_assoc ..).symm
  refine spec_bind (h.whole.wipe_vec _) fun _ _ => spec_bind (mul_ok W _ b (by simp; omega)) fun i4 e4 => ?_
  refine spec_bind (Usize.sub_spec (by simp at e4 ⊢; omega)) fun i5 _ => ?_
  refine spec_bind (diagonal_spec W h.whole b8 (are_self hp2.2.1) hp2.1 (by omega) _ rfl) fun o1 ho1 => ?_
  refine spec_bind (mul_ok W _ b (by simp; omega)) fun i6 e6 => spec_bind (Usize.sub_spec (by simp at e6 ⊢; omega)) fun i7 e7 => ?_
  refine spec_bind (further_spec W h.whole b8 (are_self hp2.2.1) hp2.1 (by omega) o1 ho1 (by simp; omega) _
    (fun a ha => by rw [Array.repeat_val] at ha; exact List.eq_of_mem_replicate ha ▸ zero.1) i7 (by simp at e6 e7; omega)) ?_
  rintro ⟨o2, inner⟩ ho2
  refine spec_bind (h.whole.wipe_vec _) fun _ _ => spec_bind (h.whole.wipe_array _) fun _ _ => (spec_ok _).2 ?_
  refine ⟨ho2.1, ho2.2.trans ?_⟩
  rw [Parts.values, show 2 * b.val - 2 = b.val - 1 + (b.val - 1) by omega, ← List.range'_append_1, List.map_append,
    show 1 + (b.val - 1) = b.val by omega]
  congr 1 <;> refine List.map_congr_left fun m hm => ?_
  · have hm : m < b.val := by have := List.mem_range'_1.1 hm; omega
    rw [part_node h.whole.nodes.1 _ (by omega) hm, ← form2.1 m hm]
  · rw [part_at, ← form2.2, formAt]

end Refine.SeedEngineFirm.Slots
