import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.MovedBase
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.StreamKept
open Moulin MoulinMajority
open moulin_majority_full moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP

structure MadeIs (m : moulin_majority_full.key.Made) (o : OutputShares) : Prop where
  (tiedLen : m.tied.val.length = 4352) (tiedOk : ∀ x ∈ m.tied.val, FpOk x)
  (tied : ∀ k < 4352, valAt fpOf m.tied.val k = if k < 2816 then (o .key k).1 else (o .quotient (k - 2816)).1)
  (gmLen : m.gm.val.length = 128) (gmOk : ∀ x ∈ m.gm.val, FpOk x)
  (gm : ∀ k < 128, valAt fpOf m.gm.val k = (o .key (2816 + k)).1)
  (bitsLen : m.bits.val.length = 2) (bitsOk : ∀ x ∈ m.bits.val, FpOk x)
  (bits : ∀ k < 2, valAt fpOf m.bits.val k = (o .testBits k).1)
  (mbLen : m.mb.val.length = 21) (mbOk : ∀ x ∈ m.mb.val, FpOk x)
  (mb : ∀ k < 21, valAt fpOf m.mb.val k = (o .tieMask k).1)
  (omegaLen : m.omega.val.length = 12) (omegaOk : ∀ x ∈ m.omega.val, FpOk x)
  (omega : ∀ l < 12, valAt fpOf m.omega.val l = (o .seedCoin l).1)
  (mqLen : m.mq.val.length = 1301) (mqOk : ∀ x ∈ m.mq.val, FqOk x)
  (mq : ∀ k < 1301, valAt fqOf m.mq.val k = (o .tieMask k).2)

theorem kept_loop_spec (half gm : secret.Secret (alloc.vec.Vec field.Fp)) (count : Usize)
    (hc : count.val = half.val.length) (hg : gm.val.length + count.val ≤ Usize.max) :
    moulin_majority_full.key.Outputs.kept_loop ⟨0#usize, count⟩ half count gm ⦃ r =>
      r.val = gm.val ++ (List.range count.val).map fun i => half.val[count.val - 1 - i]! ⦄ := by
  unfold moulin_majority_full.key.Outputs.kept_loop
  refine Turns.span_loop _ (fun k (s : secret.Secret (alloc.vec.Vec field.Fp)) =>
    s.val = gm.val ++ (List.range k).map fun i => half.val[count.val - 1 - i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    unfold moulin_majority_full.key.Outputs.kept_loop.body
    simp only [e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨x, hx⟩
    step with svec_push_spec _ _ _ (by rw [hs]; simp; omega) as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', hs, List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil]
    congr 2
    have hb : count.val - 1 - i.val < half.val.length := by omega
    rw [hx, getElem!_pos half.val _ hb]
    simp only [hk, hj]
  · intro it it' s e hs
    unfold moulin_majority_full.key.Outputs.kept_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩

theorem slice_index_to_spec {T : Type} (r : core.ops.range.RangeTo Usize) (s : Slice T) (h : r.end.val ≤ s.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index r s ⦃ t => t.val = List.slice 0 r.end.val s.val ⦄ := by
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  rw [if_pos h]
  simp

theorem wide_spec : moved.WIDE ⦃ w => w.val = 1301 ⦄ := by
  unfold moved.WIDE
  step as ⟨w, hw⟩
  · simp [moved.BASE, moved.CHECKS]; scalar_tac
  · simp [hw, moved.BASE, moved.CHECKS]

theorem fps_ok {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l n f) : ∀ x ∈ l, FpOk x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := (h.2 i (h.1 ▸ hi)).1
  rwa [getElem!_pos l i hi] at this
theorem fps_val {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l n f) {k : ℕ} (hk : k < n) : valAt fpOf l k = f k := by
  have hk' : k < l.length := h.1 ▸ hk
  rw [valAt_getElem _ _ hk', ← (h.2 k hk).2, getElem!_pos l k hk']
  rfl
theorem valAt_slice {F : Type} {m : ℕ} (val : F → ZMod m) (l : List F) {n k : ℕ} (hk : k < n) (hn : n ≤ l.length) :
    valAt val (List.slice 0 n l) k = valAt val l k := by
  have e : List.slice 0 n l = l.take n := by simp [List.slice]
  rw [e, valAt_getElem _ _ (by simp; omega), valAt_getElem _ _ (by omega)]
  simp

theorem valAt_bang {F : Type} [Inhabited F] {m : ℕ} (val : F → ZMod m) (l : List F) {k : ℕ} (hk : k < l.length) :
    valAt val l k = val l[k]! := by
  rw [valAt_getElem _ _ hk, getElem!_pos l k hk]

theorem key_keep_spec (outs : moulin_majority_full.key.Outputs) (points : dealt.Points) (prog : program.Program)
    {tf hf bf : ℕ → Fp} (o : OutputShares)
    (ht : dealt.Points.unmasked points prog outs.tied ⦃ r => Fps r.val 4352 tf ⦄)
    (hh : dealt.Points.unmasked points prog outs.half ⦃ r => Fps r.val 128 hf ⦄)
    (hb : dealt.Points.unmasked points prog outs.bits ⦃ r => Fps r.val 2 bf ⦄)
    (hk : 33 ≤ points.kept.val.length) (hkok : ∀ x ∈ points.kept.val, FpOk x)
    (hq : 1301 ≤ points.kept_q.val.length) (hqok : ∀ x ∈ points.kept_q.val, FqOk x)
    (okey : ∀ k < 4352, (if k < 2816 then (o .key k).1 else (o .quotient (k - 2816)).1) = tf k)
    (ogm : ∀ k < 128, (o .key (2816 + k)).1 =
      Proof.intt (fun j : Fin 256 => hf (if j.val < 128 then j.val else 255 - j.val)) (.ofNat 256 k))
    (obits : ∀ k < 2, (o .testBits k).1 = bf k)
    (omb : ∀ k < 21, (o .tieMask k).1 = fpOf points.kept.val[k]!)
    (oom : ∀ l < 12, (o .seedCoin l).1 = fpOf points.kept.val[21 + l]!)
    (omq : ∀ k < 1301, (o .tieMask k).2 = fqOf points.kept_q.val[k]!) :
    outs.keep points prog ⦃ m => MadeIs m o ⦄ := by
  unfold moulin_majority_full.key.Outputs.keep moulin_majority_full.key.Outputs.kept
  obtain ⟨tied, e1, htd⟩ := spec_imp_exists ht
  obtain ⟨half, e2, hhf⟩ := spec_imp_exists hh
  obtain ⟨bits, e3, hbt⟩ := spec_imp_exists hb
  simp only [e1, e2, e3, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new]
  have hlen : half.val.length = 128 := hhf.1
  have hcp : ∀ x, field.Fp.Insts.ZeroizeDefaultIsZeroes.coremarkerCopyInst.cloneInst.clone x = ok x := fun _ => rfl
  step as ⟨i, hi⟩
  refine spec_bind (keySecret_extend_spec _ hcp _ _ (by simp [alloc.vec.Vec.with_capacity])) fun gm1 hg1 => ?_
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref] at hg1
  have hl' : (alloc.vec.Vec.len half).val = 128 := by simp [hlen]
  refine spec_bind (kept_loop_spec half gm1 _ (by simp) (by simp [hg1, hlen]; scalar_tac)) fun gm2 hg2 => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  have hF : Fps gm2.slice.val 256 (fun k => hf (if k < 128 then k else 255 - k)) := by
    have e : gm2.slice.val = half.val ++ (List.range 128).map (fun i => half.val[127 - i]!) := by
      show gm2.val = _
      rw [hg2, hg1, hl']
      simp [alloc.vec.Vec.new]
    refine ⟨by rw [e]; simp [hlen], fun i hi => ?_⟩
    rw [e]
    dsimp only
    by_cases c : i < 128
    · rw [getElem!_pos _ i (by simp [hlen]; omega), List.getElem_append_left (by omega), if_pos c]
      have := hhf.2 i c
      rwa [getElem!_pos _ i (by omega)] at this
    · rw [getElem!_pos _ i (by simp [hlen]; omega), List.getElem_append_right (by omega), if_neg c]
      simp only [List.getElem_map, List.getElem_range, hlen]
      have := hhf.2 (255 - i) (by omega)
      rwa [show 127 - (i - 128) = 255 - i by omega]
  step with Circ.inverse_spec _ _ hF as ⟨s2, hs2⟩
  have gram : (moulin_majority_full.key.GRAM).val = 128 := by simp [moulin_majority_full.key.GRAM]
  have checks : (moved.CHECKS).val = 21 := by simp [moved.CHECKS]
  have omega' : (moved.OMEGA).val = 12 := by simp [moved.OMEGA]
  have s2l : s2.val.length = 256 := hs2.1
  step as ⟨s3, hs3⟩
  · simp only [moulin_majority_full.key.GRAM]
    show 128 ≤ s2.val.length
    omega
  have cp : ∀ x, field.Fp.Insts.Moulin_majority_fullFieldScalar.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x =
    ok x := fun _ => rfl
  have cq : ∀ x, field.Fq.Insts.Moulin_majority_fullFieldScalar.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x =
    ok x := fun _ => rfl
  step with copied_spec field.Fp.Insts.Moulin_majority_fullFieldScalar cp s3 as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  step with copied_spec field.Fp.Insts.Moulin_majority_fullFieldScalar cp s5 as ⟨s6, hs6⟩
  step as ⟨s7, hs7⟩
  step with slice_index_to_spec _ _ (by
    show (moved.OMEGA).val ≤ s7.val.length
    rw [omega', hs7, List.length_drop, checks]; omega) as ⟨s8, hs8⟩
  step with copied_spec field.Fp.Insts.Moulin_majority_fullFieldScalar cp s8 as ⟨s9, hs9⟩
  step with wide_spec as ⟨w, hw⟩
  step as ⟨s10, hs10⟩
  step with copied_spec field.Fq.Insts.Moulin_majority_fullFieldScalar cq s10 as ⟨s11, hs11⟩
  have kl : (points.kept.val).length ≥ 33 := hk
  have sl : ∀ {n : ℕ} (l : List U64), (List.slice 0 n l).length = min n l.length := by intro n l; simp [List.slice]
  have mem_slice : ∀ {n : ℕ} {x : U64} (l : List U64), x ∈ List.slice 0 n l → x ∈ l := by
    intro n x l h; simp [List.slice] at h; exact List.mem_of_mem_take h
  have mem_sliceq : ∀ {n : ℕ} {x : U32} (l : List U32), x ∈ List.slice 0 n l → x ∈ l := by
    intro n x l h; simp [List.slice] at h; exact List.mem_of_mem_take h
  have v2 : ({ slice := s2 } : alloc.vec.Vec U64).val = s2.val := rfl
  exact {
    tiedLen := htd.1
    tiedOk := fps_ok htd
    tied := fun k hk => (fps_val htd hk).trans (okey k hk).symm
    gmLen := by rw [hs4, hs3, gram, v2, sl, s2l]; rfl
    gmOk := fun x hx => fps_ok hs2 x (mem_slice _ (by rw [hs4, hs3, gram, v2] at hx; exact hx))
    gm := fun k hk => by
      rw [hs4, hs3, gram, v2, valAt_slice _ _ hk (by omega), fps_val hs2 (by omega), ogm k hk]
    bitsLen := hbt.1
    bitsOk := fps_ok hbt
    bits := fun k hk => (fps_val hbt hk).trans (obits k hk).symm
    mbLen := by rw [hs6, hs5, checks, sl]; omega
    mbOk := fun x hx => hkok x (mem_slice _ (by rw [hs6, hs5] at hx; exact hx))
    mb := fun k hk => by
      rw [hs6, hs5, checks, valAt_slice _ _ hk (by omega), valAt_bang _ _ (by omega), omb k hk]
    omegaLen := by rw [hs9, hs8, hs7, omega', checks, sl, List.length_drop]; omega
    omegaOk := fun x hx => hkok x (List.mem_of_mem_drop (mem_slice _ (by rw [hs9, hs8, hs7] at hx; exact hx)))
    omega := fun l hl => by
      rw [hs9, hs8, hs7, omega', checks, valAt_slice _ _ hl (by rw [List.length_drop]; omega),
        valAt_bang _ _ (by rw [List.length_drop]; omega), List.getElem!_drop, oom l hl]
    mqLen := by rw [hs11, hs10, hw]; simp [List.slice]; omega
    mqOk := fun x hx => hqok x (mem_sliceq _ (by rw [hs11, hs10] at hx; exact hx))
    mq := fun k hk => by
      rw [hs11, hs10, hw, valAt_slice _ _ hk (by omega), valAt_bang _ _ (by omega), omq k hk] }

end Refine.MoulinMajorityFull
