import Refine.GlazeSamples.Proof.Wide.Split
import Refine.GlazeSamples.Proof.Wide.Bytes
/-! # The calls of wide.rs -/
noncomputable section
namespace Refine.GlazeSamples.Wide.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce)
open MoulinUnaided.Ring
open GlazeLasting (Q ZQ IsZ Q_eq)

theorem bits_spec (x : Result U32) {c} (h : x ⦃ r => r.val = c ⦄) (hc : c ≤ 176) : (do let i ← x; 176#u32 - i) ⦃ r => r.val = 176 - c ⦄ := by
  refine spec_bind h fun i hi => ?_
  step; simp_all
theorem read_p {a : List U64} {u : List (ZMod onP.p)} (h : List.Forall₂ IsP a u) : (∀ x ∈ a, Refine.Moulin.FpOk x) ∧ a.map Refine.Moulin.fpOf = u := by
  induction h with
  | nil => simp
  | cons h _ ih => exact ⟨List.forall_mem_cons.2 ⟨(MoulinUnaided.Word.okp h).1, ih.1⟩, by rw [List.map_cons, ih.2, (MoulinUnaided.Word.okp h).2]⟩

variable [A : GlazeLasting.Arith.Laws]
theorem on_p : Modulus.Laws modP onP IsP := by
  have cut : modP.CUT ⦃ r => r.val = 117 ⦄ := (spec_ok _).2 (by simp [global_simps])
  refine ⟨.inl rfl, cut, bits_spec _ cut (by decide), ?_, fun _ => rfl, (spec_ok _).2 rfl, fp_add, fp_sub, fp_mul, fun h => cell_p ▸ lifted_p h, split_p, fun x hx => ?_,
    fun a b ha hb e l => ?_, fun x out hx h => fp_pack_spec x out hx h⟩
  · show moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CELL ⦃ _ ⦄
    unfold moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.CELL; rw [cell_p]; exact A.modulus
  · show moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.small x ⦃ _ ⦄
    unfold moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.small
    simp only [lift, bind_tc_ok]
    refine spec_bind p_spec fun p hp => spec_mono (fp_reduce _) fun r hr => ?_
    have h := hcast64 x; rw [abs_lt] at hx
    have e : ((core.num.U64.wrapping_add (IScalar.hcast .U64 x) p).val : ℤ) = x.val + 16476570255361 := by
      rw [core.num.U64.wrapping_add_val_eq, Refine.Moulin.size64, hp]; omega
    rw [← Int.cast_natCast, e, Int.cast_add, show ((16476570255361 : ℤ) : Moulin.Fp) = 0 by decide +kernel, add_zero] at hr
    exact hr
  · refine spec_mono (Refine.Moulin.fp_dot_spec a b (read_p ha).1 (read_p hb).1 (by simp at e l; omega)) fun r hr => MoulinUnaided.Word.ofp ⟨hr.1, ?_⟩
    rw [hr.2, Refine.Moulin.dotOf, (read_p ha).2, (read_p hb).2, show min a.val.length b.val.length = a.length by simp at e; simp [e]]
theorem on_q : Modulus.Laws modQ onQ IsZ := by
  have cut : modQ.CUT ⦃ r => r.val = 28 ⦄ := (spec_ok _).2 (by simp [global_simps])
  refine ⟨.inr rfl, cut, bits_spec _ cut (by decide), ?_, fun _ => rfl, ?_, A.add, A.sub, A.mul, fun {x u} h => ?_, split_q, fun x _ => A.from_i64 x,
    fun a b ha hb e l => ?_, fun x out hx h => ?_⟩
  · show glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CELL ⦃ _ ⦄
    unfold glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.CELL
    refine spec_bind p_spec fun p hp => (spec_ok _).2 ?_
    rw [cell_q, big_three, hp]; simp [P_eq]
  · show glaze_lasting.zq.Zq.Insts.CoreDefaultDefault.default ⦃ _ ⦄
    unfold glaze_lasting.zq.Zq.Insts.CoreDefaultDefault.default
    simp [core.default.DefaultArray.default, IsZ, GlazeLasting.limbs]
    exact ⟨by decide, rfl⟩
  · show glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.lifted x ⦃ _ ⦄
    unfold glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.lifted
    have lt : (u : ZQ).val < 5444517870735015415413993718908291373057 := (GlazeLasting.val_lt u).trans_eq Q_eq
    refine spec_bind (A.value h) fun v hv => spec_bind p_spec fun p hp => spec_mono (mul_u64_spec _ _) fun r hr => ?_
    rw [hr, hv, hp, cell_q, wrap_eq (by rw [abs_lt]; omega), mul_comm]
  · refine spec_mono (A.dot a b ha hb e.le l) fun r hr => hr.congr (sum_congr rfl fun i _ => ?_)
    simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  · show glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.pack x out ⦃ _ ⦄
    unfold glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.pack
    refine spec_bind (A.size x.len (by simp at h ⊢; omega)) fun n hn => spec_bind (reserve_spec _ _ _ (by simp at h hn ⊢; omega)) fun o ho => ?_
    subst ho; exact A.pack x _ hx h

end Refine.GlazeSamples.Wide.Own
open Refine.GlazeSamples.Wide.Own in
theorem Refine.GlazeSamples.Wide.claim : Refine.GlazeSamples.Wide.Claim :=
  ⟨fun _ _ _ => ⟨q2_spec, reduce_spec, reduce_long_spec, times_spec, number_spec, fill_spec q2_spec, pack_spec, unpack_spec q2_spec, on_p, on_q⟩, returns⟩
