import Refine.MoulinUnaided.Proof.OpenV
/-! # src/online.rs: the coordinator's last step -/
set_option maxRecDepth 20000
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset Second

/-- The centred value of a residue mod q, as the code forms it. -/
theorem centre_val (x : Fq) : x.valMinAbs = if 4190208 < x.val then (x.val : ℤ) - 8380417 else x.val := by
  rw [ZMod.valMinAbs_def_pos]
  split_ifs with h h' h'
  · exact absurd h (by change ¬ x.val ≤ 4190208; omega)
  · rfl
  · rfl
  · exact absurd h (by change ¬¬ x.val ≤ 4190208; omega)
theorem signed_val {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.hcast .I64 x).val = x.val := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I64 x (by scalar_tac))
  exact Result.ok_injective e ▸ hy

theorem response_loop {r : online.Responder} {y : Vec 5 Fq} {y' : Vec 6 Fq} (hr : Below q r.public.val (Fin.append y y'))
    {sums : Array U64 1280#usize} {Z : Vec 5 Fp} (hZ : Below P sums.val Z) {o : alloc.vec.Vec I64} {v : Vec 5 Fq}
    (ho : IntsAre o.val (centred v)) (z : alloc.vec.Vec I64) (hz : z.val = []) :
    online.assemble_loop0 ⟨0#usize, 1280#usize⟩ r sums o z ⦃ s => IntsAre s.val (centred (reduce Z + y + v)) ⦄ := by
  unfold online.assemble_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec I64) => Upto (fun (w : I64) (a : ℤ) => w.val = a) k s.val
    (centred (reduce Z + y + v))) _ _ _ _ (by decide) (hz ▸ Upto.nil) ?_ ?_
  · intro i it it' s hi e hs
    have hi' : i.val < 5 * 256 := hi
    have big := usize_big
    have len := hs.1
    simp only [online.assemble_loop0.body, e, bind_tc_ok, fp_value, fq_value]
    refine spec_bind (hZ.upto.array_index hi') fun f hf => ?_
    refine spec_bind (fq_reduce f) fun f1 hf1 => ?_
    refine spec_bind (ho.upto.vec_index hi') fun i2 hi2 => ?_
    refine spec_bind (fq_from_i64 i2) fun f2 hf2 => ?_
    refine spec_bind (fq_add hf1 hf2) fun f3 hf3 => ?_
    refine spec_bind (hr.upto.vec_index (i := i) (by omega)) fun f4 hf4 => ?_
    refine spec_bind (fq_add hf3 hf4) fun f5 hf5 => ?_
    replace hf5 : Word f5 ((reduce Z + y + v) ⟨i, hi'⟩) := hf5.congr (by
      rw [hf, hi2, centred, ZMod.coe_valMinAbs, Pi.add_apply, Pi.add_apply, reduce, add_right_comm]
      exact congrArg₂ _ (congrArg₂ _ rfl (Fin.append_left y y' ⟨i, hi'⟩)) rfl)
    have lt : f5.val < 8380417 := hf5.lt
    have hq : moulin_core.field.Q.val = 8380417 := by unfold moulin_core.field.Q; rfl
    step as ⟨i3, hi3⟩
    split
    · step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have e4 : i4.val = f5.val := by rw [hi4, signed_val _ (by omega)]
      have e5 : i5.val = 8380417 := by rw [hi5, signed_val _ (by omega), hq]; rfl
      step as ⟨i6, hi6⟩
      step as ⟨s', hs'⟩
      refine ⟨s', rfl, ?_⟩
      rw [hs']
      refine hs.push hi' ?_
      rw [centred, centre_val, ← hf5, if_pos (by scalar_tac), hi6, e4, e5]
    · step as ⟨i4, hi4⟩
      have e4 : i4.val = f5.val := by rw [hi4, signed_val _ (by omega)]
      step as ⟨s', hs'⟩
      refine ⟨s', rfl, ?_⟩
      rw [hs']
      refine hs.push hi' ?_
      rw [centred, centre_val, ← hf5, if_neg (by scalar_tac), e4]
  · intro it it' s e hs
    simp only [online.assemble_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, intsAre_iff.2 hs⟩

theorem high_loop {p : moulin_core.pick.Pick} {v : Vec 6 (ZMod 16)} (hp : Below 16 p.w1.val v) (w : alloc.vec.Vec I64)
    (hw : w.val = []) : online.assemble_loop1 ⟨0#usize, 1536#usize⟩ p w ⦃ s =>
      s.1 = p ∧ IntsAre s.2.val fun i => (v i).val ⦄ := by
  unfold online.assemble_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec I64) => Upto (fun (w : I64) (a : ℤ) => w.val = a) k s.val
    fun i => ((v i).val : ℤ)) _ _ _ _ (by decide) (hw ▸ Upto.nil) ?_ ?_
  · intro i it it' s hi e hs
    have hi' : i.val < 6 * 256 := hi
    have big := usize_big
    have len := hs.1
    simp only [online.assemble_loop1.body, e, bind_tc_ok]
    refine spec_bind (hp.upto.vec_index hi') fun i1 hi1 => ?_
    step as ⟨i2, hi2⟩
    step as ⟨s', hs'⟩
    refine ⟨s', rfl, ?_⟩
    rw [hs']
    refine hs.push hi' ?_
    rw [← hi1, hi2, signed_val _ (by scalar_tac)]
  · intro it it' s e hs
    simp only [online.assemble_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨(p, s), rfl, rfl, intsAre_iff.2 hs⟩

variable [X : Ext]
theorem assembles : Assemble := by
  intro H hH c msg W p s key mu sums Z hs hk hmu hZ
  obtain ⟨y', hpub, -⟩ := hs.last.pub
  obtain ⟨off, w1, ct, -, -⟩ := hs.pick.holds
  unfold online.assemble
  simp only [len_l, len_k, bind_tc_ok]
  refine spec_bind (offset_spec off) fun o ho => ?_
  refine spec_bind (response_loop hpub hZ ho _ rfl) fun z hz => ?_
  refine spec_bind (high_loop w1 _ rfl) ?_
  rintro ⟨_, w⟩ ⟨rfl, hw⟩
  refine spec_mono (signature_spec hH hk hmu s.pick.ctilde (z := z.deref) (w1 := w.deref)
    (by simpa using hz) (by simpa using hw)) ?_
  rintro r ⟨good, h1, h2⟩
  rw [ct, ← (pick_some hs.pick.gives).2] at h1 h2
  refine ⟨_, h1.bind (.pure _), h2.trans ?_⟩
  split_ifs <;> rfl
end Refine.MoulinUnaided
