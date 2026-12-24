import Refine.SeedEngine.Proof.CheckShort.Base
/-! # Draws and the fold of whole values -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Short
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem draw_manyP (W : Words64) {t i l j} (st : mldsa.keccak.Stream) (n : Usize) (out : alloc.vec.Vec fp.P) (hn : n.val < 2 ^ 40)
    (ho : out.val.length < 2 ^ 40) (g : Gives st t i) (e : manyBelowP t (26 * n.val) i = some (l, j)) :
    fp.P.Insts.Seed_engineCheckWhole.draw_many st n out ⦃ st' r =>
      (∃ v, r.val = out.val ++ v ∧ ArePs v (pList n.val l)) ∧ Gives st' t j ⦄ := by
  have := umax W
  have d := degP
  unfold fp.P.Insts.Seed_engineCheckWhole.draw_many
  step as ⟨c, ec⟩
  rw [d] at ec
  refine spec_bind (fromElem_spec _ _ rfl c) fun z hz => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have lz : z.slice.val.length = 26 * n.val := by rw [show z.slice.val = z.val from rfl, hz]; simp [ec]
  refine spec_bind (fp.residues_spec st z.slice g (l := l) (j := j) (lz ▸ e)) ?_
  rintro ⟨st', w⟩ ⟨hw, g'⟩
  obtain ⟨lu, ru, -⟩ := manyBelowP_facts e
  have lw : w.val.length = 26 * n.val := by rw [← nats_length, hw, lu]
  have rw' : RedS w.val := fun x hx => ru _ (hw ▸ List.mem_map_of_mem hx)
  have dw : (alloc.vec.Vec.deref ⟨w⟩).val = w.val := deref_val _
  refine spec_bind (fp.elements_spec _ (dw ▸ rw')) fun v ⟨h1, h2⟩ => ?_
  rw [dw, lw, hw, Nat.mul_div_cancel_left _ (by omega)] at h2
  have lv : v.val.length = n.val := by simpa [elsP, pList] using congrArg List.length h2
  refine spec_bind (extend_spec' _ (fun _ => rfl) out _ (by rw [deref_val]; omega)) fun r hr => (spec_ok _).2 ⟨⟨v.val, ?_, h1, h2⟩, g'⟩
  rw [hr, deref_val]

theorem mixP (v w : Slice fp.P) (size count : Usize) (hv : RedPs v.val) (hw : RedPs w.val) (h1 : 1 ≤ w.val.length)
    (h8 : w.val.length ≤ 8) (hl : (w.val.length - 1) * size.val + count.val ≤ v.val.length) :
    fp.P.Insts.Seed_engineCheckWhole.mix v w size count ⦃ r => Are fine elP r.val (mixed (elsP v.val) (elsP w.val) size.val count.val) ⦄ := by
  unfold fp.P.Insts.Seed_engineCheckWhole.mix fp.P.Insts.Seed_engineCheckWhole.mix_loop0 fp.P.Insts.Seed_engineCheckWhole.mix_loop1
  have lw : w.len.val = w.val.length := by simp
  have := v.property
  refine spec_bind fp.Padded.default_spec fun z _ => ?_
  refine spec_bind (fill_loop _ (fun m x => IsPadded x w.val[m]!) _ _ _ (by simp) (by show _ ≤ 8; omega) ?_ ?_) fun c hcw => ?_
  · intro i it it' x _ hi e _ _
    simp only [fp.P.Insts.Seed_engineCheckWhole.mix_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at_spec w i (by omega)) fun f ef => spec_bind (fp.P.padded_spec f (ef ▸ redPs_get hw (by omega))) fun u hu => ?_
    refine spec_bind (Array.update_spec x i u (by simp; omega)) fun a ea => (spec_ok _).2 ⟨u, ef ▸ hu, by rw [ea]⟩
  · intro it it' x e
    simp [fp.P.Insts.Seed_engineCheckWhole.mix_loop0.body, e]
  refine index_loop _ (fun k (x : Slice fp.P) => Are fine elP x.val (mixed (elsP v.val) (elsP w.val) size.val k))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨hv, List.ext_getElem (by simp [mixed, elsP]) fun i _ _ => by simp [mixed, elsP]⟩
  · rintro i it it' x hi e hx
    have lx : x.val.length = v.val.length := by simpa [mixed, elsP] using hx.length
    have same : ∀ j, i.val ≤ j → (elsP x.val).getD j 0 = (elsP v.val).getD j 0 := fun j hj => by
      rw [show elsP x.val = _ from hx.2]
      by_cases c : j < v.val.length
      · simp [mixed, elsP, List.getD_eq_getElem?_getD, c, Nat.not_lt.2 hj]
      · rw [getD_past (by simp [mixed, elsP]; omega), getD_past (by simp [elsP]; omega)]
    simp only [fp.P.Insts.Seed_engineCheckWhole.mix_loop1.body, e, bind_tc_ok]
    refine spec_bind fp.Sum.default_spec fun s hs => ?_
    have inner : fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0 ⟨0#usize, w.len⟩ x size c i s ⦃ r => IsSumP r (8 * (26 * 2 ^ 20))
        (∑ m ∈ range w.val.length, (elsP w.val).getD m 0 * (elsP v.val).getD (m * size.val + i.val) 0) ⦄ := by
      unfold fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0
      refine index_loop _ (fun k t => IsSumP t (k * (26 * 2 ^ 20))
        (∑ m ∈ range k, (elsP w.val).getD m 0 * (elsP v.val).getD (m * size.val + i.val) 0)) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
      · intro m it it' t hm e ht
        have hm : m.val < w.val.length := lw ▸ hm
        have : m.val * size.val ≤ (w.val.length - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
        simp only [fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        have h2 : i2.val < x.val.length := by omega
        refine spec_bind (slice_at_spec x i2 h2) fun f ef => spec_bind (at_spec c m (by show _ < 8; omega)) fun u eu => ?_
        refine spec_bind (fp.Sum.add_product_spec t f u ht (ef ▸ redPs_get hx.1 h2) (eu ▸ hcw.1 m.val (by simp) (lw ▸ hm)) (by omega))
          fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [sum_range_succ, Nat.succ_mul, ← same _ (by omega), ← e1, ← e2, elsP_getD _ h2, elsP_getD _ hm, mul_comm (elP _), ← ef]
        exact hr
      · intro it it' t e ht
        simp only [fp.P.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, lw ▸ ht.mono (by omega)⟩
    refine spec_bind inner fun t ht => spec_bind (fp.Sum.reduce_spec t ht) fun f hf => ?_
    have : 0 ≤ (w.val.length - 1) * size.val := Nat.zero_le _
    refine spec_bind (Slice.update_spec x i f (by show _ < x.val.length; omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := hx.set (c := f) hf i.val
    rw [ey, Slice.set_val_eq]
    convert this using 1
    refine List.ext_getElem (by simp [mixed]) fun j _ _ => ?_
    simp only [mixed, List.getElem_mapIdx, List.getElem_set, elsP, List.length_map]
    by_cases c : i.val = j
    · subst c; simp
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [fp.P.Insts.Seed_engineCheckWhole.mix_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

end Refine.SeedEngine.Batch.Check.Proof.Short
