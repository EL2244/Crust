import Refine.SeedEngine.Proof.Check.ResiduesBase
/-! # The laws of whole values hold in F -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem many_split {t a b i l j} (e : manyBelowQ t (a + b) i = some (l, j)) :
    ∃ k, manyBelowQ t a i = some (l.take a, k) ∧ manyBelowQ t b k = some (l.drop a, j) := by
  induction a generalizing i l with
  | zero => exact ⟨i, rfl, by simpa using e⟩
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, manyBelowQ, Option.bind_eq_some_iff] at e
    obtain ⟨⟨x, k⟩, e1, e2⟩ := e
    obtain ⟨⟨l', j'⟩, e3, e4⟩ := Option.map_eq_some_iff.1 e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e4
    obtain ⟨m, h1, h2⟩ := ih e3
    exact ⟨m, by rw [manyBelowQ, e1, Option.bind_some, h1]; rfl, h2⟩
theorem drawsF {t a b i l j} (e : checkF.draw t (a + b) i = some (l, j)) :
    l.length = a + b ∧ ∃ k, checkF.draw t a i = some (l.take a, k) ∧ checkF.draw t b k = some (l.drop a, j) := by
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  rw [Nat.mul_add] at e1
  obtain ⟨k, h1, h2⟩ := many_split e1
  refine ⟨by simp, k, Option.map_eq_some_iff.2 ⟨_, h1, ?_⟩, Option.map_eq_some_iff.2 ⟨_, h2, ?_⟩⟩ <;> refine Prod.ext ?_ rfl
  · refine List.ext_getElem (by simp) fun c h h' => ?_
    have hc : c < a := by simpa using h
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.drop_take, List.take_take]
    rw [min_eq_left (by omega)]
  · refine List.ext_getElem (by simp) fun c h h' => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop, List.drop_drop, Nat.mul_add]
theorem fOf_group {r : fq.F} {v : List U32} {g : ℕ} (h : Grp r (v.map res) g) (hl : 11 * g + 11 ≤ v.length) :
    elF r = fOf (((nats v).drop (11 * g)).take 11) := by
  rw [h.el, fOf_eq, List.length_take, List.length_drop, nats_length, min_eq_left (by omega)]
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha
  have : 11 * g + a < v.length := by omega
  rw [res_getD, inF_res]
  simp [nats, List.getD_eq_getElem?_getD, this, ha]

theorem draw_manyF (W : Words64) {t i l j} (st : mldsa.keccak.Stream) (n : Usize) (out : alloc.vec.Vec fq.F) (hn : n.val < 2 ^ 40)
    (ho : out.val.length < 2 ^ 40) (g : Gives st t i) (e : checkF.draw t n.val i = some (l, j)) :
    fq.F.Insts.Seed_engineCheckWhole.draw_many st n out ⦃ st' r =>
      (∃ v, r.val = out.val ++ v ∧ Are (fun a : fq.F => Red a.val) elF v l) ∧ Gives st' t j ⦄ := by
  have := umax W
  have d := degree_val
  obtain ⟨⟨u, j'⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  unfold fq.F.Insts.Seed_engineCheckWhole.draw_many
  step as ⟨c, ec⟩
  rw [d] at ec
  refine spec_bind (fromElem_spec _ _ rfl c) fun z hz => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have lz : z.slice.val.length = 11 * n.val := by rw [show z.slice.val = z.val from rfl, hz]; simp [ec]
  refine spec_bind (SeedEngine.Proof.residues_spec st z.slice g (l := u) (j := j') (lz ▸ e1)) ?_
  rintro ⟨st', w⟩ ⟨hw, g'⟩
  obtain ⟨lu, ru, -⟩ := manyBelowQ_facts e1
  have lw : w.val.length = 11 * n.val := by rw [← nats_length, hw, lu]
  have rw' : Red w.val := fun x hx => ru _ (hw ▸ List.mem_map_of_mem hx)
  have key : fq.F.Insts.Seed_engineCheckWhole.draw_many_loop ⟨0#usize, n⟩ out ⟨w⟩ ⦃ r => ∃ v, r.val = out.val ++ v ∧
      Are (fun a : fq.F => Red a.val) elF v ((List.range n.val).map fun c => fOf ((u.drop (11 * c)).take 11)) ⦄ := by
    unfold fq.F.Insts.Seed_engineCheckWhole.draw_many_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec fq.F) => ∃ v, r.val = out.val ++ v ∧
      Are (fun a : fq.F => Red a.val) elF v ((List.range k).map fun c => fOf ((u.drop (11 * c)).take 11))) _ _ _ _ (by simp)
      ⟨[], by simp, are_nil⟩ ?_ ?_
    · rintro k it it' r hk e ⟨v, hv, ha⟩
      simp only [fq.F.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
      have dw : (alloc.vec.Vec.deref ⟨w⟩).val = w.val := deref_val _
      refine spec_bind (group_spec W _ k (dw ▸ rw') (by rw [dw]; omega) (by rw [dw]; omega)) fun f hf => ?_
      rw [dw] at hf
      have lv : v.length = k.val := by simpa using ha.length
      refine spec_bind (alloc.vec.Vec.push_spec r f (by rw [hv, List.length_append]; omega)) fun r' hr' => (spec_ok _).2 ⟨_, rfl, v ++ [f], ?_, ?_⟩
      · rw [hr', hv, List.append_assoc]
      · rw [List.range_succ, List.map_append]
        exact ha.push ⟨hf.1, hw ▸ fOf_group hf (by omega)⟩
    · rintro it it' r e h
      simp only [fq.F.Insts.Seed_engineCheckWhole.draw_many_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  exact spec_bind key fun r hr => (spec_ok _).2 ⟨hr, g'⟩

theorem elsF_getD (l : List fq.F) {j : ℕ} (h : j < l.length) : (l.map elF).getD j 0 = elF l[j]! := by
  simp [List.getD_eq_getElem?_getD, h]
/-- The wrapped forms of the first n weights. -/
theorem wraps (body : Span × Array fq.Wrapped 8#usize → Result (ControlFlow (Span × Array fq.Wrapped 8#usize) (Array fq.Wrapped 8#usize)))
    (w : Slice fq.F) (n : Usize) (c : Array fq.Wrapped 8#usize) (hw : RedF w.val) (h8 : n.val ≤ 8) (hn : n.val ≤ w.val.length)
    (hb : ∀ it x, body (it, x) = fq.F.Insts.Seed_engineCheckWhole.mix_loop0.body w it x) :
    loop body (⟨0#usize, n⟩, c) ⦃ r => ∀ m < n.val, IsWrapped r.val[m]! w.val[m]! ⦄ := by
  refine spec_mono (fill_loop _ (fun m x => IsWrapped x w.val[m]!) _ _ c (by simp) h8 ?_ ?_) fun r h m hm => h.1 m (by simp) hm
  · intro i it it' x _ hi e _ _
    simp only [hb, fq.F.Insts.Seed_engineCheckWhole.mix_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_at_spec w i (by omega)) fun f ef => spec_bind (wrapped_spec f (ef ▸ redF_get hw (by omega))) fun u hu => ?_
    refine spec_bind (Array.update_spec x i u (by simp; omega)) fun a ea => (spec_ok _).2 ⟨u, ef ▸ hu, by rw [ea]⟩
  · intro it it' x e
    simp [hb, fq.F.Insts.Seed_engineCheckWhole.mix_loop0.body, e]

theorem mixF (W : Words64) (v w : Slice fq.F) (size count : Usize) (hv : RedF v.val) (hw : RedF w.val) (h1 : 1 ≤ w.val.length)
    (h8 : w.val.length ≤ 8) (hc : count.val ≤ size.val) (hl : (w.val.length - 1) * size.val + count.val ≤ v.val.length) :
    fq.F.Insts.Seed_engineCheckWhole.mix v w size count ⦃ r =>
      Are (fun a : fq.F => Red a.val) elF r.val (mixed (v.val.map elF) (w.val.map elF) size.val count.val) ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckWhole.mix fq.F.Insts.Seed_engineCheckWhole.mix_loop0 fq.F.Insts.Seed_engineCheckWhole.mix_loop1
  have lw : w.len.val = w.val.length := by simp
  have := v.property
  refine spec_bind defaultWrapped_spec fun z _ => ?_
  refine spec_bind (wraps _ w w.len _ hw (by omega) (by omega) fun _ _ => rfl) fun c hcw => ?_
  refine index_loop _ (fun k (x : Slice fq.F) => Are (fun a : fq.F => Red a.val) elF x.val (mixed (v.val.map elF) (w.val.map elF) size.val k))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨hv, List.ext_getElem (by simp [mixed]) fun i _ _ => by simp [mixed]⟩
  · rintro i it it' x hi e hx
    have lx : x.val.length = v.val.length := by simpa [mixed] using hx.length
    have same : ∀ j, i.val ≤ j → (x.val.map elF).getD j 0 = (v.val.map elF).getD j 0 := fun j hj => by
      rw [hx.2]
      by_cases c : j < v.val.length
      · simp [mixed, List.getD_eq_getElem?_getD, c, Nat.not_lt.2 hj]
      · rw [getD_past (by simp [mixed]; omega), getD_past (by simp; omega)]
    simp only [fq.F.Insts.Seed_engineCheckWhole.mix_loop1.body, e, bind_tc_ok]
    refine spec_bind defaultSum_spec fun s hs => ?_
    have inner : fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0 ⟨0#usize, w.len⟩ x size c i s ⦃ r => IsSum r (8 * (11 * 2 ^ 47))
        (∑ m ∈ range w.val.length, (w.val.map elF).getD m 0 * (v.val.map elF).getD (m * size.val + i.val) 0) ⦄ := by
      unfold fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0
      refine index_loop _ (fun k t => IsSum t (k * (11 * 2 ^ 47))
        (∑ m ∈ range k, (w.val.map elF).getD m 0 * (v.val.map elF).getD (m * size.val + i.val) 0)) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
      · intro m it it' t hm e ht
        have hm : m.val < w.val.length := lw ▸ hm
        have : m.val * size.val ≤ (w.val.length - 1) * size.val := Nat.mul_le_mul_right _ (by omega)
        simp only [fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        have h2 : i2.val < x.val.length := by omega
        refine spec_bind (slice_at_spec x i2 h2) fun f ef => spec_bind (at_spec c m (by show _ < 8; omega)) fun u eu => ?_
        refine spec_bind (add_productF_spec t f u ht (ef ▸ redF_get hx.1 h2) (eu ▸ hcw m.val (lw ▸ hm)) (by omega)) fun r hr =>
          (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [sum_range_succ, Nat.succ_mul, ← same _ (by omega), ← e1, ← e2, elsF_getD _ h2, elsF_getD _ hm, mul_comm (elF _), ← ef]
        exact hr
      · intro it it' t e ht
        simp only [fq.F.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, lw ▸ ht.mono (by omega)⟩
    refine spec_bind inner fun t ht => spec_bind (reduceF_spec t ht) fun f hf => ?_
    have : 0 ≤ (w.val.length - 1) * size.val := Nat.zero_le _
    refine spec_bind (Slice.update_spec x i f (by show _ < x.val.length; omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := hx.set (c := f) hf i.val
    rw [ey, Slice.set_val_eq]
    convert this using 1
    refine List.ext_getElem (by simp [mixed]) fun j _ _ => ?_
    simp only [mixed, List.getElem_mapIdx, List.getElem_set, List.length_map]
    by_cases c : i.val = j
    · subst c; simp
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [fq.F.Insts.Seed_engineCheckWhole.mix_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩

theorem wholeF (W : Words64) : WholeLaws checkF (fun a => Red a.val) elF fq.F.Insts.Seed_engineCheckWhole where
  clone _ := rfl
  clone' _ := rfl
  zero := ⟨_, defaultF, isF_zero⟩
  plus := plusF_spec
  minus := minusF_spec
  times := timesF_spec
  draw st _ _ n out _ _ := draw_manyF W st n out
  draws _ _ _ _ _ _ := drawsF
  none _ _ := rfl
  nodes := ⟨nodes_F, Nat.cast_one⟩
  node m hm := by
    show fq.F.Insts.Seed_engineCheckWhole.node m ⦃ _ ⦄
    unfold fq.F.Insts.Seed_engineCheckWhole.node
    simp only [lift, bind_tc_ok]
    refine spec_mono (embedF_spec _ (small_cast hm).1) fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2, (small_cast hm).2, inF_nat]; rfl
  is_node := is_nodeF_spec
  basis n a hn ha := basisF_spec n a ha hn
  dot := dotF_spec
  of _ _ _ d v h t := spec_mono (dataF_spec d) fun r hr => by
    obtain ⟨e, g, l⟩ := IsVec.fsOf h
    rw [hr]; exact ⟨⟨g, e⟩, l t⟩
  wrap _ _ v h _ := (spec_ok _).2 ⟨rfl, rfl, h, rfl⟩
  mix := mixF W

end Refine.SeedEngine.Batch.Check.Proof
