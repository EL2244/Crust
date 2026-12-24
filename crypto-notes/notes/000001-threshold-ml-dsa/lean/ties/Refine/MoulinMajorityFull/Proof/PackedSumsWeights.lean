import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem ow_table_spec (L : Laws I m) (width : Usize) (pts : alloc.vec.Vec F) (hp : Goods L pts.val) :
    packed.sums.Layout.output_weights_loop0 I { start := 0#usize, «end» := alloc.vec.Vec.len pts } width pts
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) (alloc.vec.Vec.len pts)) ⦃ tb =>
      (∀ v ∈ tb.val, Goods L v.val) ∧ tb.val.map (fun v => v.val.map L.val) = (pts.val.map L.val).map (fun x => powL x width.val) ⦄ := by
  unfold packed.sums.Layout.output_weights_loop0
  refine span_loop _ (fun p (tb : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ v ∈ tb.val, Goods L v.val) ∧
    tb.val.map (fun v => v.val.map L.val) = ((pts.val.take p).map L.val).map (fun x => powL x width.val)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro i it it' tb hi en I0
    simp only [packed.sums.Layout.output_weights_loop0.body, en, bind_tc_ok]
    have hl : i.val < pts.val.length := by simpa using hi
    step as ⟨x, hx⟩
    have hgx : L.good x := hp x (by rw [hx]; exact List.getElem_mem hl)
    step with points_powers_spec L x hgx width as ⟨pw, hpw1, hpw2⟩
    step as ⟨tb', htb'⟩
    · have e := congrArg List.length I0.2; simp at e
      have := pts.property; scalar_tac
    refine ⟨_, rfl, ?_, ?_⟩
    · intro v hv; rw [htb', List.mem_append] at hv
      rcases hv with hv | hv
      · exact I0.1 v hv
      · simp at hv; exact hv ▸ hpw1
    · rw [htb', List.map_append, I0.2, List.take_add_one, List.getElem?_eq_getElem hl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hpw2, hx]
  · intro it it' tb en I0
    simp only [packed.sums.Layout.output_weights_loop0.body, en, bind_tc_ok]
    have e : pts.val.take (alloc.vec.Vec.len pts).val = pts.val := List.take_of_length_le (by simp)
    exact (spec_ok _).2 ⟨_, rfl, I0.1, by rw [I0.2, e]⟩

theorem ow_row_spec (L : Laws I m) (width : Usize) (pts : alloc.vec.Vec F) (tb : alloc.vec.Vec (alloc.vec.Vec F))
    (hg : ∀ v ∈ tb.val, Goods L v.val)
    (ht : tb.val.map (fun v => v.val.map L.val) = (pts.val.map L.val).map (fun x => powL x width.val)) (r : Usize) (hr : r.val < width.val) :
    packed.sums.Layout.output_weights_loop1_loop0 { start := 0#usize, «end» := alloc.vec.Vec.len pts } tb r
      (alloc.vec.Vec.with_capacity F (alloc.vec.Vec.len pts)) ⦃ row =>
      Goods L row.val ∧ row.val.map L.val = (pts.val.map L.val).map (· ^ r.val) ⦄ := by
  have htl : tb.val.length = pts.val.length := by have := congrArg List.length ht; simpa using this
  unfold packed.sums.Layout.output_weights_loop1_loop0
  refine span_loop _ (fun p (row : alloc.vec.Vec F) => row.val.length = p ∧ Goods L row.val ∧
    row.val.map L.val = ((pts.val.take p).map L.val).map (· ^ r.val)) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [Goods, alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro i it it' row hi en I0
    simp only [packed.sums.Layout.output_weights_loop1_loop0.body, en, bind_tc_ok]
    have hl : i.val < pts.val.length := by simpa using hi
    have hlt : i.val < tb.val.length := by omega
    have hrow := congrArg (·[i.val]?) ht
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at hrow
    have hvl : r.val < (tb.val[i.val]).val.length := by
      have := congrArg List.length hrow; simp [powL] at this; omega
    step as ⟨v, hv⟩
    subst hv
    step as ⟨x, hx⟩
    have hgx : L.good x := hg _ (List.getElem_mem hlt) x (by rw [hx]; exact List.getElem_mem _)
    have hxv : L.val x = L.val pts.val[i.val] ^ r.val := by
      have := congrArg (·[r.val]?) hrow
      simp only [List.getElem?_map, powL, List.getElem?_range hr, Option.map_some] at this
      rw [hx]
      rw [List.getElem?_eq_getElem (by simpa using hvl)] at this
      simpa using this
    step as ⟨row', hrow'⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp [hrow', I0.1]
    · intro y hy; rw [hrow', List.mem_append] at hy
      rcases hy with hy | hy
      · exact I0.2.1 y hy
      · simp at hy; exact hy ▸ hgx
    · rw [hrow', List.map_append, I0.2.2, List.take_add_one, List.getElem?_eq_getElem hl]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hxv]
  · intro it it' row en I0
    simp only [packed.sums.Layout.output_weights_loop1_loop0.body, en, bind_tc_ok]
    have e : pts.val.take (alloc.vec.Vec.len pts).val = pts.val := List.take_of_length_le (by simp)
    exact (spec_ok _).2 ⟨_, rfl, I0.2.1, by rw [I0.2.2, e]⟩

theorem ow_rows_spec (L : Laws I m) (width : Usize) (pts : alloc.vec.Vec F) (tb : alloc.vec.Vec (alloc.vec.Vec F))
    (hg : ∀ v ∈ tb.val, Goods L v.val)
    (ht : tb.val.map (fun v => v.val.map L.val) = (pts.val.map L.val).map (fun x => powL x width.val)) :
    packed.sums.Layout.output_weights_loop1 { start := 0#usize, «end» := width } pts tb
      (alloc.vec.Vec.with_capacity (alloc.vec.Vec F) width) ⦃ w =>
      (∀ v ∈ w.val, Goods L v.val) ∧
      w.val.map (fun v => v.val.map L.val) = (List.range width.val).map (fun r => (pts.val.map L.val).map (· ^ r)) ⦄ := by
  unfold packed.sums.Layout.output_weights_loop1
  refine span_loop _ (fun p (w : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ v ∈ w.val, Goods L v.val) ∧
    w.val.map (fun v => v.val.map L.val) = (List.range p).map (fun r => (pts.val.map L.val).map (· ^ r))) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · intro r it it' w hr en I0
    simp only [packed.sums.Layout.output_weights_loop1.body, en, bind_tc_ok]
    step with ow_row_spec L width pts tb hg ht r hr as ⟨row, hrow1, hrow2⟩
    step as ⟨w', hw'⟩
    · have e := congrArg List.length I0.2; simp at e
      have := pkUsizeBig; scalar_tac
    refine ⟨_, rfl, ?_, ?_⟩
    · intro v hv; rw [hw', List.mem_append] at hv
      rcases hv with hv | hv
      · exact I0.1 v hv
      · simp at hv; exact hv ▸ hrow1
    · rw [hw', List.map_append, I0.2, List.range_succ, List.map_append]
      simp [hrow2]
  · intro it it' w en I0
    simp only [packed.sums.Layout.output_weights_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩

theorem layout_output_weights_proof {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ} (L : Laws I m)
    (h : SumsIs lay ds ss dg wd ct) :
    lay.output_weights I ⦃ w => w.val.length = wd ∧ ∀ r (hr : r < w.val.length), (∀ x ∈ (w.val[r]).val, L.good x) ∧
      (w.val[r]).val.map L.val = ds.map (fun x => (x : ZMod m) ^ r) ⦄ := by
  unfold packed.sums.Layout.output_weights
  step with points_numbers_spec L (alloc.vec.Vec.deref lay.dealers) as ⟨pts, hp1, hp2⟩
  step with ow_table_spec L lay.width pts hp1 as ⟨tb, htb1, htb2⟩
  step with ow_rows_spec L lay.width pts tb htb1 htb2 as ⟨w, hw1, hw2⟩
  have hpv : pts.val.map L.val = ds.map (fun x : ℕ => (x : ZMod m)) := by
    rw [hp2, Check.deref_val, h.dealers]; rfl
  have hlen : w.val.length = wd := by
    have := congrArg List.length hw2; simp at this; rw [this, h.width]
  refine ⟨hlen, fun r hr => ⟨hw1 _ (List.getElem_mem hr), ?_⟩⟩
  have := congrArg (·[r]?) hw2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_range (show r < lay.width.val by rw [h.width, ← hlen]; exact hr),
    Option.map_some, Option.some.injEq] at this
  rw [this, hpv, List.map_map]
  clear this hw2 hw1 hpv hlen hr htb2 htb1 hp2 hp1 h
  induction ds with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [ih]; rfl
end Refine.MoulinMajorityFull.Packed
