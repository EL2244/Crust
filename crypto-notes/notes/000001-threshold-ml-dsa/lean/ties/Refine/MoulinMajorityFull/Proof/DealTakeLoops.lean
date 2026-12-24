import Refine.MoulinMajorityFull.Proof.DealAdd
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit X in
theorem deal_points_loop1_spec (L : Laws I m) (nodes : alloc.vec.Vec F) (hn : Goods L nodes.val) (width : Usize)
    (table0 : alloc.vec.Vec (alloc.vec.Vec F)) (h0 : table0.val = []) :
    engine.deal.Deal.points_loop1 I ⟨0#usize, alloc.vec.Vec.len nodes⟩ nodes width table0 ⦃ tb =>
      tb.val.length = nodes.val.length ∧ (∀ r ∈ tb.val, Goods L r.val) ∧
      tb.val.map (fun r => r.val.map L.val) = nodes.val.map fun n => powL (L.val n) width.val ⦄ := by
  unfold engine.deal.Deal.points_loop1
  refine span_loop _ (fun p (tb : alloc.vec.Vec (alloc.vec.Vec F)) => tb.val.length = p ∧ (∀ r ∈ tb.val, Goods L r.val) ∧
    tb.val.map (fun r => r.val.map L.val) = (nodes.val.take p).map fun n => powL (L.val n) width.val) _ _ _ _ (by simp)
    ⟨by simp [h0], by simp [h0], by simp [h0]⟩ ?_ ?_
  · intro i it it' tb hi en J
    simp only [engine.deal.Deal.points_loop1.body, en, bind_tc_ok]
    have hl : i.val < nodes.val.length := by simpa using hi
    step as ⟨t, ht⟩
    step with points_powers_spec L t (by rw [ht]; exact hn _ (List.getElem_mem hl)) width as ⟨v, hv1, hv2⟩
    step with alloc.vec.Vec.push_spec tb v (by have := J.1; scalar_tac) as ⟨tb', e⟩
    refine ⟨_, rfl, by simp [e, J.1], fun r hr => ?_, ?_⟩
    · rw [e, List.mem_append] at hr
      rcases hr with hr | hr
      · exact J.2.1 r hr
      · simp at hr; exact hr ▸ hv1
    · rw [e, List.map_append, J.2.2, List.take_add_one, List.map_append, List.getElem?_eq_getElem hl]
      simp [hv2, ht]
  · intro it it' tb en J
    simp only [engine.deal.Deal.points_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using J.1, J.2.1, by rw [J.2.2]; simp⟩

omit X [Fact m.Prime] in
theorem deal_points_loop2_loop0_spec (table : alloc.vec.Vec (alloc.vec.Vec F)) (r n : Usize) (row0 : alloc.vec.Vec F)
    (z : F) (h0 : row0.val = []) (hn : n.val ≤ table.val.length)
    (hr : ∀ v ∈ table.val, r.val < v.val.length) :
    engine.deal.Deal.points_loop2_loop0 ⟨0#usize, n⟩ table r row0 ⦃ row =>
      row.val = (table.val.take n.val).map fun v => v.val.getD r.val z ⦄ := by
  unfold engine.deal.Deal.points_loop2_loop0
  refine span_loop _ (fun p (row : alloc.vec.Vec F) => row.val = (table.val.take p).map fun v => v.val.getD r.val z)
    _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · intro i it it' row hi en J
    simp only [engine.deal.Deal.points_loop2_loop0.body, en, bind_tc_ok]
    have hl : i.val < table.val.length := by omega
    step as ⟨v, hv⟩
    have hrl : r.val < v.val.length := by rw [hv]; exact hr _ (List.getElem_mem hl)
    step as ⟨t, ht⟩
    have hlen : row.val.length < Usize.max := by
      rw [J, List.length_map, List.length_take]; scalar_tac
    step with alloc.vec.Vec.push_spec row t hlen as ⟨row', e⟩
    refine ⟨_, rfl, ?_⟩
    rw [e, J, List.take_add_one, List.map_append, List.getElem?_eq_getElem hl]
    subst hv
    simp [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl]
  · intro it it' row en J
    simp only [engine.deal.Deal.points_loop2_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩

omit X [Fact m.Prime] in
theorem deal_points_loop2_spec (nodes : alloc.vec.Vec F) (table : alloc.vec.Vec (alloc.vec.Vec F)) (width : Usize)
    (weights0 : alloc.vec.Vec (alloc.vec.Vec F)) (z : F) (h0 : weights0.val = [])
    (ht : table.val.length = nodes.val.length) (hr : ∀ v ∈ table.val, width.val ≤ v.val.length) :
    engine.deal.Deal.points_loop2 ⟨0#usize, width⟩ nodes table weights0 ⦃ w =>
      w.val.map (·.val) = (List.range width.val).map fun r => table.val.map fun v => v.val.getD r z ⦄ := by
  unfold engine.deal.Deal.points_loop2
  refine span_loop _ (fun p (w : alloc.vec.Vec (alloc.vec.Vec F)) =>
    w.val.map (·.val) = (List.range p).map fun r => table.val.map fun v => v.val.getD r z) _ _ _ _ (by simp)
    (by simp [h0]) ?_ ?_
  · intro i it it' w hi en J
    simp only [engine.deal.Deal.points_loop2.body, en, bind_tc_ok]
    step with deal_points_loop2_loop0_spec table i (alloc.vec.Vec.len nodes) (alloc.vec.Vec.with_capacity F (alloc.vec.Vec.len nodes)) z (by simp [alloc.vec.Vec.with_capacity])
      (by have := ht; simp_all) (fun v hv => by have := hr v hv; omega) as ⟨row, hrow⟩
    have hlen : w.val.length < Usize.max := by
      have e := congrArg List.length J; simp only [List.length_map, List.length_range] at e; scalar_tac
    step with alloc.vec.Vec.push_spec w row hlen as ⟨w', e⟩
    refine ⟨_, rfl, ?_⟩
    rw [e, List.map_append, J, List.range_succ, List.map_append]
    simp [hrow, ht, List.take_of_length_le]
  · intro it it' w en J
    simp only [engine.deal.Deal.points_loop2.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩

omit X in
theorem deal_points_loop3_spec (L : Laws I m) (count : Usize) (p0 : secret.Secret (alloc.vec.Vec F))
    (h0 : (show alloc.vec.Vec F from p0).val = []) :
    engine.deal.Deal.points_loop3 I ⟨0#usize, count⟩ p0 ⦃ p => (show alloc.vec.Vec F from p).val.length = count.val ∧
      ∀ y ∈ (show alloc.vec.Vec F from p).val, L.good y ∧ L.val y = 0 ⦄ := by
  unfold engine.deal.Deal.points_loop3
  refine span_loop _ (fun k (p : secret.Secret (alloc.vec.Vec F)) => (show alloc.vec.Vec F from p).val.length = k ∧
    ∀ y ∈ (show alloc.vec.Vec F from p).val, L.good y ∧ L.val y = 0) _ _ _ _ (by simp) ⟨by simp [h0], by simp [h0]⟩ ?_ ?_
  · intro i it it' p hi en J
    simp only [engine.deal.Deal.points_loop3.body, en, bind_tc_ok]
    obtain ⟨zr, ez, hz1, hz2⟩ := spec_imp_exists L.zero
    simp only [ez, bind_tc_ok]
    step with Check.secret_push _ p zr (by have := J.1; scalar_tac) as ⟨p', e⟩
    refine ⟨_, rfl, by simp [e, J.1], fun y hy => ?_⟩
    rw [e, List.mem_append] at hy
    rcases hy with hy | hy
    · exact J.2 y hy
    · simp at hy; exact hy ▸ ⟨hz1, hz2⟩
  · intro it it' p en J
    simp only [engine.deal.Deal.points_loop3.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J⟩
end Refine.MoulinMajorityFull
