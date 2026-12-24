import Refine.PingoHelped.Proof.Levels
/-! # The test of the level passes on each valid plan -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open Refine.Pingo (lex word)
open List (range)

theorem held_ne {x : Plan} (hv : x.Valid) {i : ℕ} (hi : i < x.row.N) : x.seeded.filter (·.testBit i) ≠ [] := by
  have l := hv.small.level
  obtain ⟨U, hU, -, cU⟩ := Finset.exists_subsuperset_card_eq (s := {(⟨i, hi⟩ : Fin x.row.N)}) (t := Finset.univ) (n := x.level)
    (Finset.subset_univ _) (by simp; omega) (by simp; omega)
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨(Refine.Pingo.mem_lex ..).2 ⟨U, cU, rfl⟩,
    (Refine.Pingo.Sd.testBit_word U ⟨i, hi⟩).2 (hU (Finset.mem_singleton_self _))⟩)

variable {p : rows.Plan} {x : Plan} (h : IsPlan p x) (hv : x.Valid)
include h hv
theorem rooted_le : rows.Plan.rooted p ⦃ r => ∃ v, r = .Ok v ∧ v.val ≤ x.level ⦄ := by
  have := h.nums; have := hv.rowed; have l := hv.small.level
  obtain ⟨l2, lp, le, ls, -⟩ := levels x hv
  have k : rows.keyed p.row.dealt p.row.base.t p.row.base.f p.receivers ⦃ s => s.val ≤ x.level ⦄ := by
    have := h.2.2.2.2.1
    unfold rows.keyed
    rw [h.1.2.2.2.2.2.1]
    split
    · have : x.receivers + 1 ≤ x.level := by rw [Plan.level, if_pos ‹_›]; exact le_max_right ..
      step*
    · have := ls (Bool.eq_false_iff.2 ‹_›)
      step*
  unfold rows.Plan.rooted
  step with k as ⟨s, hs⟩
  step as ⟨a, ha⟩
  refine spec_bind (pieces_at h hv) ?_
  rintro _ ⟨v, rfl, ev⟩
  simp only [Refine.Pingo.branch_ok, bind_tc_ok]
  have l0 : rows.Plan.rooted_loop0 ⟨0#usize, v.len⟩ a v ⦃ o => o.val ≤ x.level ⦄ := by
    unfold rows.Plan.rooted_loop0
    refine index_loop _ (fun _ (o : Usize) => o.val ≤ x.level) _ _ _ _ (by simp) (by rw [ha, max_val]; exact _root_.max_le hs l2) ?_ ?_
    · rintro m it it' o hm e q
      simp only [rows.Plan.rooted_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      step as ⟨G, c, hG⟩
      have m1 : (G.val, c.val) ∈ x.pieces := ev ▸ List.mem_map.2 ⟨_, hG ▸ List.getElem_mem _, rfl⟩
      obtain ⟨n, hn, e1⟩ := List.mem_mapIdx.1 m1
      have := lp G.val ((Prod.mk.inj e1).1 ▸ List.getElem_mem _)
      step with size_spec G as ⟨s, hs⟩
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, max_val, hs]; exact _root_.max_le q this⟩
    · rintro it it' o e q
      simp only [rows.Plan.rooted_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, q⟩
  step with l0 as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun o : Usize => o.val ≤ x.level) ?_ fun o q => (spec_ok _).2 ⟨o, rfl, q⟩
  unfold rows.Plan.rooted_loop1
  refine index_loop _ (fun _ (o : Usize) => o.val ≤ x.level) _ _ _ _ (by simp) hb ?_ ?_
  · rintro m it it' o hm e q
    have hm : m.val < 3 := by simpa using hm
    simp only [rows.Plan.rooted_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨E, hE⟩
    have : E.size.val ≤ x.level := by
      have := congrArg (·.1) (List.getElem_of_eq h.1.2.2.2.2.2.2 (i := m.val) (by simpa using hm))
      simp only [List.getElem_map, List.getElem_range, ← hE] at this
      rw [this, List.getD_eq_getElem?_getD]
      rcases f : x.line.estimates[m.val]? with _ | u
      · simp
      · exact le u (List.mem_of_getElem? f)
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, max_val]; exact _root_.max_le q this⟩
  · rintro it it' o e q
    simp only [rows.Plan.rooted_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q⟩
theorem covered_eq {i : ℕ} (hi : i < x.row.N) (held : Slice U64) (e : nats held.val = x.seeded.filter (·.testBit i)) :
    rows.Plan.covered p held = ok (.Ok true) := by
  have ne : 0 < held.val.length := List.length_pos_iff.2 fun c => held_ne hv hi (by rw [← e, c]; rfl)
  have : rows.Plan.covered p held ⦃ b => b = .Ok true ⦄ := by
    unfold rows.Plan.covered
    refine spec_bind (rooted_le h hv) ?_
    rintro _ ⟨r, rfl, hr⟩
    simp only [Refine.Pingo.branch_ok, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [if_neg (by simpa [hb] using List.length_pos_iff.1 ne)]
    step as ⟨G, hG⟩
    step with size_spec G as ⟨s, hs⟩
    have m : G.val ∈ nats held.val := List.mem_map_of_mem (hG ▸ List.getElem_mem _)
    rw [e] at m
    have := (hv.small.seeded.2.2 _ (List.mem_filter.1 m).1).2
    rw [if_pos (by scalar_tac)]
    step as ⟨G', hG'⟩
    obtain rfl : G' = G := hG'.trans hG.symm
    step with size_spec G' as ⟨u, hu⟩
    have := h.nums; have := hv.rowed; have := (levels x hv).2.2.2.2
    step as ⟨w, hw⟩
    exact congrArg _ (decide_eq_true (by scalar_tac))
  obtain ⟨b, eb, rfl⟩ := spec_imp_exists this
  exact eb

end Refine.PingoHelped
