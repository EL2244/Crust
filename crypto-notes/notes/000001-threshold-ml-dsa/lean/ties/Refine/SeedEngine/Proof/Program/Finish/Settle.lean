import Refine.SeedEngine.Proof.Program.Finish.Small
/-! # The lists of rounds -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

/-- The lists of rounds 1 to R among the first k places. -/
def rows (P : Plan) (k R : ℕ) : List (alloc.vec.Vec Usize) := (List.range' 1 R).map fun r =>
  vec (((List.range k).filter fun p => (step P p).round.val = r).map word)
theorem pad_eq (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (r : Usize) (hr : r.val + 1 < 2 ^ 32) :
    Program.finish_loop4_loop0 v r ⦃ x => x.val = v.val ++ List.replicate (r.val - v.val.length) (vec []) ⦄ := by
  unfold Program.finish_loop4_loop0
  refine loop.spec_decr_nat (fun x => r.val - x.val.length)
    (fun x => ∃ k, x.val = v.val ++ List.replicate k (vec []) ∧ k ≤ r.val - v.val.length) _ _ _ ?_ ⟨0, by simp, by simp⟩
  rintro x ⟨k, hx, hk⟩
  have hl : x.val.length = v.val.length + k := by simp [hx]
  unfold Program.finish_loop4_loop0.body
  by_cases lt : x.len < r
  · have lt' : x.val.length < r.val := by simpa using lt
    simp only [if_pos lt, push_eq _ _ (show x.val.length + 1 < 2 ^ 32 by omega), bind_tc_ok, new_eq]
    refine (spec_ok _).2 ⟨⟨k + 1, ?_, by omega⟩, ?_⟩
    · rw [snoc_val _ (by omega), hx, List.replicate_succ', List.append_assoc]
    · simp only [snoc_val (vec []) (show x.val.length + 1 < 2 ^ 32 by omega), List.length_append, List.length_singleton]; omega
  · have lt' : ¬ x.val.length < r.val := by simpa using lt
    simp only [if_neg lt]
    refine (spec_ok _).2 (show x.val = _ from ?_)
    rw [hx, show k = r.val - v.val.length by omega]
theorem rows_pad (P : Plan) (k R r : ℕ) (h : ∀ p < k, (step P p).round.val ≤ R) :
    rows P k R ++ List.replicate (r - R) (vec []) = rows P k (max R r) := by
  unfold rows
  rw [show max R r = R + (r - R) by omega, ← List.range'_append_1, List.map_append]
  congr 1
  refine (List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩).symm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := (List.mem_range'_1.1 ht).1
  rw [List.filter_eq_nil_iff.2 fun p hp => by have := h p (List.mem_range.1 hp); simp; omega]; rfl
theorem rows_next (P : Plan) (k R : ℕ) (hk : k + 1 < 2 ^ 32) (h1 : 0 < (step P k).round.val) :
    (rows P k R).set ((step P k).round.val - 1) (snoc (rows P k R)[(step P k).round.val - 1]! (word k)) = rows P (k + 1) R := by
  have hl (r : ℕ) : (((List.range k).filter fun p => (step P p).round.val = r).map word).length ≤ k := by
    rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  refine List.ext_getElem (by simp [rows]) fun i a b => ?_
  have hi : i < R := by simpa [rows] using b
  rw [List.getElem_set]
  split
  · subst i
    rw [getElem!_pos _ _ (by simpa [rows] using hi)]
    simp only [rows, List.getElem_map, List.getElem_range', snoc, List.range_succ, List.filter_append, List.map_append]
    rw [vec_val ((hl _).trans_lt (by omega)), List.filter_singleton, show decide ((step P k).round.val = 1 + 1 * ((step P k).round.val - 1)) = true by
      simp; omega]; rfl
  · simp only [rows, List.getElem_map, List.getElem_range', List.range_succ, List.filter_append, List.map_append]
    rw [List.filter_singleton, show decide ((step P k).round.val = 1 + 1 * i) = false by simp; omega]; simp
theorem rounds_eq (h : Sound c n) (hl : Late c) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (hw : c.plan.weighed.val ≤ n)
    (hv : v.val = List.replicate c.plan.weighed.val (vec [])) :
    Program.finish_loop4 ⟨0#usize, c.plan.steps.len⟩ c.plan.steps v = ok (vec (rows c.plan c.plan.steps.val.length (roundsOf c))) := by
  have hn := h.small
  have hs := h.steps_le
  unfold Program.finish_loop4
  refine eq_ok (index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec Usize)) =>
    x.val = rows c.plan k (max c.plan.weighed.val (most ((c.plan.steps.val.take k).map (·.round.val))))) _ _ _ _ (by simp) ?_ ?_ ?_)
  · rw [hv]
    refine (List.eq_replicate_iff.2 ⟨by simp [rows], fun x hx => ?_⟩).symm
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    rfl
  · intro i it it' x hi e hx
    have hi : i.val < c.plan.steps.val.length := by simpa using hi
    have hm : step c.plan i.val ∈ c.plan.steps.val := mem_at hi
    have r1 := hl _ hm
    have r2 := (h.steps _ hm).1
    obtain ⟨R, hR⟩ : ∃ R, R = max c.plan.weighed.val (most ((c.plan.steps.val.take i.val).map (·.round.val))) := ⟨_, rfl⟩
    rw [← hR] at hx
    have Rn : R ≤ n := hR ▸ max_le hw (most_le fun y hy => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      exact (h.steps s (List.mem_of_mem_take hs)).1)
    have Rp : ∀ p < i.val, (step c.plan p).round.val ≤ R := fun p hp => hR ▸ le_max_of_le_right (le_most (List.mem_map.2 ⟨step c.plan p, by
        rw [← step_eq (by omega)]; exact List.mem_take_iff_getElem.2 ⟨p, by simp; omega, rfl⟩, rfl⟩))
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (pad_eq x (step c.plan i.val).round (by omega))
    rw [hx, show (rows c.plan i.val R).length = R by simp [rows], rows_pad _ _ _ _ Rp] at hy
    have ly : y.val.length = max R (step c.plan i.val).round.val := by simp [hy, rows]
    have wv : (word ((step c.plan i.val).round.val - 1)).val = (step c.plan i.val).round.val - 1 := word_val (by omega)
    have row : (y.val[(step c.plan i.val).round.val - 1]!).val.length + 1 < 2 ^ 32 := by
      rw [getElem!_pos _ _ (by omega)]
      simp only [hy, rows, List.getElem_map]
      have : (((List.range i.val).filter fun p => (step c.plan p).round.val = (List.range' 1 (max R (step c.plan i.val).round.val))[
          (step c.plan i.val).round.val - 1]'(by simp; omega)).map word).length ≤ i.val := by
        rw [List.length_map]; exact (List.length_filter_le ..).trans (by simp)
      rw [vec_val (by omega)]; omega
    have e1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) c.plan.steps i = ok (step c.plan i.val) := idx _ _ hi
    simp only [Program.finish_loop4.body, e, bind_tc_ok, uncurry_apply_pair, e1, ey, sub_eq (step c.plan i.val).round 1#usize (by simp; omega),
      show (1#usize : Usize).val = 1 from rfl, idxMut y _ (show (word ((step c.plan i.val).round.val - 1)).val < y.val.length by omega), wv,
      push_eq _ _ row]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [vec_val (by rw [List.length_set]; omega), hy]
    conv_lhs => rw [← word_of_val i]
    rw [word_val (n := i.val) (by omega), rows_next _ _ _ (by omega) r1, List.take_succ_eq_append_getElem hi, List.map_append,
      most_append, step_eq hi, hR, max_assoc]
    simp [most]
  · intro it it' x e hx
    simp only [Program.finish_loop4.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, vec_eq ?_⟩
    simpa [roundsOf] using hx

end Refine.SeedEngine.Batch.Build.Code
