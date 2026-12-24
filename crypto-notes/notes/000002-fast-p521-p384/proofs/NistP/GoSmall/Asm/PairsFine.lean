import NistP.GoSmall.Trace.Link.Impl
import NistP.GoSmall.Check.VectorPairs
/-! # The field pairs has what the link uses -/
namespace NistP.GoSmall.Trace.Link

private theorem far {L b i k n} (hL : L ≤ 11) (h : b + min k n + 4 ≤ 1032) (hi : i < n) (k0 : 0 < k) : 0 + 1032 * (L - 1) + (b + i % k) < 12 * 1032 := by
  have := Nat.mod_lt i k0; have := Nat.mod_le i k; omega

theorem pairs_fine (big : Bool) : Fine (pairs big) where
  names := by cases big <;> decide +kernel
  ranges c := by
    simp only [pairs, Pairs.range]
    split <;> cases big <;> decide +kernel
  zero := by cases big <;> decide +kernel
  cut := by cases big <;> exact ⟨rfl, rfl⟩
  steady u k l := by
    simp only [pairs, Pairs.task, Planes.blocks]
    split <;> (try rfl)
    split_ifs <;> simp [cellsOf, Function.comp_def, Elem.srcs, Pairs.el, inPlanes]
  plain u k l t h e x hx := by
    simp only [pairs, Pairs.task, Planes.blocks] at e
    split at e <;> (try split_ifs at e) <;> cases e <;> simp only [List.mem_map] at hx <;> obtain ⟨i, hi, rfl⟩ := hx
    all_goals refine ⟨rfl, ?_⟩
    all_goals simp [Elem.srcs, Pairs.el, inPlanes, h, or_imp, forall_and]
    all_goals simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    all_goals rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Pairs.el, inPlanes]
  scans len off n l s e := by
    simp only [pairs, Pairs.scan] at e
    split at e <;> (try split_ifs at e) <;> cases e
    all_goals rename_i c; obtain ⟨rfl, _, _, _, _, _⟩ := c; refine ⟨by cases big <;> decide, fun x hx => ?_⟩; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx; have := List.mem_range.1 hj; simp [Pairs.el, inPlanes]; omega
  inside := by
    simp only [pairs, Pairs.task, Pairs.scan, Planes.blocks]
    generalize hL : (if big then 10 else 8) = L
    have : L ≤ 11 := by subst hL; split <;> decide
    clear hL
    refine ⟨fun u l t e i hi => .inr ?_, fun len off n l s e i hi => .inr ?_⟩ <;> split at e <;> (try split_ifs at e) <;> cases e <;>
      simp only [Task.written, Task.sources, Pairs.cells, Pairs.scratch, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1, List.not_mem_nil, false_or,
        Planes.room, Pairs.room, decide_eq_true_eq, show List.range 4 = [0, 1, 2, 3] from rfl, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, or_false] at *
    all_goals casesm* _ ∨ _, ∃ _, _, _ ∧ _
    all_goals subst_vars
    all_goals first | omega | skip
    all_goals (try split at *)
    all_goals try simp only [Elem.srcs, List.mem_append, List.mem_map, List.mem_cons, List.mem_range, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at *
    all_goals try casesm* _ ∨ _, ∃ _, _, _ ∧ _
    all_goals subst_vars
    all_goals have m (a b : ℕ) : a % b ≤ a := Nat.mod_le ..
    all_goals refine in_planes ‹_ ∈ Src.cells _› ?_
    all_goals first | omega | nlinarith | exact far (by assumption) (by assumption) (by omega) (by omega)
  paced := nofun
  entries secret len i h _ := by
    rw [Nat.lt_div_iff_mul_lt (by cases big <;> decide)]
    cases big <;> simp only [pairs, Pairs.place] at h ⊢ <;> split at h
    · have := h (1 * ((len + 1) / 2) + 4 * (i / 4 * 8 + 7) + 2 + i % 4 / 2) (by simp)
      simp; omega
    · have := h ((2 * i + 1) * 8 + 7) (by simp); simp; omega
    · have := h (1 * ((len + 1) / 2) + 4 * (i / 4 * 10 + 9) + 2 + i % 4 / 2) (by simp)
      simp; omega
    · have := h ((2 * i + 1) * 10 + 9) (by simp); simp; omega

end NistP.GoSmall.Trace.Link
