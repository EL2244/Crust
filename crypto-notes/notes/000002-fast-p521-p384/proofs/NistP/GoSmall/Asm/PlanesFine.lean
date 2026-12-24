import NistP.GoSmall.Trace.Link.Impl
import NistP.GoSmall.Asm.Planes
/-! # The field planes has what the link uses -/
namespace NistP.GoSmall.Trace.Link

private theorem far {L b i k n} (hL : L ≤ 11) (h : b + min k n + 4 ≤ 1032) (hi : i < n) (k0 : 0 < k) : 0 + 1032 * (L - 1) + (b + i % k) < 12 * 1032 := by
  have := Nat.mod_lt i k0; have := Nat.mod_le i k; omega

theorem planes_fine (big : Bool) : Fine (planes big) where
  names := by cases big <;> decide +kernel
  ranges c := by
    simp only [planes, Planes.most]
    cases big <;> split_ifs <;> first | contradiction | decide +kernel
  zero := by cases big <;> decide +kernel
  cut := by cases big <;> exact ⟨rfl, rfl⟩
  steady u k l := by
    simp only [planes, Planes.task, Planes.blocks]
    split <;> (try rfl)
    split_ifs <;> simp [cellsOf, Function.comp_def, Elem.srcs, Planes.el, inPlanes]
  plain u k l t h e x hx := by
    simp only [planes, Planes.task, Planes.blocks, h, if_true] at e
    split at e <;> (try split_ifs at e) <;> cases e <;> simp only [List.mem_map] at hx <;> obtain ⟨i, hi, rfl⟩ := hx
    all_goals refine ⟨rfl, ?_⟩
    all_goals simp [Elem.srcs, Planes.el, inPlanes, h, or_imp, forall_and]
    all_goals simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    all_goals rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Planes.el, inPlanes]
  scans len off n l s e := by
    simp only [planes, Planes.scan] at e
    split at e <;> (try split_ifs at e) <;> cases e
    all_goals refine ⟨by cases big <;> decide, fun x hx => ?_⟩; simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
    all_goals obtain ⟨j, hj, rfl | rfl⟩ := hx <;> simp [Planes.el, inPlanes, hj]
  inside := by
    simp only [planes, Planes.task, Planes.scan, Planes.blocks]
    generalize hL : (if big then 11 else 8) = L
    have : L ≤ 11 := by subst hL; split <;> decide
    clear hL
    refine ⟨fun u l t e i hi => .inr ?_, fun len off n l s e i hi => .inr ?_⟩ <;> split at e <;> (try split_ifs at e) <;> cases e <;>
      simp only [Task.written, Task.sources, Planes.spills, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1, List.not_mem_nil, false_or,
        Planes.room, decide_eq_true_eq, show List.range 4 = [0, 1, 2, 3] from rfl, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, or_false] at *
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
  paced := fun _ hu _ _ _ hx => Asm.paced hu hx
  entries secret len i h _ := by
    rw [Nat.lt_div_iff_mul_lt (by cases big <;> decide)]
    cases big <;> simp only [planes, Planes.place] at h ⊢ <;> split at h
    · have := h (i / 8 * 16 * 8 + (1 * 8 + 7) * 8 + i % 8) (List.mem_map_of_mem (by decide)); simp; omega
    · have := h ((2 * i + 1) * 8 + 7) (by simp); simp; omega
    · have := h (i / 8 * 16 * 11 + (1 * 11 + 10) * 8 + i % 8) (List.mem_map_of_mem (by decide)); simp; omega
    · have := h ((2 * i + 1) * 11 + 10) (by simp); simp; omega

end NistP.GoSmall.Trace.Link
