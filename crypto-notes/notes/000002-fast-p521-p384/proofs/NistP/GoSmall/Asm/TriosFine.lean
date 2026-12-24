import NistP.GoSmall.Trace.Link.Impl
import NistP.GoSmall.Check.VectorTrios
/-! # The field trios has what the link uses -/
namespace NistP.GoSmall.Trace.Link
open Trios

theorem trios_fine {c L w r} (names : ∀ n ∈ (vector c L w r).names, n ∉ reserved ∧ parts n = [n] ∧ n ≠ "element384" ∧ n ≠ "element521") (pos : 0 < L) (hL : L ≤ 9)
    (ranges : ∀ k, (r k).length = L ∧ ∀ x ∈ r k, x.1 ≤ 0 ∧ 0 ≤ x.2) (zero : ∀ x ∈ r 21, x = (0, 0)) : Fine (vector c L w r) where
  names := names
  ranges k := by simpa [vector, Vector.read] using ranges k
  zero := zero
  cut := by simp [vector]
  steady u k l := by
    simp only [vector]
    split <;> (try rfl)
    split_ifs <;> (try rfl)
    simp only [move]; split_ifs <;> simp [cellsOf, Function.comp_def, Elem.srcs, el, inPlanes]
  plain u k l t h e x hx := by
    simp only [vector] at e
    split at e <;> (try split_ifs at e) <;> simp only [products, Trios.sum, move, steps, double, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
    all_goals obtain ⟨-, rfl⟩ := e
    all_goals simp only [List.mem_append, List.mem_map, chained, addend] at hx
    · rcases hx with ⟨i, -, rfl⟩ | ⟨_, ⟨i, -, rfl⟩, rfl⟩ <;> simp [arithmetic, Elem.srcs, el, inPlanes]
    · obtain ⟨i, -, rfl⟩ := hx; split <;> simp [arithmetic, Elem.srcs, el, inPlanes]
    · obtain ⟨i, -, rfl⟩ := hx; simp [arithmetic, Elem.srcs, el, inPlanes, h]
    · rcases hx with ⟨⟨y, i⟩, hi, rfl⟩ | ⟨_, ⟨i, -, rfl⟩, rfl⟩
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi))
        simp [arithmetic, Elem.srcs, el, inPlanes, or_imp, forall_and]
      · simp [arithmetic, Elem.srcs]
    · obtain ⟨⟨y, i⟩, hi, rfl⟩ := hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi))
      simp [arithmetic, Elem.srcs, el, inPlanes]
  scans len off n l s e := by
    simp only [vector, scan] at e
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e
    obtain ⟨k, rfl⟩ := e
    refine ⟨pos, ?_⟩
    simp only [List.forall_mem_map, List.mem_range, el, inPlanes]
    exact fun j hj => ⟨trivial, by omega, by omega⟩
  inside := by
    have md {b i k : ℕ} (h : b + k ≤ 668) (k0 : 0 < k) : b + i % k < 680 := by have := Nat.mod_lt i k0; omega
    have el {i c j} (h : j ∈ (Trios.el L i c).cells) (b : i < 680) : j < 186 ∨ 192 ≤ j ∧ j < 192 + 9 * 680 := .inr (in_planes h (by omega))
    simp only [vector, products, Trios.sum, move, double, steps, chained, Trios.scan]
    refine ⟨fun u l t e i hi => ?_, fun len off n l s e i hi => ?_⟩ <;> split at e <;> (try split_ifs at e) <;> cases e <;>
      simp only [Task.written, Task.sources, spills, lost, addend, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1, List.not_mem_nil, false_or,
        List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons, or_false] at *
    all_goals casesm* _ ∨ _, ∃ _, _, _ ∧ _
    all_goals subst_vars
    all_goals try simp only [Elem.srcs, List.mem_append, List.mem_map, List.mem_cons, List.mem_range, List.not_mem_nil, or_false, List.map_cons, List.map_nil, List.append_nil] at *
    all_goals try casesm* _ ∨ _, ∃ _, _, _ ∧ _
    all_goals subst_vars
    all_goals first | omega | (refine el ‹_ ∈ Src.cells _› ?_; first | omega | (refine md ?_ ?_ <;> omega)) | (simp only [List.mem_map, List.mem_range] at *; casesm* ∃ _, _, _ ∧ _; omega)
  paced := nofun
  entries secret len i h _ := by
    obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [vector, List.forall_mem_map, List.mem_range] at h ⊢
    have this' := h L (by omega)
    rw [Nat.lt_div_iff_mul_lt (by omega)]
    have a : i / 4 * (4 * (L + 1)) = 4 * (i / 4 * L) + 4 * (i / 4) := by ring
    have b : (2 * i + 1) * (L + 1) = 2 * (i * L) + L + 2 * i + 1 := by ring
    have d : i * (2 * (L + 1)) = 2 * (i * L) + 2 * i := by ring
    have g : i * L = 4 * (i / 4 * L) + i % 4 * L := by conv_lhs => rw [← Nat.div_add_mod i 4]
                                                       ring
    have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    simp only [Nat.succ_eq_add_one] at this' ⊢
    rcases this with q | q | q | q <;> rw [q] at g <;> split at this' <;> omega

theorem trios384_fine : Fine trios384 := trios_fine (by decide +kernel) (by decide) (by decide) (fun k => by unfold range384; split <;> decide +kernel) (by decide +kernel)
theorem trios521_fine : Fine trios521 := trios_fine (by decide +kernel) (by decide) (by decide) (fun k => by unfold range521; split <;> decide +kernel) (by decide +kernel)

end NistP.GoSmall.Trace.Link
