import Model.PE.Plain
import Model.LK.Where
import Model.LK.Bits
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical

open LK (KT)

section
variable {R : Par} (hk : R.kind = .keygen)
include hk
theorem lens_kg : R.lens = kgLens := by unfold Par.lens; rw [if_neg (by rw [hk]; decide), kgLens_eq]
theorem k_kg : R.k = 15 := by unfold Par.k; rw [if_neg (npk_of (by rw [hk]; decide)), lens_kg hk]; rfl
omit hk in
theorem plc_kg (c0 : List Common) : R.plc c0 = keygenPlace := rfl
omit hk in
theorem rounds_kg (c0 : List Common) : (R.rounds c0).flatten = (keygen realC).log (R.zp c0) := rfl
omit hk in
theorem used_kg : Used R = Avail 22628 0 (cnt3 9186 4167 0) := rfl
omit hk in
theorem sizes_kg : R.nsm = 31814 ∧ R.nP = 4265 ∧ R.nq = 3926 := ⟨rfl, rfl, rfl⟩
theorem kt_of_struct {t : RunSt} {c0 : List Common} (h : Struct R t c0) : KT (R.zp c0) := by
  have hl : c0.length = 21 := by rw [h.len, k_kg hk]
  have row : ∀ r j, r < 14 → j < kgLens.getD r 0 →
      R.zp c0 ((kgLens.take r).sum + j) = (c0.getD (r + 1) .nil).sum.p.getD j 0 := fun r j hr hj => by
    unfold Par.zp
    rw [lens_kg hk, rowOf_at _ _ r j (by simp; omega) hj]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
    rw [Nat.add_comm 1 r, List.getElem?_eq_getElem (by omega)]; rfl
  have len : ∀ r, r ≤ 21 → (c0.take r).length = r := fun r hr => by simp; omega
  have t1 := h.tests 1 (by rw [k_kg hk]; omega)
  have t2 := (h.tests 2 (by rw [k_kg hk]; omega)).1
  have t8 := (h.tests 8 (by rw [k_kg hk]; omega)).1
  have r0 := fun j hj => row 0 j (by omega) hj
  have r2 := fun j hj => row 1 j (by omega) hj
  have r7 := fun j hj => row 7 j (by omega) hj
  simp only [kgLens, List.take, List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add,
    Nat.reduceAdd] at r0 r2 r7
  have b8 := t8.2.2.1 hk (len 8 (by omega))
  have b2 := t2.2.1 hk (len 2 (by omega))
  refine ⟨fun n hn => ?_, fun j hj => ?_, ?_, fun c hc => ?_, ?_⟩
  · have l1 : (c0.getD 1 .nil).sum.p.length = 22628 := by
      have := t1.2.2.1
      unfold Par.sumLen at this
      rw [if_neg (by rw [hk]; decide), if_neg (npk_of (by rw [hk]; decide)), if_pos (by rw [k_kg hk]; omega), lens_kg hk] at this
      exact this
    rw [r0 n hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact t1.1.1 (len 1 (by omega)) _ (List.getElem_mem _)
  · rw [r2 j (by omega)]; exact b2.1 j hj
  · refine Nat.le_trans b2.2 (Nat.le_of_eq (congrArg _ (List.filter_congr fun c hc => ?_)))
    rw [r2 c (by have := List.mem_range.1 hc; omega)]
  · rw [r7 c hc]; exact b8.1 c hc
  · refine Nat.le_trans b8.2 (Nat.le_of_eq (congrArg _ (List.filter_congr fun c hc => ?_)))
    rw [r7 c (List.mem_range.1 hc)]
end

end E2E.PE
