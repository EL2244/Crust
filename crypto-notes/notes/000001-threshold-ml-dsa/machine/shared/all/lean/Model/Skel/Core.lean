import Model.Skel.KitEq
import Model.Skel.FSMain
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

theorem domBad_split {α : Type} {F δ : Rat} {P Q : Dist α} (hF : 0 ≤ F) (h : DomBad F δ P Q) :
    ∃ C : Dist α, Close δ P C ∧ Dom F C Q := by
  classical
  obtain ⟨u, hn, hP, hQ, _⟩ := exists_cover3 P Q Q
  let m : α → Rat := fun x => if P.pmf x ≤ F * Q.pmf x then P.pmf x else F * Q.pmf x
  have m0 : ∀ x, 0 ≤ m x := fun x => by
    have := P.pmf_nonneg x; have := Rat.mul_nonneg hF (Q.pmf_nonneg x)
    simp only [m]; split <;> assumption
  have m1 : ∀ x, m x ≤ P.pmf x := fun x => by simp only [m]; split <;> grind
  have m2 : ∀ x, m x ≤ F * Q.pmf x := fun x => by simp only [m]; split <;> grind
  let C : Dist α := ⟨u.map (fun x => (x, m x)), by
      intro p hp; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp; exact m0 x, by
      rw [lsum_map]
      refine Rat.le_trans (lsum_le (g := fun x => P.pmf x * 1) (fun x _ => by simpa using m1 x)) ?_
      rw [← P.E_eq_sum_pmf hn hP (fun _ => 1)]; exact P.mass_le_one⟩
  have hC : ∀ g, C.E g = lsum u (fun x => m x * g x) := fun g => by
    simp only [C, E, lsum_map]
  refine ⟨C, fun g hg => ?_, fun g hg => ?_⟩
  · have hb := h (fun x => ind (!decide (P.pmf x ≤ F * Q.pmf x))) (test_ind _)
    rw [P.E_eq_sum_pmf hn hP, Q.E_eq_sum_pmf hn hQ, ← lsum_mul_left] at hb
    rw [P.E_eq_sum_pmf hn hP, hC]
    have : lsum u (fun x => P.pmf x * g x) ≤ lsum u (fun x => m x * g x
        + (P.pmf x * ind (!decide (P.pmf x ≤ F * Q.pmf x))
          - F * (Q.pmf x * ind (!decide (P.pmf x ≤ F * Q.pmf x))))) := by
      apply lsum_le; intro x _
      by_cases e : P.pmf x ≤ F * Q.pmf x
      · simp [m, e]
      · have := Rat.mul_le_mul_of_nonneg_left (hg x).2 (c := P.pmf x - F * Q.pmf x) (by grind)
        simp only [m, e, if_false, decide_false, Bool.not_false, ind_true]; grind
    rw [lsum_add, lsum_sub] at this
    grind
  · rw [hC, Q.E_eq_sum_pmf hn hQ, ← lsum_mul_left]
    exact lsum_le (fun x _ => by
      have := Rat.mul_le_mul_of_nonneg_right (m2 x) (hg x); grind)

end Skel
