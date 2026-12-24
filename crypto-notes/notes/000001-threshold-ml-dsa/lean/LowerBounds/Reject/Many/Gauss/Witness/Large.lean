import LowerBounds.Reject.Many.Gauss.Witness.Signs
/-! # The premises can be met at 17 parties, where the count has content -/
noncomputable section
namespace LowerBounds.Reject.Many.Gauss
open Finset
open LowerBounds.Reject.Gauss

variable {D : Type}

/-- At 17 parties a uniform secret choice among 256 challenges meets the premises. A nonce passes at least once in
2,350,000 attempts, and at most 256 times in 22,000. -/
theorem uniform_seventeen (data : PMF D) (c : Fin 256 → D → Fin 256 → ℤ) (hc : ∀ k d, IsChallenge (c k d)) :
    let M := cuts 17 data c 0.422 (1 / 256)
    (∀ d x, ∑ k, M.acc d x k ≤ 1) ∧ (∀ k, Mldsa65 (M.one k)) ∧ M.KeyFree (1 / 2 ^ 64) ∧
      ENNReal.ofReal (1 / 2350000) ≤ M.passHonest ∧ M.passHonest / 256 ≤ 1 / 22000 := by
  intro M
  have h : (∀ k, Mldsa65 (M.one k)) ∧ M.KeyFree (1 / 2 ^ 64) ∧ ENNReal.ofReal (1 / 2350000) ≤ M.passHonest := by
    refine cuts_ok (s := 63) ?_ hc ?_ ?_ ?_ ?_ ?_ (fun k => moment_equal ?_ (hc k) 63 (y₁ := 0.5751) (y₂ := 0.4549)
      (X₁ := 4.243) (X₂ := 7.828) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ <;> norm_num
  exact ⟨fun d x => (sum_le_sum (g := fun _ => (1 / 256 : ℝ)) fun k _ =>
    mul_le_of_le_one_right (by norm_num) (cut_le_one (by norm_num) d x).2).trans (by simp), h.1, h.2.1, h.2.2,
    (attemptsMldsa65 D).2.2 M h.1 h.2.1⟩

end LowerBounds.Reject.Many.Gauss
