import Ogive.Proof.Attempt.Verdicts
/-! # The chances of both verdicts of a kit -/
noncomputable section
namespace Ogive
open Classical Finset Common Real
open scoped ENNReal
namespace Kits
variable {ρ : Row}
theorem ratio_pos : 0 < ρ.ϱ := exp_pos _
theorem ratio_le : ρ.ϱ ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (log_nonneg one_le_two) (by positivity)))
theorem mass_nonneg (k : ℕ) : 0 ≤ ρ.idealKit k := by
  have := ratio_pos (ρ := ρ); have := sub_nonneg.2 (ratio_le (ρ := ρ))
  unfold Row.idealKit; split_ifs <;> positivity
theorem sum_below : ∀ m ≤ ρ.hi, ∑ k ∈ range m, ρ.idealKit k = 1 - ρ.ϱ ^ m
  | 0, _ => by simp
  | m + 1, h => by rw [sum_range_succ, sum_below m (by omega), Row.idealKit, if_pos (by omega)]; ring
theorem sum_above {m : ℕ} (h : m ≤ ρ.hi) : ∑ k ∈ Ico m (ρ.hi + 1), ρ.idealKit k = ρ.ϱ ^ m := by
  rw [sum_Ico_eq_sub _ (by omega), sum_range_succ, sum_below _ le_rfl, sum_below _ h, Row.idealKit, if_neg (lt_irrefl _), if_pos rfl]; ring
theorem mean_le {kit : PMF ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (hk : ∀ k, kit k ≤ .ofReal ((1 + ε) * ρ.idealKit k)) (E : ℕ → Prop) (S : Finset ℕ)
    (h : ∀ k ≤ ρ.hi, E k → k ∈ S) : mean kit (fun k => ind (E k)) ≤ .ofReal ((1 + ε) * ∑ k ∈ S, ρ.idealKit k) := by
  have e : ∑' k, (if k ∈ S then ENNReal.ofReal ((1 + ε) * ρ.idealKit k) else 0) = ∑ k ∈ S, ENNReal.ofReal ((1 + ε) * ρ.idealKit k) :=
    (tsum_eq_sum fun k hk => if_neg hk).trans (sum_congr rfl fun k hk => if_pos hk)
  rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by linarith) (mass_nonneg k), ← e]
  refine ENNReal.tsum_le_tsum fun k => ?_
  dsimp only
  by_cases e : E k
  · rw [ind_pos e, mul_one]
    by_cases l : k ≤ ρ.hi
    · rw [if_pos (h k l e)]; exact hk k
    · refine (hk k).trans_eq ?_ |>.trans zero_le
      rw [Row.idealKit, if_neg (by omega), if_neg (by omega), mul_zero, ENNReal.ofReal_zero]
  · rw [ind_neg e, mul_zero]; exact zero_le
end Kits
open Kits
theorem kits : Kits := by
  intro ρ kit ε n hlo h0 hk h1 h2
  have v (k : ℕ) (l : k ≤ ρ.hi) : ρ.verdict k 0 (n + ρ.lo) = 1 ↔ n ≤ k := by
    simpa only [zero_add] using (verdicts ρ k 0 hlo l).2 n h1 h2
  have m : n.toNat ≤ ρ.hi := by omega
  have p := ratio_pos (ρ := ρ)
  refine ⟨(mean_le h0 hk _ (Ico n.toNat (ρ.hi + 1)) fun k l e => ?_).trans ?_, (mean_le h0 hk _ (range n.toNat) fun k l e => ?_).trans ?_⟩
  · have := (v k l).1 e; rw [mem_Ico]; omega
  · rw [sum_above m]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ p ratio_le (by omega)
  · have := mt (v k l).2 e; rw [mem_range]; omega
  · rw [sum_below _ m, ENNReal.ofReal_mul (by linarith)]
    refine mul_le_mul_right ?_ _
    rcases le_total 0 n with s | s
    · rw [← zpow_natCast, Int.toNat_of_nonneg s]
    · rw [Int.toNat_of_nonpos s, pow_zero, sub_self, ENNReal.ofReal_zero]; exact zero_le
end Ogive
