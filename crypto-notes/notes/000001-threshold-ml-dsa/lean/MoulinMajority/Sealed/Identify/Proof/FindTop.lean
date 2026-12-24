import MoulinMajority.Sealed.Identify.Proof.FindSplit
import MoulinMajority.Sealed.Identify.Proof.Top
import MoulinMajority.Sealed.Proof.Top
import MoulinMajority.Proof.Findings.TailNum
/-! # The claims from the five steps -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Finset Common Common.Threshold
open Common.Hop (tools)
theorem sq_of_near {p r x e : ℝ} (p0 : 0 ≤ p) (h : Near p r x e) : p ≤ (√(r + e) + x) ^ 2 :=
  (Real.sq_sqrt p0).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg p) h 2)
theorem finds_of (s : Splits) (b : Binds) (r : Rows) (l : Blinds) (h : Hits) : FailureGivesFinding :=
  fun G V D dec B n n₀ M₀ S₀ M v hG room reads told grows hv hM => by
  intro c
  have le : own G M ≤ c := Nat.le_add_left ..
  refine (s G V D dec B n hG).trans (add_le_add (b G V D dec B n M c v hG hv hM le) ?_)
  refine (sum_le_card_nsmul _ _ _ fun k _ => add_le_add
    (sq_of_near ENNReal.toReal_nonneg (h l G V D dec B n k n₀ M₀ S₀ M v hG room reads told grows hv hM))
    (sq_of_near ENNReal.toReal_nonneg (r G V D dec B n k M c v hG grows hv hM le))).trans_eq ?_
  rw [card_range, nsmul_eq_mul]
theorem classical_finds (h : FailureGivesFinding) : FailureGivesFindingClassical := fun G V D dec B n n₀ M₀ S₀ M q hG room reads told a hM => by
  intro c
  refine (h G V D dec B n n₀ M₀ S₀ M (.counted q) hG room reads told (gainsGrow.1 q) ((tools.meets _ _ _ _ _).1 _ q a) hM).trans (add_le_add ?_ ?_)
  · exact max_le (by positivity) (le_of_eq (by simp only [Gains.counted, Nat.cast_one]; ring))
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have a₀ := added_nonneg G q c M
  have s₀ : 0 ≤ sourceChance := by unfold sourceChance; positivity
  have r₀ : 0 ≤ rowChance := by unfold rowChance; positivity
  have root : rootTerm (.counted q) G c M = 0 := by simp [rootTerm, Gains.counted]
  have fresh : (Gains.counted q).freshE 1 c 1 (1 / 2 ^ 512) = (q + c) / 2 ^ 512 := by simp only [Gains.counted, Nat.cast_one]; ring
  have sum : sourceChance + rowChance ≤ 1 / 2 ^ (22.88 : ℝ) := by
    have := Find.number 2125260 3881 le_rfl le_rfl
    rw [Real.rpow_neg (by norm_num), ← one_div] at this
    unfold sourceChance rowChance; push_cast at this; linarith
  rw [root, fresh, show (Gains.counted q).freshX 1 c 1 (1 / 2 ^ 512) = 0 from rfl, add_zero, add_zero, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith
end MoulinMajority.Sealed.Identify
