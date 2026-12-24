import Spec.Shrincs.Scheme
/-! Condition 3 for the digits of SHRINCS. -/
namespace Upgrade.Shrincs
open Finset

theorem base2b_lt (x bits b i) : base2b x bits b i < 2 ^ b := Nat.mod_lt _ (by positivity)

theorem digits_inj {y y' : Word} (h : ∀ i < 32, base2b y 128 4 i = base2b y' 128 4 i) : y = y' := by
  have : ∀ k ≤ 32, y.val / 2 ^ (128 - 4 * k) = y'.val / 2 ^ (128 - 4 * k) := by
    intro k hk
    induction k with
    | zero => rw [Nat.div_eq_of_lt y.2, Nat.div_eq_of_lt y'.2]
    | succ k ih =>
      have a := ih (by omega)
      have b := h k (by omega)
      rw [show 128 - 4 * k = 128 - 4 * (k + 1) + 4 by omega, pow_add, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul] at a
      unfold base2b at b
      omega
  exact Fin.ext (by simpa using this 32 le_rfl)

/-- If no digit of `y` is lower, its sum is higher. -/
theorem sum_lt {y y' : Word} (ne : y ≠ y') (h : ∀ i < 32, base2b y' 128 4 i ≤ base2b y 128 4 i) :
    digitSum y' < digitSum y := by
  refine sum_lt_sum (fun i hi => h i (mem_range.1 hi)) ?_
  by_contra k
  push Not at k
  exact ne (digits_inj fun i hi => le_antisymm (k i (mem_range.2 hi)) (h i hi))

theorem digitSum_le (y : Word) : digitSum y ≤ 480 :=
  (sum_le_card_nsmul _ _ 15 fun i _ => Nat.le_of_lt_succ (base2b_lt y 128 4 i)).trans (by simp)

theorem wotsTwIndex_lt (y c) : wotsTwIndex y c < 16 := by
  unfold wotsTwIndex; split_ifs <;> exact base2b_lt _ _ 4 _

theorem lower_tw {y y' : Word} (ne : y ≠ y') : ∃ c < 35, wotsTwIndex y c < wotsTwIndex y' c := by
  by_contra k
  push Not at k
  have s := sum_lt ne fun i hi => by simpa [wotsTwIndex, hi] using k i (by omega)
  have a := k 32 (by omega); have b := k 33 (by omega); have c := k 34 (by omega)
  have := digitSum_le y
  simp [wotsTwIndex, base2b] at a b c
  omega

theorem lower_c {y y' : Word} (ne : y ≠ y') (e : digitSum y = digitSum y') :
    ∃ c < 32, base2b y 128 4 c < base2b y' 128 4 c := by
  by_contra k
  push Not at k
  exact (sum_lt ne k).ne' e

end Upgrade.Shrincs
