import Moulin.Proof.Renyi.HTabC0
import Moulin.Proof.Renyi.HTabC1
import Moulin.Proof.Renyi.HTabSpec
import Moulin.Proof.Renyi.NumTabKron

open Finset

namespace Moulin.Proof.Renyi.H
open Moulin.Proof.Renyi.H.Htab

namespace Hlaw

lemma modshift (x e a w : ℕ) (h : a + w ≤ e) : ((x % 2 ^ e) >>> a) % 2 ^ w = (x >>> a) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hn : n < w
  · simp [hn, show a + n < e by omega]
  · simp [hn]

lemma unpackD_length (w : ℕ) : ∀ d x, (unpackD w d x).length = 2 ^ d := by
  intro d
  induction d with
  | zero => intro x; simp [unpackD]
  | succ d ih => intro x; simp [unpackD, ih, pow_succ]; ring

lemma unpackD_getD (w : ℕ) : ∀ d x i, i < 2 ^ d →
    (unpackD w d x).getD i 0 = (x >>> (w * i)) % 2 ^ w := by
  intro d
  induction d with
  | zero => intro x i hi; have : i = 0 := by simpa using hi
            subst this; simp [unpackD]
  | succ d ih =>
    intro x i hi
    rw [unpackD]
    by_cases h : i < 2 ^ d
    · rw [List.getD_append _ _ _ _ (by rw [unpackD_length]; exact h), ih _ _ h,
        Tab.low_eq, modshift _ _ _ _ (by
          calc w * i + w = w * (i + 1) := by ring
            _ ≤ w * 2 ^ d := Nat.mul_le_mul_left _ h)]
    · rw [List.getD_append_right _ _ _ _ (by rw [unpackD_length]; omega), unpackD_length,
        ih _ _ (by rw [pow_succ] at hi; omega), ← Nat.shiftRight_add]
      congr 2
      rw [← Nat.mul_add]; congr 1; omega

lemma nlit_getD (s : ℕ) : Nlit.getD s 0 = if s < 2 * T + 1 then cnt s else 0 := by
  by_cases hs : s < 2 ^ 15
  · rw [← nlit_eq, unpackD_getD _ _ _ _ hs, pmfP_cnt,
      digit_sum 18 cnt (fun t => (cnt_le t).trans_lt (by norm_num))]
  · have hl : Nlit.length ≤ s := by rw [← nlit_eq, unpackD_length]; omega
    rw [List.getD_eq_default _ _ hl, if_neg (by unfold T at *; omega)]

end Hlaw

theorem specCounts : SpecCounts Nlit := by
  refine ⟨by rw [← nlit_eq, Hlaw.unpackD_length], fun s hs => ?_, fun F => ?_⟩
  · rw [Hlaw.nlit_getD, if_neg (by omega)]
  · rw [Hlaw.sum_F]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Hlaw.nlit_getD, if_pos (mem_range.1 hs), nsmul_eq_mul]

end Moulin.Proof.Renyi.H
