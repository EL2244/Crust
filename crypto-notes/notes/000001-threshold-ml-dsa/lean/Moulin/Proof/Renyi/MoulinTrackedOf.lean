import Moulin.Proof.Renyi.Ad
import Moulin.Proof.Renyi.HClose2Chk

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

lemma pow_le_of_small {s x y k : ℝ} {Q a : ℕ} (hs : 0 ≤ s) (h1 : s ≤ 1 + x) (h2 : x * Q ≤ a * y)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hk : 1 + y + y ^ 2 ≤ k) : s ^ Q ≤ k ^ a := by
  have e1 : s ≤ Real.exp x := h1.trans (by linarith [Real.add_one_le_exp x])
  have e2 : Real.exp y ≤ k := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
    linarith [(abs_le.1 h).2]
  calc s ^ Q ≤ Real.exp x ^ Q := pow_le_pow_left₀ hs e1 _
    _ = Real.exp (Q * x) := (Real.exp_nat_mul x Q).symm
    _ ≤ Real.exp (a * y) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp y ^ a := Real.exp_nat_mul y a
    _ ≤ k ^ a := pow_le_pow_left₀ (Real.exp_pos _).le e2 _

theorem moulin_tracked_numbers {nb M : ℕ} (hM : M ≤ 2 ^ 64) :
    ENNReal.ofReal ((H2.Cl.s0q : ℝ) ^ min nb M * (H2.Cl.sigq : ℝ) ^ M) ^ (1 / ((512 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (1039 / 1000) ∧
      ((min nb M : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H2.Cl.epsq : ℝ) ≤ ENNReal.ofReal (1 / 2 ^ 134) := by
  have a1 : (1 : ℝ) ≤ H2.Cl.s0q := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.s0q)
  have a2 : (1 : ℝ) ≤ H2.Cl.sigq := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.sigq)
  have a3 : (H2.Cl.s0q : ℝ) * H2.Cl.sigq ≤ 1 + 96 / 5 / 2 ^ 64 := by
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : H2.Cl.s0q * H2.Cl.sigq ≤ 1 + 96 / 5 / 2 ^ 64)
    push_cast at this; exact this
  have a4 : (2 : ℝ) ^ 64 * H2.Cl.epsq ≤ 1 / 2 ^ 134 := by
    have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : 2 ^ 64 * H2.Cl.epsq ≤ 1 / 2 ^ 134)
    push_cast at this; exact this
  obtain ⟨b1, b2⟩ := factor_le (eps := (H2.Cl.epsq : ℝ)) (k := 1039 / 1000) (a := 512) (nb := nb)
    (by norm_num) a1 a2 (by norm_num) hM
    (pow_le_of_small (y := 3 / 80) (by positivity) a3 (by push_cast; norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  refine ⟨b1, b2.trans ?_⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact a4)

end Moulin.Proof.Renyi.Ad
