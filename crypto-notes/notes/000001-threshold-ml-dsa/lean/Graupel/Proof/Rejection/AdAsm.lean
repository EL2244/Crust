import Graupel.Proof.Rejection.AdSpec

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

namespace Asm

lemma bern {m : ℝ} (hm : 0 ≤ m) : ∀ k : ℕ, (1 - k * m) * (1 + m) ^ k ≤ 1
  | 0 => by simp
  | k + 1 => by
    have ih := bern hm k
    have h0 : 0 ≤ (1 + m) ^ k := by positivity
    have h1 : (1 - ((k : ℝ) + 1) * m) * (1 + m) ≤ 1 - k * m := by
      have : (0 : ℝ) ≤ (k + 1) * m ^ 2 := by positivity
      nlinarith
    push_cast
    calc (1 - ((k : ℝ) + 1) * m) * (1 + m) ^ (k + 1)
        = (1 - ((k : ℝ) + 1) * m) * (1 + m) * (1 + m) ^ k := by ring
      _ ≤ (1 - k * m) * (1 + m) ^ k := mul_le_mul_of_nonneg_right h1 h0
      _ ≤ 1 := ih

lemma xiSq_mono {n n' H k : ℕ} {β gb gam ψ1 ch la lam2 nk : ℝ} (hn : n ≤ n') (hβ : 0 ≤ β)
    (hgb : 0 ≤ gb) (hgam : 0 ≤ gam) (hla : 0 < la) (hl2 : 1 ≤ lam2) :
    xiSq n H k β gb gam ψ1 ch la lam2 nk ≤ xiSq n' H k β gb gam ψ1 ch la lam2 nk := by
  unfold xiSq
  have h1 : (1 + la) ^ n ≤ (1 + la) ^ n' := pow_le_pow_right₀ (by linarith) hn
  have h2 : lam2 ^ n ≤ lam2 ^ n' := pow_le_pow_right₀ hl2 hn
  have h3 : (n : ℝ) ≤ n' := by exact_mod_cast hn
  have h4 : 0 ≤ lam2 := by linarith
  gcongr

end Asm

end Mldsa.LawG.Ad
