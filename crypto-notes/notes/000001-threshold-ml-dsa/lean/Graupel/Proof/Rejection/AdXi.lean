import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad.XiP

lemma assemble {L' P' lam2 la cg cn m' g E0 Nj N0 S aE rE aS rS aN rN : ℝ} (hL' : 0 ≤ L') (hP'1 : 1 ≤ P')
    (hlam : 1 ≤ lam2) (hla : 0 ≤ la) (hcg : 0 ≤ cg) (hcn : 0 ≤ cn) (hm' : 0 ≤ m') (hNj : 0 ≤ Nj)
    (hN0 : 0 ≤ N0) (hS : 0 ≤ S)
    (bE : g * aE + (1 - g) * rE ≤ (1 + la) * E0 + cg * Nj + cn * N0)
    (bS : g * aS + (1 - g) * rS ≤ lam2 * S) (bN : g * aN + (1 - g) * rN ≤ lam2 * N0) :
    g * (L' * (aE + P' * (cg * aS + m' * (cn * aN)))) + (1 - g) * (L' * (rE + P' * (cg * rS + m' * (cn * rN)))) ≤
      1 * (L' * (1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0)))) := by
  have hP'0 : 0 ≤ P' := by linarith
  have e : g * (L' * (aE + P' * (cg * aS + m' * (cn * aN)))) + (1 - g) * (L' * (rE + P' * (cg * rS + m' * (cn * rN)))) =
      L' * ((g * aE + (1 - g) * rE) + P' * cg * (g * aS + (1 - g) * rS) + P' * m' * cn * (g * aN + (1 - g) * rN)) := by
    ring
  rw [e]
  have c1 := mul_le_mul_of_nonneg_left bS (mul_nonneg hP'0 hcg)
  have c2 := mul_le_mul_of_nonneg_left bN (mul_nonneg (mul_nonneg hP'0 hm') hcn)
  have hPl : 1 ≤ P' * lam2 := one_le_mul_of_one_le_of_one_le hP'1 hlam
  have hL : 1 ≤ 1 + la := by linarith
  have hLP : 1 ≤ (1 + la) * (P' * lam2) := one_le_mul_of_one_le_of_one_le hL hPl
  have d1 : cg * Nj ≤ (1 + la) * (P' * lam2) * (cg * Nj) := le_mul_of_one_le_left (mul_nonneg hcg hNj) hLP
  have d2 : cn * N0 ≤ (1 + la) * (P' * lam2) * (cn * N0) := le_mul_of_one_le_left (mul_nonneg hcn hN0) hLP
  have hX : 0 ≤ P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0) := by
    have : 0 ≤ lam2 := by linarith
    positivity
  have d3 : P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0) ≤
      (1 + la) * (P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0)) := le_mul_of_one_le_left hX hL
  have inner : (g * aE + (1 - g) * rE) + P' * cg * (g * aS + (1 - g) * rS) + P' * m' * cn * (g * aN + (1 - g) * rN) ≤
      (1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0))) := by
    have eR : (1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0))) =
        (1 + la) * E0 + (1 + la) * (P' * lam2) * (cg * Nj) + (1 + la) * (P' * lam2) * (cn * N0) +
          (1 + la) * (P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0)) := by ring
    rw [eR]
    linarith
  calc L' * ((g * aE + (1 - g) * rE) + P' * cg * (g * aS + (1 - g) * rS) + P' * m' * cn * (g * aN + (1 - g) * rN))
      ≤ L' * ((1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0)))) :=
        mul_le_mul_of_nonneg_left inner hL'
    _ = _ := by ring

end Mldsa.LawG.Ad.XiP
