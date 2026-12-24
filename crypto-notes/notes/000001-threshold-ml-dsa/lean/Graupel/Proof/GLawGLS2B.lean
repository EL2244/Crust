import Graupel.Proof.GLawGLStepBase
import Graupel.Proof.GLawGLStepM

open Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP

lemma kap_le2 {S S' gb cb zs ρ0 η ρ1 zh θ ε Smax t1 Kx l3 : ℝ} {N : ℕ} (hN : 1 ≤ N) (hgb : 0 < gb)
    (hcb0 : 0 ≤ cb) (hcb : cb < 1) (hzs : 0 ≤ zs) (hz : zs < 1 - cb) (hθ : 0 < θ) (hε : 0 < ε) (hKx : 0 ≤ Kx)
    (hl3 : 0 ≤ l3) (hr : gb * Real.exp t1 < 1) :
    ((1 + 1 / ε) * ρ0 ^ 2 + (1 + ε) * (η ^ 2 * S' ^ 2) + (if Smax < S then ρ1 ^ 2 else 0)) *
        (gb * Real.exp S + (1 + 1 / θ) * min (gb * Real.exp S) cb ^ 2 /
          (1 - min (gb * Real.exp S) cb - zs)) + (1 + θ) * zh ^ 2 / (1 - cb - zs) ≤
      (1 + 1 / ε) * ρ0 ^ 2 * Fam gb cb zs (1 + 1 / θ) t1 Kx S N +
        (1 + ε) * η ^ 2 * Fam gb cb zs (1 + 1 / θ) t1 Kx S N * S' ^ 2 +
        ρ1 ^ 2 * Real.exp (-(l3 * Smax)) * (gb * Real.exp ((l3 + 1) * S) +
          (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) * Real.exp (l3 * S)) +
        (1 + θ) * zh ^ 2 / (1 - cb - zs) := by
  have hK : 1 ≤ 1 + 1 / θ := by have := one_div_pos.2 hθ; linarith
  set B := gb * Real.exp S + (1 + 1 / θ) * min (gb * Real.exp S) cb ^ 2 /
    (1 - min (gb * Real.exp S) cb - zs) with hBd
  have hB := B_le (t1 := t1) (Kx := Kx) (S := S) hN hgb hcb0 hcb hzs hz hK hKx hr
  rw [← hBd] at hB
  have hq : 0 < 1 - cb - zs := by linarith
  have hMc : min (gb * Real.exp S) cb ≤ cb := min_le_right _ _
  have hM0 : 0 ≤ min (gb * Real.exp S) cb := le_min (by positivity) hcb0
  have hB0 : 0 ≤ B := by
    have : 0 < 1 - min (gb * Real.exp S) cb - zs := by linarith
    have := hK; positivity
  have hρ : (1 + 1 / ε) * ρ0 ^ 2 * B ≤ (1 + 1 / ε) * ρ0 ^ 2 * Fam gb cb zs (1 + 1 / θ) t1 Kx S N :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hη' : (1 + ε) * η ^ 2 * S' ^ 2 * B ≤ (1 + ε) * η ^ 2 * Fam gb cb zs (1 + 1 / θ) t1 Kx S N * S' ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ (1 + ε) * η ^ 2 * S' ^ 2)]
  have h3 : (if Smax < S then ρ1 ^ 2 else 0) * B ≤ ρ1 ^ 2 * Real.exp (-(l3 * Smax)) *
      (gb * Real.exp ((l3 + 1) * S) + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) * Real.exp (l3 * S)) := by
    split
    · rename_i h
      have hBc : B ≤ gb * Real.exp S + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) := by
        rw [hBd]
        have k := frac_mono hM0 hMc (by linarith : cb + zs < 1)
        have : (1 + 1 / θ) * min (gb * Real.exp S) cb ^ 2 / (1 - min (gb * Real.exp S) cb - zs) =
            (1 + 1 / θ) * (min (gb * Real.exp S) cb ^ 2 / (1 - min (gb * Real.exp S) cb - zs)) := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left k (by linarith : (0:ℝ) ≤ 1 + 1 / θ)]
      have he : 1 ≤ Real.exp (l3 * (S - Smax)) := Real.one_le_exp (mul_nonneg hl3 (by linarith))
      have e1 : Real.exp (-(l3 * Smax)) * (gb * Real.exp ((l3 + 1) * S) +
          (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) * Real.exp (l3 * S)) =
          Real.exp (l3 * (S - Smax)) * (gb * Real.exp S + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) := by
        have a1 : Real.exp (-(l3 * Smax)) * Real.exp ((l3 + 1) * S) = Real.exp (l3 * (S - Smax)) * Real.exp S := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have a2 : Real.exp (-(l3 * Smax)) * Real.exp (l3 * S) = Real.exp (l3 * (S - Smax)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination gb * a1 + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) * a2
      have hc0 : 0 ≤ gb * Real.exp S + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) := by
        have := hK; have : 0 ≤ cb ^ 2 / (1 - cb - zs) := div_nonneg (sq_nonneg _) hq.le
        positivity
      have k2 : B ≤ Real.exp (l3 * (S - Smax)) * (gb * Real.exp S + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs))) :=
        hBc.trans (le_mul_of_one_le_left hc0 he)
      rw [mul_assoc (ρ1 ^ 2), e1]
      nlinarith [mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ ρ1 ^ 2)]
    · simp only [zero_mul]
      have : 0 ≤ gb * Real.exp ((l3 + 1) * S) + (1 + 1 / θ) * (cb ^ 2 / (1 - cb - zs)) * Real.exp (l3 * S) := by
        have := hK; have : 0 ≤ cb ^ 2 / (1 - cb - zs) := div_nonneg (sq_nonneg _) hq.le
        positivity
      positivity
  have e : ((1 + 1 / ε) * ρ0 ^ 2 + (1 + ε) * (η ^ 2 * S' ^ 2) + (if Smax < S then ρ1 ^ 2 else 0)) * B =
      (1 + 1 / ε) * ρ0 ^ 2 * B + (1 + ε) * η ^ 2 * S' ^ 2 * B + (if Smax < S then ρ1 ^ 2 else 0) * B := by ring
  rw [e]
  linarith

end Mldsa.LawG.Lb.LStepP
