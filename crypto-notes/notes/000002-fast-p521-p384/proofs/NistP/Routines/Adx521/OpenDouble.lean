import NistP.Formulas.Doubling.DblSlope3m4s
/-! # dbl-slope-3m4s at a scale F, cut before the square of nu: the state has T = 2 nu² - U -/
set_option linter.unusedVariables false
namespace NistP.Formulas.open_double

def prog : Slp where
  nIn := 5
  lines := [
    .sq (.var 0),  -- m = nu ^ 2
    .sub (.smul 2 (.var 5)) (.var 1),  -- U = 2 * m - T
    .sq (.var 6),  -- s = U ^ 2
    .add (.add (.smul 2 (.mul (.add (.add (.var 6) (.var 0)) (.smul 2 (.var 2))) (.sub (.sub (.smul 2 (.var 2)) (.var 6)) (.var 0)))) (.smul 2 (.var 5))) (.smul 2 (.var 7)),  -- Y1 = 2 * ((U + nu + 2 * h) * (2 * h - U - nu)) + 2 * m + 2 * s
    .sq (.var 8),  -- h1 = Y1 ^ 2
    .sub (.sub (.sub (.sq (.add (.var 8) (.var 0))) (.smul 2 (.var 7))) (.var 5)) (.var 9),  -- nu1 = (Y1 + nu) ^ 2 - 2 * s - m - h1
    .mul (.var 9) (.add (.smul 8 (.var 5)) (.smul 8 (.var 6))),  -- T1 = h1 * (8 * m + 8 * U)
    .smul 2 (.mul (.var 4) (.var 3))  -- Z1 = 2 * (Z * Y)
  ]
  outs := [10, 11, 9, 8, 12]

theorem run {𝔽 : Type*} [CommRing 𝔽] (nu T h Y Z : 𝔽) : prog.eval [nu, T, h, Y, Z] =
    let m := nu ^ 2; let U := 2 * m - T; let s := U ^ 2; let Y1 := 2 * ((U + nu + 2 * h) * (2 * h - U - nu)) + 2 * m + 2 * s; let h1 := Y1 ^ 2; let nu1 := (Y1 + nu) ^ 2 - 2 * s - m - h1; let T1 := h1 * (8 * m + 8 * U); let Z1 := 2 * (Z * Y)
    [nu1, T1, h1, Y1, Z1] := by
  simp [prog, Slp.eval, Slp.runLines, Expr.eval, pow_two]

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {a b nu T h Y Z F nu' T' h' Y' Z' : 𝔽}
    {P : Pt a b}
    (π_P : Rep.jacSlope P nu (nu ^ 2) (2 * nu ^ 2 - T) h Y (Z * F))
    (ε : prog.eval [nu, T, h, Y, Z] = [nu', T', h', Y', Z'])
    (ξ_0 : (2 : ℤ) • P ≠ 0) :
    Rep.jacSlope ((-2 : ℤ) • P : Pt a b) nu' (nu' ^ 2) (2 * nu' ^ 2 - T') h' Y' (Z' * F) := by
  obtain ⟨n, m, u, k, y, z, x, e⟩ := dbl_slope_3m4s.shape nu (nu ^ 2) (2 * nu ^ 2 - T) h Y (Z * F)
  have q := (dbl_slope_3m4s.correct h₂ h₃ π_P e ξ_0).1
  refine dbl_slope_3m4s.lines e fun s es ey ek en em _ eu ez => ?_
  simp only [run, List.cons.injEq, and_true] at ε
  obtain ⟨e1, e2, e3, e4, e5⟩ := ε
  obtain rfl : Y' = y := by rw [← e4, ey, es]; ring
  rw [e4] at e1 e2 e3
  obtain rfl : h' = k := by rw [← e3, ek]
  obtain rfl : nu' = n := by rw [← e1, en, es, ek]
  convert q using 1
  · exact em.symm
  · rw [eu, em, ← e2, ek]; ring
  · rw [ez, ← e5]; ring

end NistP.Formulas.open_double
