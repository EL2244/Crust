import NistP.Formulas.Doubling.Repr
import NistP.Formulas.Repr
import NistP.Formulas.Slp
import Mathlib.Tactic.Ring
/-! # An entry at the scale F into the state of open_double, at twice the scale -/
set_option linter.unusedVariables false
namespace NistP.Formulas.open_start

def prog : Slp where
  nIn := 3
  lines := [
    .smul 8 (.var 1),  -- Y1 = 8 * y
    .sq (.var 3),  -- h1 = Y1 ^ 2
    .sub (.smul 24 (.sq (.sq (.var 2)))) (.smul 24 (.sq (.var 0))),  -- nu1 = 24 * (F ^ 2) ^ 2 - 24 * x ^ 2
    .smul 24 (.mul (.var 0) (.var 4)),  -- T1 = 24 * (x * h1)
    .const 2  -- Z1 = 2
  ]
  outs := [5, 6, 4, 3, 7]

theorem run {𝔽 : Type*} [CommRing 𝔽] (x y F : 𝔽) : prog.eval [x, y, F] =
    let Y1 := 8 * y; let h1 := Y1 ^ 2; let nu1 := 24 * (F ^ 2) ^ 2 - 24 * x ^ 2; let T1 := 24 * (x * h1); let Z1 := 2
    [nu1, T1, h1, Y1, Z1] := by
  simp [prog, Slp.eval, Slp.runLines, Expr.eval, pow_two]

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {b x y F nu' T' h' Y' Z' : 𝔽}
    {P : Pt (-3 : 𝔽) b}
    (π_P : Rep.jac P x y F)
    (ε : prog.eval [x, y, F] = [nu', T', h', Y', Z']) :
    Rep.jacSlope (P : Pt (-3 : 𝔽) b) nu' (nu' ^ 2) (2 * nu' ^ 2 - T') h' Y' (Z' * F) := by
  obtain ⟨s, t, p, z, rfl, rfl⟩ := π_P
  simp only [run, List.cons.injEq, and_true] at ε
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ε
  exact ⟨s, t, p, mul_ne_zero h₂ z, by ring, by ring, rfl, rfl, by ring⟩

end NistP.Formulas.open_start
