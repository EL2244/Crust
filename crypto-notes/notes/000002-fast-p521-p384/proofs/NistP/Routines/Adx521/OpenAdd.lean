import NistP.Formulas.Shipped.DblSlopeLastFrame
import NistP.Formulas.Shipped.MaddTangentCommon
/-! # dbl-slope-last-frame and madd-tangent-common, at twice the scale, into the state of open_double -/
set_option linter.unusedVariables false
namespace NistP.Formulas.open_add

def prog : Slp where
  nIn := 7
  lines := [
    .sq (.var 0),  -- m = nu ^ 2
    .sub (.smul 2 (.var 7)) (.var 1),  -- U = 2 * m - T
    .add (.smul 12 (.var 7)) (.smul 12 (.var 8)),  -- X0 = 12 * m + 12 * U
    .smul 108 (.sub (.smul 2 (.sq (.var 2))) (.mul (.var 0) (.var 8))),  -- Y0 = 108 * (2 * h ^ 2 - nu * U)
    .smul 6 (.mul (.var 4) (.var 3)),  -- Z0 = 6 * (Z * Y)
    .sq (.var 11),  -- zz = Z0 ^ 2
    .sub (.mul (.var 5) (.var 12)) (.var 9),  -- H = x * zz - X0
    .sub (.mul (.mul (.var 6) (.var 11)) (.var 12)) (.var 10),  -- R = y * Z0 * zz - Y0
    .sq (.var 13),  -- HH = H ^ 2
    .mul (.var 13) (.var 15),  -- J = H * HH
    .mul (.var 9) (.var 15),  -- V = X0 * HH
    .sub (.sub (.sq (.var 14)) (.var 16)) (.smul 3 (.var 17)),  -- D = R ^ 2 - J - 3 * V
    .smul 4 (.add (.var 18) (.var 17)),  -- X1 = 4 * (D + V)
    .sub (.sub (.const 0) (.smul 8 (.mul (.var 14) (.var 18)))) (.smul 8 (.mul (.var 10) (.var 16))),  -- Y1 = 0 - 8 * (R * D) - 8 * (Y0 * J)
    .smul 2 (.mul (.var 13) (.var 11)),  -- Z1 = 2 * (H * Z0)
    .sq (.var 20),  -- h1 = Y1 ^ 2
    .sub (.smul 2 (.mul (.var 14) (.var 20))) (.smul 8 (.mul (.var 18) (.sub (.var 18) (.var 16)))),  -- nu1 = 2 * (R * Y1) - 8 * (D * (D - J))
    .smul 6 (.mul (.var 19) (.var 22))  -- T1 = 6 * (X1 * h1)
  ]
  outs := [23, 24, 22, 20, 21, 19]

theorem run {𝔽 : Type*} [CommRing 𝔽] (nu T h Y Z x y : 𝔽) : prog.eval [nu, T, h, Y, Z, x, y] =
    let m := nu ^ 2; let U := 2 * m - T; let X0 := 12 * m + 12 * U; let Y0 := 108 * (2 * h ^ 2 - nu * U); let Z0 := 6 * (Z * Y); let zz := Z0 ^ 2; let H := x * zz - X0; let R := y * Z0 * zz - Y0; let HH := H ^ 2; let J := H * HH; let V := X0 * HH; let D := R ^ 2 - J - 3 * V; let X1 := 4 * (D + V); let Y1 := 0 - 8 * (R * D) - 8 * (Y0 * J); let Z1 := 2 * (H * Z0); let h1 := Y1 ^ 2; let nu1 := 2 * (R * Y1) - 8 * (D * (D - J)); let T1 := 6 * (X1 * h1)
    [nu1, T1, h1, Y1, Z1, X1] := by
  simp [prog, Slp.eval, Slp.runLines, Expr.eval, pow_two]

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {a b nu T h Y Z x y F nu' T' h' Y' Z' X' : 𝔽}
    {P Q : Pt a b}
    (π_P : Rep.jacSlope P nu (nu ^ 2) (2 * nu ^ 2 - T) h Y (Z * F))
    (π_Q : Rep.jac Q x y F)
    (ε : prog.eval [nu, T, h, Y, Z, x, y] = [nu', T', h', Y', Z', X'])
    (ξ_0 : (2 : ℤ) • P ≠ 0)
    (ξ_1 : (-2 : ℤ) • P ≠ Q)
    (ξ_2 : (-2 : ℤ) • P ≠ -Q) :
    Rep.jacSlope ((-2 : ℤ) • P + Q : Pt a b) nu' (nu' ^ 2) (2 * nu' ^ 2 - T') h' Y' (Z' * F) ∧
    Rep.jac ((-2 : ℤ) • P + Q : Pt a b) X' Y' (Z' * F) := by
  obtain ⟨X0, Y0, Z0, e⟩ := dbl_slope_last_frame.shape nu (nu ^ 2) (2 * nu ^ 2 - T) h Y Z
  obtain ⟨u, v, p, z, eu, ev⟩ := dbl_slope_last_frame.correct h₂ h₃ π_P e ξ_0
  have q : Rep.jac ((-2 : ℤ) • P) X0 Y0 (-Z0 * F) := ⟨u, -v, by simpa using p.neg, by simpa using z, by rw [eu]; ring, by rw [ev]; ring⟩
  obtain ⟨X1, Y1, Z1, L, e'⟩ := madd_tangent_common.shape X0 Y0 (-Z0) x y
  obtain ⟨s, t, p', z', es, et, el⟩ := madd_tangent_common.correct h₂ h₃ q π_Q e' ξ_1 ξ_2
  refine dbl_slope_last_frame.lines e fun a1 a2 a3 => madd_tangent_common.lines e' fun zz H R HH J V D b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => ?_
  simp only [run, List.cons.injEq, and_true] at ε
  rw [show 12 * nu ^ 2 + 12 * (2 * nu ^ 2 - T) = X0 by rw [a1]; ring, show 108 * (2 * h ^ 2 - nu * (2 * nu ^ 2 - T)) = Y0 by rw [a2]; ring,
    show 6 * (Z * Y) = -Z0 by rw [a3]; ring, ← b1, ← b2, show y * -Z0 * zz - Y0 = R by rw [b3]; ring, ← b4, ← b5, ← b6,
    show R ^ 2 - J - 3 * V = D by rw [b8, b7]; ring, show 0 - 8 * (R * D) - 8 * (Y0 * J) = 8 * Y1 by rw [b9]; ring, show D + V = X1 by rw [b8]; ring, ← b10] at ε
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ε
  have y1 : Y1 = t * (Z1 * F) ^ 3 := mul_left_cancel₀ h₂ (by rw [et]; ring)
  have nz : 2 * Z1 * F ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero h₂ z'
  refine ⟨⟨s, t, p', nz, by rw [y1]; ring, ?_, rfl, rfl, by rw [es]; ring⟩, s, t, p', nz, by rw [es]; ring, by rw [y1]; ring⟩
  rw [es] at el
  linear_combination 16 * b11 - 16 * el

end NistP.Formulas.open_add
