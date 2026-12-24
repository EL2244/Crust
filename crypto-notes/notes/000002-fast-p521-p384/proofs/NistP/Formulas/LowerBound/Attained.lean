import NistP.Formulas.LowerBound.Seven
import NistP.Formulas.Doubling.DblTangent4m3s
import NistP.Formulas.Doubling.DblTangent4m4s

/-!
# The formulas of the catalogue against the bounds

The results of `dbl-tangent-4m3s` and `dbl-tangent-4m4s` are the targets of `NistP.Formulas.LowerBound.Seven`, and their
programs have seven and eight multiplications. So the first attains `seven_le`.
-/
namespace NistP.LowerBound

open MvPolynomial

variable {K : Type*} [Field K]

local notation "x" => (X 0 : B _)
local notation "n" => (X 1 : B _)
local notation "l" => (X 2 : B _)
local notation "z" => (X 3 : B _)

/-- STATUS: The program of `dbl-tangent-4m3s` computes `X', N', N Z, L'` from free `X, N, Z, L` and has seven
multiplications and squarings. -/
theorem tangent_seven : Formulas.dbl_tangent_4m3s.prog.eval [(x : B K), n, z, l] =
    [dblX x n l, dblN x n l, n * z, dblL x n l] ∧ slpProducts Formulas.dbl_tangent_4m3s.prog = 7 := by
  refine ⟨?_, by decide⟩
  simp [Formulas.dbl_tangent_4m3s.prog, Slp.eval, Slp.runLines, Expr.eval, dblX, dblN, dblL]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- STATUS: The program of `dbl-tangent-4m4s` computes the same four values and has eight multiplications and
squarings. -/
theorem tangent_eight : Formulas.dbl_tangent_4m4s.prog.eval [(x : B K), n, z, l] =
    [dblX x n l, dblN x n l, n * z, dblL x n l] ∧ slpProducts Formulas.dbl_tangent_4m4s.prog = 8 := by
  refine ⟨?_, by decide⟩
  simp [Formulas.dbl_tangent_4m4s.prog, Slp.eval, Slp.runLines, Expr.eval, dblX, dblN, dblL]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end NistP.LowerBound
