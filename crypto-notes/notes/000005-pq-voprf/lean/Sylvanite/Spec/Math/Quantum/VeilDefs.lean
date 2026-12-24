import Sylvanite.Spec.Lemmas.Math.Quantum.Equiv
/-!
A program stopped at its call number `i` among those of positive weight, which it returns, and the measurement in the
basis.
-/
open ENNReal
namespace Sylvanite.Quantum
/-- The program with its call number `i` among those of positive weight returned, not made. -/
def stopAt {X α : Type} {RX : X → Type} (w : X → ℕ) : Comp X RX α → ℕ → Comp X RX (Option X)
  | .pure _, _ => .pure none
  | .sample p k, i => .sample p fun b => stopAt w (k b) i
  | .query x k, i => if w x = 0 then .query x fun r => stopAt w (k r) i else
    match i with
    | 0 => .pure (some x)
    | i + 1 => .query x fun r => stopAt w (k r) i

/-- The measurement in the basis. -/
noncomputable def Instr.readOut (W : Type) [Fintype W] [DecidableEq W] : Instr W where
  n := Fintype.card W
  K i := Matrix.diagonal fun w => if Fintype.equivFin W w = i then 1 else 0
  sum := by
    ext v w
    by_cases h : v = w <;>
      simp [Matrix.sum_apply, Matrix.diagonal_mul_diagonal, Matrix.one_apply, h]

end Sylvanite.Quantum
