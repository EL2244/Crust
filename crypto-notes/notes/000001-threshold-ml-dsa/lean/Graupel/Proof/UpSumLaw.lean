import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.FloodSum
import Graupel.Statement.Reductions.Ciphertexts
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Sign (Engine Top)
open Graupel.NoiseDraw (bits)
open scoped ENNReal
variable {E : Engine} {S : Setup E} {P : Finset Party} {k : SmudgeStep}

theorem sum_hon {β : Type} [AddCommMonoid β] (f : Party → β) : ∑ a, f (S.hon P a) = ∑ j ∈ P \ S.bad, f j := by
  rw [← sum_coe_sort (P \ S.bad)]; exact ((P \ S.bad).orderIsoOfFin rfl).toEquiv.sum_comp fun j => f j
theorem modulus_pos (k : SmudgeStep) : (0 : ℝ) < modulus k := by cases k <;> norm_num [modulus, q]
theorem wrapped_add {N : ℕ} [NeZero N] {s : ℝ} (hs : s ≠ 0) (V : ℝ) (t : ℤ) :
    wrappedDraw N s (V + t / 2 ^ 11) = (wrappedDraw N s V).map (· + t) := by
  simp only [wrappedDraw, PMF.map_bind, wireDraw, Flood.gauss_add hs]
  exact congrArg _ (funext fun w => congrArg _ (by ring))

end Graupel.Proof.Up.Sums
