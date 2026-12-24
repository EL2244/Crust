import Common.Hops.Proof.RenyiBase
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Shared.Gauss.Core
open Classical Function Common
open scoped ENNReal
variable {I Q α β γ σ Z : Type} {a : ℝ}

abbrev xp (x : ℝ) : ℝ≥0∞ := .ofReal (Real.exp x)
theorem xp_add (x y : ℝ) : xp (x + y) = xp x * xp y := by rw [xp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem xp_zero : xp 0 = 1 := by simp [xp]
theorem xp_mono {x y : ℝ} (h : x ≤ y) : xp x ≤ xp y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem xp_le_one {x : ℝ} (h : x ≤ 0) : xp x ≤ 1 := xp_zero ▸ xp_mono h
theorem xp_pow (x : ℝ) (n : ℕ) : xp x ^ n = xp (n * x) := by
  rw [xp, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

theorem moment_xp {P P' : PMF β} {x y : ℝ} (h : moment a P P' 1 ≤ xp x) (l : x + y ≤ 0) :
    moment a P P' (fun _ => xp y) ≤ 1 := by
  rw [Moment.moment_const]; exact (mul_le_mul_left h _).trans (xp_add x y ▸ xp_le_one l)

end Shared.Gauss.Core
