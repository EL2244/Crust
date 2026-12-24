import Common.Tools.Prog
import Graupel.Statement.Reductions.Draws
open Common
noncomputable section
namespace Graupel.Proof.Hops.Core
open Classical Finset Function Common
theorem image_add (A : Mat) (x y : Pair) : Common.image A (x + y) = Common.image A x + Common.image A y := by
  funext i
  simp only [Common.image, Mat.app, ringMul, modq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
  ring
theorem coin_false {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1) : Figures.coin r false = .ofReal (1 - r) := by
  change 1 - min (ENNReal.ofReal r) 1 = _
  rw [min_eq_left (ENNReal.ofReal_le_one.2 h), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
end Graupel.Proof.Hops.Core
