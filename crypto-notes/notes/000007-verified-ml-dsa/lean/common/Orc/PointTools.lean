import Orc.PointMass
import Orc.Route
import Problems.Filter.Block
/-! The chance a uniform draw hits one point of Y, and uniform draws of products. -/
namespace MlDsa.Cover
open Skel
open Skel.Prog Skel.Dist MlDsa.Spec Classical
open Problems (Y Env Rho bytesOf upd tab unifT)
variable (E : Env)

theorem pr_Y (y : Y) : (unif uY).Pr (fun y' => decide (y' = y)) ≤ pY :=
  Rat.le_trans (le_of_eq' (E_congr _ fun _ => congrArg ind (Problems.PF.dec_irrel _ _ _))) (Problems.PF.y_point y)
theorem unifT_prod {A B : Type} [FinSum.FinT A] [FinSum.FinT B] (G : A × B → Rat) :
    (unifT (A × B)).E G = (unifT A).E fun a => (unifT B).E fun b => G (a, b) := by
  show (unif (FinSum.pairs (FinSum.univ A) (FinSum.univ B))).E G = (unif (FinSum.univ A)).E fun a => (unif (FinSum.univ B)).E fun b => G (a, b)
  simp only [E_unif, FinSum.length_pairs, lsum_mul_left]
  simp only [FinSum.pairs, lsum_flatMap, lsum_map, Rat.natCast_mul, Rat.inv_mul_rev]
  grind
end MlDsa.Cover
