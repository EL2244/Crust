import Stateless.Statement.Attempt
import Nunatak.Proof.Widens
/-! # The masks are a widened key

Each coefficient of the mask `m` is uniform on `[-126, 125]`, and each coefficient of `-m'` is uniform on `[-8, 9]`. The first
range has `252 = 9 · 28` values and the second `18 = 9 · 2`, so each is the sum of a key coefficient, uniform on `[-4, 4]`,
and an independent multiple of nine. The dither of an attempt piece is drawn beside the masks and not read. -/
noncomputable section
namespace Stateless
open Classical Function Common
open scoped ENNReal

/-- The widening, coefficient by coefficient. -/
theorem widening_eq : widening = indep₂ (fun _ => (fun x => 9 * x + -126 + 4) <$> interval 0 27)
    fun _ => (fun x => 9 * x + -8 + 4) <$> interval 0 1 := by
  unfold widening
  simp only [Ladder.indep₂_eq, Ladder.pmf_map, Ladder.each_map, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure,
    PMF.bind_map, PMF.map_comp]
  congr 1; funext u
  refine (PMF.bind_pure_comp _ _).trans ?_
  congr 1; funext u'
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_) <;> simp <;> ring

/-- The masks, as a draw of `m` on `[-126, 125]` and of `m'` on `[-9, 8]`, with `m'` negated. -/
theorem maskKey_eq : maskKey =
    (do pure (← boxInt 5 (-126) 251, ← boxInt 6 (-9) 17) : PMF Pair).map (fun m : Pair => (m.1, -m.2)) := by
  unfold maskKey boxInt
  simp only [Ladder.pmf_map, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.unif_prod, PMF.map_bind, PMF.bind_map,
    PMF.map_comp]
  refine congrArg (PMF.bind (unif (Vec 5 (Fin 252)))) (funext fun a => ?_)
  simp only [Function.comp, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind (unif (Vec 6 (Fin 18)))) (funext fun b => ?_)
  rw [show ((fun p : AttemptPiece => (maskOf p, -mask'Of p)) ∘ (fun x => (a, x)) ∘ fun x => (b, x)) =
    Function.const _ ((maskOf (a, b, 0), -mask'Of (a, b, 0)) : Pair) from rfl, PMF.map_const]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun k => ?_)) <;> simp [maskOf, mask'Of] <;> ring

/-- **The masks are a widened key.** A key coefficient plus a multiple of nine covers each mask range once. -/
theorem widens : Widens := by
  unfold Widens
  rw [maskKey_eq, widening_eq, Ladder.key_eq, ← Ladder.indep₂_conv]
  simp only [← Ladder.interval_nine]
  have e := Ladder.each_map (6 * 256) (fun _ => interval (-9) 17) fun _ x => -x
  simp only [Nunatak.interval_neg] at e
  simp only [Ladder.indep₂_eq, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure, PMF.map_bind, PMF.pure_map]
  congr 1; funext u
  rw [show (-8 : ℤ) = - -9 - (17 : ℕ) by norm_num, e, PMF.map_comp]
  exact PMF.bind_pure_comp _ _
end Stateless
