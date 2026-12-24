import Nunatak.Statement.Online
import Common.Ladder.Proof.Convolve
/-! # The masks are a widened key

Each coefficient of the mask `m` is uniform on `[-171, 170]`, and each coefficient of `-m'` is uniform on `[-8, 9]`. The first
range has `342 = 9 · 38` values and the second `18 = 9 · 2`, so each is the sum of a key coefficient, uniform on `[-4, 4]`,
and an independent multiple of nine. -/
noncomputable section
namespace Nunatak
open Classical Function Common
open scoped ENNReal

/-- Negating a uniform draw from an interval gives a uniform draw from the mirrored interval. -/
theorem interval_neg (lo : ℤ) (w : ℕ) : (interval lo w).map (fun x => -x) = interval (-lo - w) w := by
  unfold interval
  simp only [Ladder.pmf_map]
  conv_rhs => rw [← Ladder.unif_map_equiv (Fin.revPerm (n := w + 1))]
  simp only [PMF.map_comp]
  congr 1; funext v
  have := v.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The widening, coefficient by coefficient. -/
theorem widening_eq : widening = indep₂ (fun _ => (fun x => 9 * x + -171 + 4) <$> interval 0 37)
    fun _ => (fun x => 9 * x + -8 + 4) <$> interval 0 1 := by
  unfold widening
  simp only [Ladder.indep₂_eq, Ladder.pmf_map, Ladder.each_map, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure,
    PMF.bind_map, PMF.map_comp]
  congr 1; funext u
  refine (PMF.bind_pure_comp _ _).trans ?_
  congr 1; funext u'
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_) <;> simp <;> ring

/-- The masks, as a draw of `m` on `[-171, 170]` and of `m'` on `[-9, 8]`, with `m'` negated. -/
theorem maskKey_eq : maskKey =
    (do pure (← boxInt 5 (-171) 341, ← boxInt 6 (-9) 17) : PMF Pair).map (fun m : Pair => (m.1, -m.2)) := by
  unfold maskKey boxInt
  simp only [Ladder.pmf_map, Ladder.pmf_bind, Ladder.pmf_pure, Ladder.unif_prod, PMF.map_bind, PMF.bind_map,
    PMF.map_comp]
  refine congrArg (PMF.bind (unif (Vec 5 (Fin 342)))) (funext fun a => ?_)
  simp only [Function.comp, PMF.map_bind, PMF.pure_map]
  refine (PMF.bind_pure_comp _ _).symm.trans ?_
  refine congrArg (PMF.bind (unif (Vec 6 (Fin 18)))) (funext fun b => ?_)
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun k => ?_)) <;> simp [maskOf, mask'Of] <;> ring

/-- **The masks are a widened key.** A key coefficient plus a multiple of nine covers each mask range once. -/
theorem widens : Widens := by
  unfold Widens
  rw [maskKey_eq, widening_eq, Ladder.key_eq, ← Ladder.indep₂_conv]
  simp only [← Ladder.interval_nine]
  have e := Ladder.each_map (6 * 256) (fun _ => interval (-9) 17) fun _ x => -x
  simp only [interval_neg] at e
  simp only [Ladder.indep₂_eq, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure, PMF.map_bind, PMF.pure_map]
  congr 1; funext u
  rw [show (-8 : ℤ) = - -9 - (17 : ℕ) by norm_num, e, PMF.map_comp]
  exact PMF.bind_pure_comp _ _
end Nunatak
