import GyreHelped.Statement.Attempt
import Common.Ladder.Proof.Convolve
/-! # The masks are a widened key

Each coefficient of `m` is uniform on `[-292, 283]`, which has `576 = 9 · 64` values, and each coefficient of `-m'` is
uniform on `[-8, 9]`, which has `18 = 9 · 2`. So each is a key coefficient, uniform on `[-4, 4]`, plus an independent
multiple of nine. -/
noncomputable section
namespace GyreHelped
open Classical Function Common
open scoped ENNReal

/-- The widening, coefficient by coefficient. -/
theorem widening_eq : widening = indep₂ (fun _ => (fun x => 9 * x + -292 + 4) <$> interval 0 63)
    fun _ => (fun x => 9 * x + -8 + 4) <$> interval 0 1 := by
  unfold widening
  simp only [Ladder.indep₂_eq, Ladder.pmf_map, Ladder.each_map, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure,
    PMF.bind_map, PMF.map_comp]
  congr 1; funext u
  refine (PMF.bind_pure_comp _ _).trans ?_
  congr 1; funext u'
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_) <;> simp <;> ring

/-- The masks, coefficient by coefficient. -/
theorem maskKey_eq : maskKey = indep₂ (fun _ => interval (-292) 575) fun _ => interval (-8) 17 := by
  unfold maskKey indep₂; rw [Ladder.boxInt_eq, Ladder.boxInt_eq]

/-- **Widens.** The masks' law is the key's law convolved with the widening. -/
theorem widens : Widens := by
  unfold Widens
  rw [maskKey_eq, widening_eq, Ladder.key_eq, ← Ladder.indep₂_conv]
  simp only [← Ladder.interval_nine]
end GyreHelped
