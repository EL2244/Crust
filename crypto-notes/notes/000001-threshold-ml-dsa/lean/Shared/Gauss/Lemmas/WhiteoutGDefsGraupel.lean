import Mathlib

open scoped ENNReal BigOperators Classical Matrix

namespace Shared.MldsaGraupel.WhiteoutG

noncomputable def run {S : Type} (step : S → PMF S) (init : PMF S) : ℕ → PMF S
  | 0 => init
  | n + 1 => (run step init n).bind step

end Shared.MldsaGraupel.WhiteoutG
