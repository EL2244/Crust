import Mathlib
import Common.Basic
open Common

open Matrix Finset Polynomial

namespace Shared.MldsaGraupel.Gadget.Fresh

instance instFactPrimeQ : Fact q.Prime := ⟨by norm_num [q]⟩

end Shared.MldsaGraupel.Gadget.Fresh
