import Mathlib

open scoped ENNReal BigOperators
open Polynomial

namespace Shared.Mldsa.Mask

section MLDSA65

instance factPrimeQ : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

end MLDSA65

end Shared.Mldsa.Mask
