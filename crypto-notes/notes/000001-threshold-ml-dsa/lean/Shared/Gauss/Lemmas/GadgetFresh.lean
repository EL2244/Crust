import Mathlib
import Common.Basic
open Common

open Matrix Finset Polynomial

namespace Shared.Mldsa.Gadget.Fresh

instance : Fact q.Prime := ⟨by norm_num [q]⟩

end Shared.Mldsa.Gadget.Fresh
