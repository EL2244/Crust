import Mathlib

open Matrix Finset Polynomial

namespace Rime.Counted.Library.Prime

abbrev Q : ℕ := 8380417

instance : Fact Q.Prime := ⟨by norm_num [Q]⟩

end Rime.Counted.Library.Prime
