import Aggregate.Outer.Statement.BaseField

open Finset Polynomial

namespace Aggregate.Circuit.RingSwitch

instance fact192 : Fact (Irreducible (X ^ 3 + X + 1 : K64[X])) := ⟨e192_irreducible⟩
instance fact256 : Fact (Irreducible (X ^ 4 + X ^ 3 + C (xK + 1) * X + 1 : K64[X])) := ⟨e256_irreducible⟩

end Aggregate.Circuit.RingSwitch
