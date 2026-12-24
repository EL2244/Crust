import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Ext
import Sylvanite.Spec.Code.RingDefs
import Sylvanite.Spec.Nizk.Wire
import Sylvanite.Spec.Lemmas.Math.Nizk.KeyRel
import Sylvanite.Gen.T.Params
/-!
Helpers for the key proof: `first₁` and `first₂`, the first elements of groups 1 and 2, and an `Inhabited` instance
for `params.Group`.
-/
open Aeneas Aeneas.Std sylvanite_core Finset
namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout

variable {P : Params}

/-- The first element of groups 1 and 2. -/
abbrev first₁ (P : Params) : ℕ := P.n * ((P.e + 1) * P.m) + P.n * ((P.e + 1) * P.m)
abbrev first₂ (P : Params) : ℕ := first₁ P + P.m * ((P.e + 1) * P.m)

deriving instance Inhabited for params.Group

end Sylvanite.Impl
