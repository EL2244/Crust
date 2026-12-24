import Sylvanite.Spec.Code.ZqDefs
import Sylvanite.Gen.T.Rs
import Mathlib.Tactic
/-! A default value of `rs.TwW W`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Rs
variable {W : Usize}
instance : Inhabited (rs.TwW W) := ⟨⟨default, default⟩⟩

end Sylvanite.Impl.Rs
