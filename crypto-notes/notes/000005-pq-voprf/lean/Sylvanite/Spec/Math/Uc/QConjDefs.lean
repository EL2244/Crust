import Sylvanite.Spec.Math.Quantum.Alg
import Sylvanite.Spec.Lemmas.Math.Quantum.Extract
/-!
The fixed keys `Ren.Fixed`, lists of references with optional keys, for renaming the inputs of one oracle under the
database of another.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {Ref Key : Type}
namespace Ren
/-- The fixed keys. -/
abbrev Fixed (Ref Key : Type) := List (Ref × Option Key)

end Ren

end Sylvanite.Quantum
