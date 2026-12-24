import Sylvanite.Spec.SuiteId
import Sylvanite.Gen.Suites
namespace Sylvanite.SuiteId

/-- The constants in code/core/src/suites.rs. -/
@[reducible] protected def rust : SuiteId → sylvanite_core.params.Suite
  | .P192T => sylvanite_core.suites.P192T | .V192 => sylvanite_core.suites.V192 | .V192T => sylvanite_core.suites.V192T | .B192 => sylvanite_core.suites.B192

end Sylvanite.SuiteId
