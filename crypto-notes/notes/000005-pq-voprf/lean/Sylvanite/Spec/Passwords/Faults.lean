import Sylvanite.Spec.Passwords.Limit
/-! Failures of a step. -/
namespace Sylvanite.Pw.Faults
open Final Limit

/-- An error of the protocol, or `none` for a failure of the host. -/
abbrev Fail := Option Err

end Sylvanite.Pw.Faults
