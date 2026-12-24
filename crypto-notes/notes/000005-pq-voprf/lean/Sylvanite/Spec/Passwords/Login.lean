import Sylvanite.Spec.Passwords.Common
/-! The tables of a server. -/
namespace Sylvanite.Pw.Login
open Final

/-! ### The server -/

/-- What the server's tables and clock say at one call: the cache of answers, the time, whether the quota
table is full, and the quota table. -/
structure Tables where
  seen : Bytes → Option Bytes
  now : ℕ
  full : Bool
  quota : Quota

end Sylvanite.Pw.Login
