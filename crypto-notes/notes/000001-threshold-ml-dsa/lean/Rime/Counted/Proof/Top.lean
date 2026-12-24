import Rime.Counted.Proof.Claims.All
import Rime.Counted.Proof.Join.Check
import Rime.Counted.Proof.Rows
open Rime.Counted.Numbers
namespace Rime.Counted
/-- Rime's counted theorem. -/
theorem claims : Numbers.Claims := ⟨claims_of Join.parts, rows_hold⟩
end Rime.Counted
