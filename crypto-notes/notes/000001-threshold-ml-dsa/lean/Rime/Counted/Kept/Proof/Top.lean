import Rime.Counted.Kept.Proof.Chain.Check
import Rime.Counted.Kept.Proof.Claims.All
import Rime.Counted.Kept.Proof.Rows
import Rime.Counted.Proof.Top
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
/-- Rime's counted theorem for adversaries that keep states of a sponge. -/
theorem claims : Numbers.Claims := ⟨⟨claims_of parts, Counted.claims.1.2⟩, rows_hold⟩
end Rime.Counted.Kept
