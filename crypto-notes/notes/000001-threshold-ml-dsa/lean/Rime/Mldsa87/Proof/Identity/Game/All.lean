import Rime.Mldsa87.Proof.Closed.All
import Rime.Mldsa87.Proof.Identity.Game.Closed
import Rime.Mldsa87.Proof.Identity.Game.Flags
import Rime.Mldsa87.Proof.Identity.Game.Row
import Rime.Mldsa87.Proof.Identity.Top
import Rime.Mldsa87.Witness.Identity
open Rime.Mldsa87.Identity Rime.Mldsa87.Witness.Identity
namespace Rime.Mldsa87.MaskedForm.Model.Identity
open Rime.Mldsa87.Identity
theorem claims : Claims :=
  ⟨faced, raised_of hop, inner_of hop, bound_of hop, counted_of hop, quantum_of hop, printed_of hop, rows⟩
theorem flags : FlagsClaims := flags_of hop
theorem closed : Closed := closed_of hop Closed.claims.1
theorem flagsClosed : FlagsClosed := flagsClosed_of closed
theorem keys : Hop ∧ Identity.Row ∧ Witness.Identity.Claims := ⟨hop, row, Witness.Identity.claims⟩
theorem all : Claims ∧ FlagsClaims ∧ (Closed ∧ FlagsClosed) ∧ (Hop ∧ Identity.Row ∧ Witness.Identity.Claims) :=
  ⟨claims, flags, ⟨closed, flagsClosed⟩, keys⟩
end Rime.Mldsa87.MaskedForm.Model.Identity
