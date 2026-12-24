import Rime.Estimates.Repair.Proof.Bound.Cd
import Rime.Estimates.Repair.Proof.Guarded.Top
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Rime.Estimates.Repair.Bound
theorem digest_claims : Through digested :=
  through_of (digested_holds (digested_key outlasts (Still.Keygen.shell tools)) (Keygen.grows _)
    (Keygen.Cd.profiled tools) Keygen.Cd.flat Keygen.Cd.sorts)
    Keygen.claims (Moves.lastShape tools)
end Rime.Estimates.Repair.Strict
