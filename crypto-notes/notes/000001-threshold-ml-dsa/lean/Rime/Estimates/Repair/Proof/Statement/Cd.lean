import Rime.Estimates.Repair.Proof.LongDigest.Spec
import Rime.Estimates.Repair.Proof.Statement.Small
/-! # Suites 7 and 11: the route with the long digest -/
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Rime.Estimates.Repair.Keygen
/-- The route in which a reduction reads each corrupt coin off its digest of 96 bytes, so that a call costs at most two
calls. The form in the usual model asks for codes that meet Xors. -/
def digested : Route := ⟨{ solvers with low := { solvers.low with bottom := Still.Keygen.Cd.bottom, toll := Still.Keygen.Cd.toll } }, fun _ => 2,
  fun G w => 3 * work G w * (work G w + 2), fun G => Still.Keygen.Cd.Opened G × Data G, fun _ C' ld => Still.Keygen.Cd.data C' ld,
  fun ld d => d.2.Fits ld, Still.Keygen.Cd.Xors⟩
/-- The claims, the number and its witness on this route, with a witness and a control for the condition on codes. -/
def Digested : Prop := Through digested ∧ Sized digested ∧ Idle digested ∧ Still.Keygen.Cd.XorsMet ∧ Still.Keygen.Cd.XorsFail
end Rime.Estimates.Repair.Bound
