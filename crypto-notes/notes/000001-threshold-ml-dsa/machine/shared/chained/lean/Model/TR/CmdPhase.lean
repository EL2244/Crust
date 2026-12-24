import Model.TR.PhR
import Model.TR.PhI
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K]

theorem keeps_request (c : Cx) (h : Nat) (I : List Nat) (m : Bytes) : Keeps (K := K) c (.request h I m) := keeps_request' c h I m
theorem keeps_phase (c : Cx) (h t : Nat) (x : RReply) (sum : Bytes) : Keeps (K := K) c (.phase h t x sum) := keeps_phase' c h t x sum
theorem keeps_free (c : Cx) (h t j : Nat) (x : List FP) : Keeps (K := K) c (.free h t j x) := keeps_free' c h t j x

end E2E.TR
