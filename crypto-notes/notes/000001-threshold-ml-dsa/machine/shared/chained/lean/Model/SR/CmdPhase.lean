import Model.SR.PhR
import Model.SR.PhI
namespace E2E.SR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

theorem keeps_request (c : Cx) (h : Nat) (I : List Nat) (m : Bytes) : Keeps (K := K) c (.request h I m) := keeps_request' c h I m
theorem keeps_phase (c : Cx) (h t : Nat) (x : RReply) (sum : Bytes) : Keeps (K := K) c (.phase h t x sum) := keeps_phase' c h t x sum
theorem keeps_free (c : Cx) (h t j : Nat) (x : List FP) : Keeps (K := K) c (.free h t j x) := keeps_free' c h t j x

end E2E.SR
