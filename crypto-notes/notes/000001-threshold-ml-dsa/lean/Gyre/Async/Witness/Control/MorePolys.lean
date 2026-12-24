import Gyre.Async.Witness.Control.BoxDProduct
import Gyre.Async.Witness.Control.MorePolysKeygen

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def zeroEnds : Header ℕ Z := falseWith reshareFour [[0, 0], [0, 0], [0, 0]]

theorem oneFamily_needs_polys : ctxD.Fails (Faults.only .goodOffPolys) (ctxD.OneFamily Faults.none) :=
  fails_of_stage (ps := productPhases zeroEnds)
    (t := fun τ => offPtsB ctxD reshareFour 4 zeroEnds 2 { τ with procs := τ.procs.drop 3 } && notBinaryB zeroEnds τ)
    (goodFrom 3) (preFrom 3) keygenStagePolys (by decide +kernel) fun σ τ h3 h _ =>
      not_oneFamily_in (Bool.and_eq_true_iff.1 h).1 fun x hx => List.mem_append_right _ (by rw [h3]; exact hx)

end BoxD

end Gyre.Async
