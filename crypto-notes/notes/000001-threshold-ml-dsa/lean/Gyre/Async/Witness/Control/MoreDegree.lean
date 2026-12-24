import Gyre.Async.Witness.Control.BoxDProduct
import Gyre.Async.Witness.Control.MoreDegreeKeygen

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def wideEnds : Header ℕ Z := falseWith reshareFour ((List.range 3).map fun k =>
  0 :: [1, 2, 3].map fun x => (testForms reshareFour [] k).ev fun v => falsePt reshareFour v x)

theorem oneFamily_needs_degree : ctxD.Fails (Faults.only .goodAnyDegree) (ctxD.OneFamily Faults.none) :=
  fails_of_stage (ps := productPhases wideEnds)
    (t := fun τ => offPtsB ctxD reshareFour 4 wideEnds 2 { τ with procs := τ.procs.drop 3 } && notBinaryB wideEnds τ)
    (goodFrom 3) (preFrom 3) keygenStageDegree (by decide +kernel) fun σ τ h3 h _ =>
      not_oneFamily_in (Bool.and_eq_true_iff.1 h).1 fun x hx => List.mem_append_right _ (by rw [h3]; exact hx)

end BoxD

end Gyre.Async
