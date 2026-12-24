import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.apple
namespace PQ.Dsa.appleRan
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_apple"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_apple"], []
theorem apart : apple.Apart (Top.linked Text.apple) :=
  Build.apart (f := "fastpq_keccak_one136_apple") (by decide +kernel) 
    (by unfold apple Top.applePool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.apple apple 44 none "fastpq_mldsa_mu_apple"
end PQ.Dsa.appleRan
