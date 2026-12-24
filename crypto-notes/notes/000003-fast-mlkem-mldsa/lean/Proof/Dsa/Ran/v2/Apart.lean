import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.v2
namespace PQ.Dsa.v2Ran
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_v2"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_v2"], []
theorem apart : v2.Apart (Top.linked Text.v2) :=
  Build.apart (f := "fastpq_keccak_one136_v2") (by decide +kernel) 
    (by unfold v2 Top.v2Pool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.v2 v2 44 none "fastpq_mldsa_mu_v2"
end PQ.Dsa.v2Ran
