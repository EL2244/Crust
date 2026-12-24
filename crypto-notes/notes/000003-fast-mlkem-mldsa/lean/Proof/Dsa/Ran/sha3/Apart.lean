import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.sha3
namespace PQ.Dsa.sha3Ran
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_sha3"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_sha3"], []
theorem apart : sha3.Apart (Top.linked Text.sha3) :=
  Build.apart (f := "fastpq_keccak_one136_sha3") (by decide +kernel) 
    (by unfold sha3 Top.sha3Pool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.sha3 sha3 44 none "fastpq_mldsa_mu_sha3"
end PQ.Dsa.sha3Ran
