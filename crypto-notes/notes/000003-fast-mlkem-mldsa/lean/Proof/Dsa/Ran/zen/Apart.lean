import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.zen
namespace PQ.Dsa.zenRan
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_zen"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_zen"], []
theorem apart : zen.Apart (Top.linked Text.zen) :=
  Build.apart (f := "fastpq_keccak_one136_zen") (by decide +kernel) 
    (by unfold zen Top.zenPool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.zen zen 44 none "fastpq_mldsa_mu_zen"
end PQ.Dsa.zenRan
