import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.neon
namespace PQ.Dsa.neonRan
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_neon"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_neon"], []
theorem apart : neonB.Apart (Top.linked Text.neon) :=
  Build.apart (f := "fastpq_keccak_one136_neon") (by decide +kernel) 
    (by unfold neonB Top.neonPool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.neon neonB 44 none "fastpq_mldsa_mu_neon"
end PQ.Dsa.neonRan
