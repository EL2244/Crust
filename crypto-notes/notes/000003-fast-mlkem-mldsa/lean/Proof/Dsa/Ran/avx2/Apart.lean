import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.avx2
namespace PQ.Dsa.avx2Ran
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_avx2"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_avx2"], []
theorem apart : avx2.Apart (Top.linked Text.avx2) :=
  Build.apart (f := "fastpq_keccak_one136_avx2") (by decide +kernel) 
    (by unfold avx2 Top.avx2Pool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.avx2 avx2 44 none "fastpq_mldsa_mu_avx2"
end PQ.Dsa.avx2Ran
