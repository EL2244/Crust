import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.avx512
namespace PQ.Dsa.avx512Ran
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_avx512"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_avx512"], []
theorem apart : avx512.Apart (Top.linked Text.avx512) :=
  Build.apart (f := "fastpq_keccak_one136_avx512") (by decide +kernel) 
    (by unfold avx512 Top.avx512Pool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.avx512 avx512 44 none "fastpq_mldsa_mu_avx512"
end PQ.Dsa.avx512Ran
