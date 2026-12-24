import Proof.Dsa.Final
import Proof.Dsa.Apart
import Proof.Text.avx512y
namespace PQ.Dsa.avx512yRan
open NistP.Edge
def msg := C.msgFor "fastpq_keccak_one136_avx512y"
quiet_plan plan for msg, [("message_state", [])], ["fastpq_keccak_one136_avx512y"], []
theorem apart : avx512y.Apart (Top.linked Text.avx512y) :=
  Build.apart (f := "fastpq_keccak_one136_avx512y") (by decide +kernel) 
    (by unfold avx512y Top.avx512yPool; repeat first | exact .head _ | apply List.Mem.tail) plan.quiet
dsa_top mu44 Text.avx512y avx512y 44 none "fastpq_mldsa_mu_avx512y"
end PQ.Dsa.avx512yRan
