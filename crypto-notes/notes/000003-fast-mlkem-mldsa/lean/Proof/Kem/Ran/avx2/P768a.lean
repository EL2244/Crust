import Proof.Kem.Final
import Proof.Text.avx2
namespace PQ.Kem.avx2Ran
open Spec.Kem
kem_top keygen768 Text.avx2 avx2Build p768 0 "fastpq_mlkem768_keygen_avx2"
kem_top decaps768 Text.avx2 avx2Build p768 2 "fastpq_mlkem768_decaps_avx2"
kem_top prepare_dk768 Text.avx2 avx2Build p768 4 "fastpq_mlkem768_prepare_dk_avx2"
kem_top encaps_prepared768 Text.avx2 avx2Build p768 6 "fastpq_mlkem768_encaps_prepared_avx2"
end PQ.Kem.avx2Ran
