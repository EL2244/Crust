import Proof.Kem.Final
import Proof.Text.avx512
namespace PQ.Kem.avx512Ran
open Spec.Kem
kem_top keygen768 Text.avx512 avx512Build p768 0 "fastpq_mlkem768_keygen_avx512"
kem_top decaps768 Text.avx512 avx512Build p768 2 "fastpq_mlkem768_decaps_avx512"
kem_top prepare_dk768 Text.avx512 avx512Build p768 4 "fastpq_mlkem768_prepare_dk_avx512"
kem_top encaps_prepared768 Text.avx512 avx512Build p768 6 "fastpq_mlkem768_encaps_prepared_avx512"
end PQ.Kem.avx512Ran
