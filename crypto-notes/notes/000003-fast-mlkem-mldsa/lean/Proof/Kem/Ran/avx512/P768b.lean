import Proof.Kem.Final
import Proof.Text.avx512
namespace PQ.Kem.avx512Ran
open Spec.Kem
kem_top encaps768 Text.avx512 avx512Build p768 1 "fastpq_mlkem768_encaps_avx512"
kem_top prepare_ek768 Text.avx512 avx512Build p768 3 "fastpq_mlkem768_prepare_ek_avx512"
kem_top keygen_prepared768 Text.avx512 avx512Build p768 5 "fastpq_mlkem768_keygen_prepared_avx512"
kem_top decaps_prepared768 Text.avx512 avx512Build p768 7 "fastpq_mlkem768_decaps_prepared_avx512"
end PQ.Kem.avx512Ran
