import Proof.Kem.Final
import Proof.Text.avx512
namespace PQ.Kem.avx512Ran
open Spec.Kem
kem_top encaps512 Text.avx512 avx512Build p512 1 "fastpq_mlkem512_encaps_avx512"
kem_top prepare_ek512 Text.avx512 avx512Build p512 3 "fastpq_mlkem512_prepare_ek_avx512"
kem_top keygen_prepared512 Text.avx512 avx512Build p512 5 "fastpq_mlkem512_keygen_prepared_avx512"
kem_top decaps_prepared512 Text.avx512 avx512Build p512 7 "fastpq_mlkem512_decaps_prepared_avx512"
end PQ.Kem.avx512Ran
