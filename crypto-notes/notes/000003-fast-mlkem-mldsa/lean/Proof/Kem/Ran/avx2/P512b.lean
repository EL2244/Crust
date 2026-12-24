import Proof.Kem.Final
import Proof.Text.avx2
namespace PQ.Kem.avx2Ran
open Spec.Kem
kem_top encaps512 Text.avx2 avx2Build p512 1 "fastpq_mlkem512_encaps_avx2"
kem_top prepare_ek512 Text.avx2 avx2Build p512 3 "fastpq_mlkem512_prepare_ek_avx2"
kem_top keygen_prepared512 Text.avx2 avx2Build p512 5 "fastpq_mlkem512_keygen_prepared_avx2"
kem_top decaps_prepared512 Text.avx2 avx2Build p512 7 "fastpq_mlkem512_decaps_prepared_avx2"
end PQ.Kem.avx2Ran
