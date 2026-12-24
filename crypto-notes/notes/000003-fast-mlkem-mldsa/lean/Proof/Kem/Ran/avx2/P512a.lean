import Proof.Kem.Final
import Proof.Text.avx2
namespace PQ.Kem.avx2Ran
open Spec.Kem
kem_top keygen512 Text.avx2 avx2Build p512 0 "fastpq_mlkem512_keygen_avx2"
kem_top decaps512 Text.avx2 avx2Build p512 2 "fastpq_mlkem512_decaps_avx2"
kem_top prepare_dk512 Text.avx2 avx2Build p512 4 "fastpq_mlkem512_prepare_dk_avx2"
kem_top encaps_prepared512 Text.avx2 avx2Build p512 6 "fastpq_mlkem512_encaps_prepared_avx2"
end PQ.Kem.avx2Ran
