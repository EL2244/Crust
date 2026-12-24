import Proof.Kem.Final
import Proof.Text.avx512
namespace PQ.Kem.avx512Ran
open Spec.Kem
kem_top keygen512 Text.avx512 avx512Build p512 0 "fastpq_mlkem512_keygen_avx512"
kem_top decaps512 Text.avx512 avx512Build p512 2 "fastpq_mlkem512_decaps_avx512"
kem_top prepare_dk512 Text.avx512 avx512Build p512 4 "fastpq_mlkem512_prepare_dk_avx512"
kem_top encaps_prepared512 Text.avx512 avx512Build p512 6 "fastpq_mlkem512_encaps_prepared_avx512"
end PQ.Kem.avx512Ran
