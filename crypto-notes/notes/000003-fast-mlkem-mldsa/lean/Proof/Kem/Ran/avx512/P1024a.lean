import Proof.Kem.Final
import Proof.Text.avx512
namespace PQ.Kem.avx512Ran
open Spec.Kem
kem_top keygen1024 Text.avx512 avx512Build p1024 0 "fastpq_mlkem1024_keygen_avx512"
kem_top decaps1024 Text.avx512 avx512Build p1024 2 "fastpq_mlkem1024_decaps_avx512"
kem_top prepare_dk1024 Text.avx512 avx512Build p1024 4 "fastpq_mlkem1024_prepare_dk_avx512"
kem_top encaps_prepared1024 Text.avx512 avx512Build p1024 6 "fastpq_mlkem1024_encaps_prepared_avx512"
end PQ.Kem.avx512Ran
