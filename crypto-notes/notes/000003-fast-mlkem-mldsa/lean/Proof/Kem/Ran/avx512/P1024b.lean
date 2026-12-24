import Proof.Kem.Final
import Proof.Text.avx512
namespace PQ.Kem.avx512Ran
open Spec.Kem
kem_top encaps1024 Text.avx512 avx512Build p1024 1 "fastpq_mlkem1024_encaps_avx512"
kem_top prepare_ek1024 Text.avx512 avx512Build p1024 3 "fastpq_mlkem1024_prepare_ek_avx512"
kem_top keygen_prepared1024 Text.avx512 avx512Build p1024 5 "fastpq_mlkem1024_keygen_prepared_avx512"
kem_top decaps_prepared1024 Text.avx512 avx512Build p1024 7 "fastpq_mlkem1024_decaps_prepared_avx512"
end PQ.Kem.avx512Ran
