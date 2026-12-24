import Proof.Kem.Final
import Proof.Text.avx2
namespace PQ.Kem.avx2Ran
open Spec.Kem
kem_top keygen1024 Text.avx2 avx2Build p1024 0 "fastpq_mlkem1024_keygen_avx2"
kem_top decaps1024 Text.avx2 avx2Build p1024 2 "fastpq_mlkem1024_decaps_avx2"
kem_top prepare_dk1024 Text.avx2 avx2Build p1024 4 "fastpq_mlkem1024_prepare_dk_avx2"
kem_top encaps_prepared1024 Text.avx2 avx2Build p1024 6 "fastpq_mlkem1024_encaps_prepared_avx2"
end PQ.Kem.avx2Ran
