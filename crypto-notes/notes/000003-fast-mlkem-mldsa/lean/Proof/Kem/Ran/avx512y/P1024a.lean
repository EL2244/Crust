import Proof.Kem.Final
import Proof.Text.avx512y
namespace PQ.Kem.avx512yRan
open Spec.Kem
kem_top keygen1024 Text.avx512y avx512yBuild p1024 0 "fastpq_mlkem1024_keygen_avx512y"
kem_top decaps1024 Text.avx512y avx512yBuild p1024 2 "fastpq_mlkem1024_decaps_avx512y"
kem_top prepare_dk1024 Text.avx512y avx512yBuild p1024 4 "fastpq_mlkem1024_prepare_dk_avx512y"
kem_top encaps_prepared1024 Text.avx512y avx512yBuild p1024 6 "fastpq_mlkem1024_encaps_prepared_avx512y"
end PQ.Kem.avx512yRan
