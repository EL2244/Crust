import Proof.Kem.Final
import Proof.Text.avx512y
namespace PQ.Kem.avx512yRan
open Spec.Kem
kem_top encaps1024 Text.avx512y avx512yBuild p1024 1 "fastpq_mlkem1024_encaps_avx512y"
kem_top prepare_ek1024 Text.avx512y avx512yBuild p1024 3 "fastpq_mlkem1024_prepare_ek_avx512y"
kem_top keygen_prepared1024 Text.avx512y avx512yBuild p1024 5 "fastpq_mlkem1024_keygen_prepared_avx512y"
kem_top decaps_prepared1024 Text.avx512y avx512yBuild p1024 7 "fastpq_mlkem1024_decaps_prepared_avx512y"
end PQ.Kem.avx512yRan
