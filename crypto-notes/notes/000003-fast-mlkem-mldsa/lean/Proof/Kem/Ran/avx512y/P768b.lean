import Proof.Kem.Final
import Proof.Text.avx512y
namespace PQ.Kem.avx512yRan
open Spec.Kem
kem_top encaps768 Text.avx512y avx512yBuild p768 1 "fastpq_mlkem768_encaps_avx512y"
kem_top prepare_ek768 Text.avx512y avx512yBuild p768 3 "fastpq_mlkem768_prepare_ek_avx512y"
kem_top keygen_prepared768 Text.avx512y avx512yBuild p768 5 "fastpq_mlkem768_keygen_prepared_avx512y"
kem_top decaps_prepared768 Text.avx512y avx512yBuild p768 7 "fastpq_mlkem768_decaps_prepared_avx512y"
end PQ.Kem.avx512yRan
