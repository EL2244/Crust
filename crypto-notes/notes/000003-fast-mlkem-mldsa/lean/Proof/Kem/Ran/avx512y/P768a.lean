import Proof.Kem.Final
import Proof.Text.avx512y
namespace PQ.Kem.avx512yRan
open Spec.Kem
kem_top keygen768 Text.avx512y avx512yBuild p768 0 "fastpq_mlkem768_keygen_avx512y"
kem_top decaps768 Text.avx512y avx512yBuild p768 2 "fastpq_mlkem768_decaps_avx512y"
kem_top prepare_dk768 Text.avx512y avx512yBuild p768 4 "fastpq_mlkem768_prepare_dk_avx512y"
kem_top encaps_prepared768 Text.avx512y avx512yBuild p768 6 "fastpq_mlkem768_encaps_prepared_avx512y"
end PQ.Kem.avx512yRan
