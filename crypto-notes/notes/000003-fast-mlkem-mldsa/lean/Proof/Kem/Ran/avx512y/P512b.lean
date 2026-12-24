import Proof.Kem.Final
import Proof.Text.avx512y
namespace PQ.Kem.avx512yRan
open Spec.Kem
kem_top encaps512 Text.avx512y avx512yBuild p512 1 "fastpq_mlkem512_encaps_avx512y"
kem_top prepare_ek512 Text.avx512y avx512yBuild p512 3 "fastpq_mlkem512_prepare_ek_avx512y"
kem_top keygen_prepared512 Text.avx512y avx512yBuild p512 5 "fastpq_mlkem512_keygen_prepared_avx512y"
kem_top decaps_prepared512 Text.avx512y avx512yBuild p512 7 "fastpq_mlkem512_decaps_prepared_avx512y"
end PQ.Kem.avx512yRan
