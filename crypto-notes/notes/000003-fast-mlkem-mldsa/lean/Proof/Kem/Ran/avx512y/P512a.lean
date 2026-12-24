import Proof.Kem.Final
import Proof.Text.avx512y
namespace PQ.Kem.avx512yRan
open Spec.Kem
kem_top keygen512 Text.avx512y avx512yBuild p512 0 "fastpq_mlkem512_keygen_avx512y"
kem_top decaps512 Text.avx512y avx512yBuild p512 2 "fastpq_mlkem512_decaps_avx512y"
kem_top prepare_dk512 Text.avx512y avx512yBuild p512 4 "fastpq_mlkem512_prepare_dk_avx512y"
kem_top encaps_prepared512 Text.avx512y avx512yBuild p512 6 "fastpq_mlkem512_encaps_prepared_avx512y"
end PQ.Kem.avx512yRan
