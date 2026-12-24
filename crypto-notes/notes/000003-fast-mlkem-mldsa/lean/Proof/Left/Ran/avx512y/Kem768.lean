import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_keygen_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 0)
left_run encaps768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_encaps_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 1)
left_run decaps768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_decaps_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 2)
left_run prepare_ek768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_prepare_ek_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 3)
left_run prepare_dk768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_prepare_dk_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 4)
left_run keygen_prepared768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_keygen_prepared_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 5)
left_run encaps_prepared768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_encaps_prepared_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 6)
left_run decaps_prepared768 Text.avx512y (kemTable Kem.avx512yBuild) kemKeys "fastpq_mlkem768_decaps_prepared_avx512y" (kemJob Kem.avx512yBuild Spec.Kem.p768 7)
end PQ.Left.avx512y
