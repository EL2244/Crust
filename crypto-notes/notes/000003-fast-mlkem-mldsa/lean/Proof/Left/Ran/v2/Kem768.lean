import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_keygen_v2" (kemJob Kem.v2Build Spec.Kem.p768 0)
left_run encaps768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_encaps_v2" (kemJob Kem.v2Build Spec.Kem.p768 1)
left_run decaps768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_decaps_v2" (kemJob Kem.v2Build Spec.Kem.p768 2)
left_run prepare_ek768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_prepare_ek_v2" (kemJob Kem.v2Build Spec.Kem.p768 3)
left_run prepare_dk768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_prepare_dk_v2" (kemJob Kem.v2Build Spec.Kem.p768 4)
left_run keygen_prepared768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_keygen_prepared_v2" (kemJob Kem.v2Build Spec.Kem.p768 5)
left_run encaps_prepared768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_encaps_prepared_v2" (kemJob Kem.v2Build Spec.Kem.p768 6)
left_run decaps_prepared768 Text.v2 (kemTable Kem.v2Build) kemKeys "fastpq_mlkem768_decaps_prepared_v2" (kemJob Kem.v2Build Spec.Kem.p768 7)
end PQ.Left.v2
