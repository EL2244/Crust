import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_keygen_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 0)
left_run encaps768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_encaps_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 1)
left_run decaps768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_decaps_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 2)
left_run prepare_ek768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_prepare_ek_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 3)
left_run prepare_dk768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_prepare_dk_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 4)
left_run keygen_prepared768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_keygen_prepared_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 5)
left_run encaps_prepared768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_encaps_prepared_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 6)
left_run decaps_prepared768 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem768_decaps_prepared_sha3" (kemJob Kem.sha3Build Spec.Kem.p768 7)
end PQ.Left.sha3
