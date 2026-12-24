import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_keygen_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 0)
left_run encaps512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_encaps_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 1)
left_run decaps512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_decaps_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 2)
left_run prepare_ek512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_prepare_ek_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 3)
left_run prepare_dk512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_prepare_dk_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 4)
left_run keygen_prepared512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_keygen_prepared_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 5)
left_run encaps_prepared512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_encaps_prepared_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 6)
left_run decaps_prepared512 Text.sha3 (kemTable Kem.sha3Build) kemKeys "fastpq_mlkem512_decaps_prepared_sha3" (kemJob Kem.sha3Build Spec.Kem.p512 7)
end PQ.Left.sha3
