import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_keygen_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 0)
left_run encaps512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_encaps_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 1)
left_run decaps512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_decaps_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 2)
left_run prepare_ek512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_prepare_ek_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 3)
left_run prepare_dk512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_prepare_dk_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 4)
left_run keygen_prepared512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_keygen_prepared_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 5)
left_run encaps_prepared512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_encaps_prepared_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 6)
left_run decaps_prepared512 Text.avx2 (kemTable Kem.avx2Build) kemKeys "fastpq_mlkem512_decaps_prepared_avx2" (kemJob Kem.avx2Build Spec.Kem.p512 7)
end PQ.Left.avx2
