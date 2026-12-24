import Proof.Left.Ran.avx512.Keys
namespace PQ.Left.avx512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_keygen_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 0)
left_run encaps1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_encaps_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 1)
left_run decaps1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_decaps_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 2)
left_run prepare_ek1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_prepare_ek_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 3)
left_run prepare_dk1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_prepare_dk_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 4)
left_run keygen_prepared1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_keygen_prepared_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 5)
left_run encaps_prepared1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_encaps_prepared_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 6)
left_run decaps_prepared1024 Text.avx512 (kemTable Kem.avx512Build) kemKeys "fastpq_mlkem1024_decaps_prepared_avx512" (kemJob Kem.avx512Build Spec.Kem.p1024 7)
end PQ.Left.avx512
