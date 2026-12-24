import Proof.Left.Ran.zen.Keys
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_keygen_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 0)
left_run encaps1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_encaps_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 1)
left_run decaps1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_decaps_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 2)
left_run prepare_ek1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_prepare_ek_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 3)
left_run prepare_dk1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_prepare_dk_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 4)
left_run keygen_prepared1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_keygen_prepared_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 5)
left_run encaps_prepared1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_encaps_prepared_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 6)
left_run decaps_prepared1024 Text.zen (kemTable Kem.zenBuild) kemKeys "fastpq_mlkem1024_decaps_prepared_zen" (kemJob Kem.zenBuild Spec.Kem.p1024 7)
end PQ.Left.zen
