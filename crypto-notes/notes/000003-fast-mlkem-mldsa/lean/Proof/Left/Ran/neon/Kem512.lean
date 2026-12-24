import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_keygen_neon" (kemJob Kem.neonBuild Spec.Kem.p512 0)
left_run encaps512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_encaps_neon" (kemJob Kem.neonBuild Spec.Kem.p512 1)
left_run decaps512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_decaps_neon" (kemJob Kem.neonBuild Spec.Kem.p512 2)
left_run prepare_ek512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_prepare_ek_neon" (kemJob Kem.neonBuild Spec.Kem.p512 3)
left_run prepare_dk512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_prepare_dk_neon" (kemJob Kem.neonBuild Spec.Kem.p512 4)
left_run keygen_prepared512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_keygen_prepared_neon" (kemJob Kem.neonBuild Spec.Kem.p512 5)
left_run encaps_prepared512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_encaps_prepared_neon" (kemJob Kem.neonBuild Spec.Kem.p512 6)
left_run decaps_prepared512 Text.neon (kemTable Kem.neonBuild) kemKeys "fastpq_mlkem512_decaps_prepared_neon" (kemJob Kem.neonBuild Spec.Kem.p512 7)
end PQ.Left.neon
