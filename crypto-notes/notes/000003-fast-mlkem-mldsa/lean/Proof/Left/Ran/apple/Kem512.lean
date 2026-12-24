import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run keygen512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_keygen_apple" (kemJob Kem.appleBuild Spec.Kem.p512 0)
left_run encaps512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_encaps_apple" (kemJob Kem.appleBuild Spec.Kem.p512 1)
left_run decaps512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_decaps_apple" (kemJob Kem.appleBuild Spec.Kem.p512 2)
left_run prepare_ek512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_prepare_ek_apple" (kemJob Kem.appleBuild Spec.Kem.p512 3)
left_run prepare_dk512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_prepare_dk_apple" (kemJob Kem.appleBuild Spec.Kem.p512 4)
left_run keygen_prepared512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_keygen_prepared_apple" (kemJob Kem.appleBuild Spec.Kem.p512 5)
left_run encaps_prepared512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_encaps_prepared_apple" (kemJob Kem.appleBuild Spec.Kem.p512 6)
left_run decaps_prepared512 Text.apple (kemTable Kem.appleBuild) kemKeys "fastpq_mlkem512_decaps_prepared_apple" (kemJob Kem.appleBuild Spec.Kem.p512 7)
end PQ.Left.apple
