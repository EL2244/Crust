import Proof.Kem.Run.avx512.compress10_3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes compress10_3Lanes compress10_3.fn ((encryptU avx512 3 10).claim avx512)
end PQ.Kem.Run.avx512
