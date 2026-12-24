import Proof.Kem.Run.avx512.compress10_2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes compress10_2Lanes compress10_2.fn ((encryptU avx512 2 10).claim avx512)
end PQ.Kem.Run.avx512
