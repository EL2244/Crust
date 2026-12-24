import Proof.Kem.Run.avx512.compress11_4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes compress11_4Lanes compress11_4.fn ((encryptU avx512 4 11).claim avx512)
end PQ.Kem.Run.avx512
