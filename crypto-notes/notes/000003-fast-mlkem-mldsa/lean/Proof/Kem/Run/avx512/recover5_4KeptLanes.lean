import Proof.Kem.Run.avx512.recover5_4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes recover5_4KeptLanes recover5_4.fn ((decrypt avx512 4 5 true).claim avx512)
end PQ.Kem.Run.avx512
