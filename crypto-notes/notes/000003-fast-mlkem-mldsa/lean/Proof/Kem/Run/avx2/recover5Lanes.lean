import Proof.Kem.Run.avx2.recover5
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes recover5Lanes recover5.fn ((recover 5).claim avx2)
end PQ.Kem.Run.avx2
