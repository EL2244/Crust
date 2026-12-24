import Proof.Kem.Run.avx512y.recover5
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes recover5Lanes recover5.fn ((recover 5).claim avx512y)
end PQ.Kem.Run.avx512y
