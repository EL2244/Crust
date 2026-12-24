import Proof.Kem.Run.avx512.compress4_2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes compress4_2Lanes compress4_2.fn ((encryptV avx512 2 4).claim avx512)
end PQ.Kem.Run.avx512
