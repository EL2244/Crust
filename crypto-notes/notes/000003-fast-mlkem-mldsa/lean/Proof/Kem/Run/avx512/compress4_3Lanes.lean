import Proof.Kem.Run.avx512.compress4_3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes compress4_3Lanes compress4_3.fn ((encryptV avx512 3 4).claim avx512)
end PQ.Kem.Run.avx512
