import Proof.Kem.Run.avx512.compress5_4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes compress5_4Lanes compress5_4.fn ((encryptV avx512 4 5).claim avx512)
end PQ.Kem.Run.avx512
