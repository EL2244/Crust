import Proof.Kem.Run.avx2.bytes2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes bytes2Lanes bytes2.fn ((noiseBytes 2 2).claim avx2)
end PQ.Kem.Run.avx2
