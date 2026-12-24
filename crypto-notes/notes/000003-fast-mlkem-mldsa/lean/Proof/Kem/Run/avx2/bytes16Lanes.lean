import Proof.Kem.Run.avx2.bytes16
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes bytes16Lanes bytes16.fn ((noiseBytes 2 4).claim avx2)
end PQ.Kem.Run.avx2
