import Proof.Kem.Run.avx2.bytes3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes bytes3Lanes bytes3.fn ((noiseBytes 3 3).claim avx2)
end PQ.Kem.Run.avx2
