import Proof.Kem.Run.avx512y.bytes16
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes bytes16Lanes bytes16.fn ((noiseBytes 2 4).claim avx512y)
end PQ.Kem.Run.avx512y
