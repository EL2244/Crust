import Proof.Kem.Run.avx512y.bytes2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes bytes2Lanes bytes2.fn ((noiseBytes 2 2).claim avx512y)
end PQ.Kem.Run.avx512y
