import Proof.Kem.Run.avx2.unpack10
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes unpack10Lanes unpack10.fn ((expandFirst 10).claim avx2)
end PQ.Kem.Run.avx2
