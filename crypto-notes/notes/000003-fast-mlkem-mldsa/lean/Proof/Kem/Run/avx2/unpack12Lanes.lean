import Proof.Kem.Run.avx2.unpack12
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes unpack12Lanes unpack12.fn ((unpack12).claim avx2)
end PQ.Kem.Run.avx2
