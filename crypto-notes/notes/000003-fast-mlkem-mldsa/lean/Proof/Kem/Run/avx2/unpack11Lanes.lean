import Proof.Kem.Run.avx2.unpack11
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes unpack11Lanes unpack11.fn ((expandFirst 11).claim avx2)
end PQ.Kem.Run.avx2
