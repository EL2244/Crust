import Proof.Kem.Run.avx2.pack12
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes pack12Lanes pack12.fn ((pack12 avx2).claim avx2)
end PQ.Kem.Run.avx2
