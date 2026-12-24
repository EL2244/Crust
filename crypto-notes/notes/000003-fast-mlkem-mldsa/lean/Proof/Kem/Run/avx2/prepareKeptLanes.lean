import Proof.Kem.Run.avx2.prepare
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes prepareKeptLanes prepare.fn ((prepare avx2 true).claim avx2)
end PQ.Kem.Run.avx2
