import Proof.Kem.Run.avx512.prepare
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes prepareKeptLanes prepare.fn ((prepare avx512 true).claim avx512)
end PQ.Kem.Run.avx512
