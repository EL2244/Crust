import Proof.Kem.Run.avx512y.prepare
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes prepareKeptLanes prepare.fn ((prepare avx512y true).claim avx512y)
end PQ.Kem.Run.avx512y
