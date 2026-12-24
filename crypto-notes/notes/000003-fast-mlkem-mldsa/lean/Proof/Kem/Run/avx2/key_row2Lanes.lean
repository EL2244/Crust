import Proof.Kem.Run.avx2.key_row2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes key_row2Lanes key_row2.fn ((keyRow avx2 2).claim avx2)
end PQ.Kem.Run.avx2
