import Proof.Kem.Run.avx2.key_row4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes key_row4Lanes key_row4.fn ((keyRow avx2 4).claim avx2)
end PQ.Kem.Run.avx2
