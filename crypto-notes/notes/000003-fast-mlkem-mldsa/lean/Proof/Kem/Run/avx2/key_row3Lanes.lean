import Proof.Kem.Run.avx2.key_row3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes key_row3Lanes key_row3.fn ((keyRow avx2 3).claim avx2)
end PQ.Kem.Run.avx2
