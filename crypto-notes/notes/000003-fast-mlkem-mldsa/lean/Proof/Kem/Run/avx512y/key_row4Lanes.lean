import Proof.Kem.Run.avx512y.key_row4
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes key_row4Lanes key_row4.fn ((keyRow avx512y 4).claim avx512y)
end PQ.Kem.Run.avx512y
