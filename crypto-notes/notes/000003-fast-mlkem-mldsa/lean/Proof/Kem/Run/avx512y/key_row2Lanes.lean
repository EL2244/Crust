import Proof.Kem.Run.avx512y.key_row2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes key_row2Lanes key_row2.fn ((keyRow avx512y 2).claim avx512y)
end PQ.Kem.Run.avx512y
