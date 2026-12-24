import MoulinMajority.Witness.OnBytes.HandWalk
import MoulinMajority.Witness.PackedOnBytes.ReachWMachT
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.Approvals (Does)

theorem machv_oraTab (S : Streams) (g : Oracles) (h : Bytes → Dig) : oraTab kit (machTab S g h) = g := rfl

end MoulinMajority.ByteMove.PkWit.R5
