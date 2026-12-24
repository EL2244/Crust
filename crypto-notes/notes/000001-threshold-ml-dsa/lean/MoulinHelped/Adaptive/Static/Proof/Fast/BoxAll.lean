-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxJoin
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxMaskAll
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxRare
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
theorem veils : Veils := veils_of masks rare
end MoulinHelped.Adaptive.Brief
