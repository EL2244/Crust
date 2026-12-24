-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.UpCutJoin`.
import MoulinHelped.Adaptive.Static.Proof.Invariants.All
import MoulinHelped.Adaptive.Static.Proof.Packed.SumTop
import MoulinHelped.Adaptive.Static.Proof.Programs.All
import MoulinHelped.Adaptive.Static.Proof.Simulation.Cut
import MoulinHelped.Adaptive.Static.Proof.Simulation.Roll
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive

theorem upper_of_parts (briefs : Briefs) (tags : Tags) (hands : HandsSplit) (links : Links) : Simulation := fun G g A ok =>
  upper_le briefs tags hands unrolls cuts (wides_of keeps planned) (Round.sums_of keeps planned passed) links G g A ok
end MoulinHelped.Adaptive
