import MoulinHelped.Proof.Invariants.All
import MoulinHelped.Proof.Packed.SumTop
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Proof.Simulation.Cut
import MoulinHelped.Proof.Simulation.Roll
noncomputable section
namespace MoulinHelped

theorem upper_of_parts (briefs : Briefs) (tags : Tags) (hands : HandsSplit) (links : Links) : Simulation := fun G g A ok =>
  upper_le briefs tags hands unrolls cuts (wides_of keeps planned) (Round.sums_of keeps planned passed) links G g A ok
end MoulinHelped
