import MoulinHelped.Counted.Proof.Programs.RelayLaw
noncomputable section
namespace MoulinHelped.Counted.Programs
open MoulinHelped
variable {G : Setup} (k : Kit G)
theorem relay_law : RelayLaw k := Relay.law k
end MoulinHelped.Counted.Programs
