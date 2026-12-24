import MoulinMajority.Counted.Proof.Programs.RelayLaw
noncomputable section
namespace MoulinMajority.Counted.Programs
open MoulinMajority
variable {G : Setup} (k : Kit G)
theorem relay_law : RelayLaw k := Relay.law k
end MoulinMajority.Counted.Programs
