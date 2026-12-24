import MoulinMajority.Proof.KeyConsistency.All
import MoulinMajority.Proof.Redraw.All
import MoulinMajority.Proof.Soundness.All
import MoulinMajority.Proof.TopAll
noncomputable section
namespace MoulinMajority

theorem stops_holds : CheckSound := stops keeps shifts
theorem earlyOpenings : EarlyOpeningsForPrograms := engine_of (opens_of stops_holds redraws) planned programs keeps
theorem keyConsistent : KeyConsistent := keyWhole_of_engine earlyOpenings
theorem security : Claims := held_of stops_holds redraws planned programs keeps upper_holds keyConsistent
end MoulinMajority
