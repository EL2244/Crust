import MoulinHelped.Proof.KeyConsistency.AboveAll
import MoulinHelped.Proof.KeyConsistency.Join
import MoulinHelped.Proof.KeyConsistency.Split
import MoulinHelped.Proof.Simulation.All
noncomputable section
namespace MoulinHelped

theorem keyWhole_of (engine : EarlyOpeningsForPrograms) (keeps : Keeps) (passed : AllCommitted) (planned : Planned) (hands : HandsSplit)
    (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) : KeyConsistent :=
  keyWhole_join engine ends (keyAbove_of keySplits hands
    (famJoin (famPlan_of keeps passed planned (kept_of keeps planned firsts enters) parts fronts firsts enters)))
theorem keyWhole_of_engine (engine : EarlyOpeningsForPrograms) : KeyConsistent :=
  keyWhole_of engine keeps passed planned handsSplit_holds parts fronts_holds firsts_holds enters_holds
end MoulinHelped
