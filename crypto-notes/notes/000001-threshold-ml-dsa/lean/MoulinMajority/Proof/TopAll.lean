import MoulinMajority.Proof.EndAll
import MoulinMajority.Proof.TopCallsProfiles
import MoulinMajority.Proof.TopClashAll
import MoulinMajority.Proof.TopEngineAll
import MoulinMajority.Proof.TopJoin
import MoulinMajority.Proof.TopJoinBound
import MoulinMajority.Proof.TopJoinNum
import MoulinMajority.Proof.TopJoinRows
noncomputable section
namespace MoulinMajority

theorem held_of (stops : CheckSound) (redraws : Redraws) (planned : Planned) (programs : ProgramLaws) (keeps : Keeps)
    (upper : Simulation) (keyWhole : KeyConsistent) : Claims :=
  have simulated := simulated_of (engine_of (opens_of stops redraws) planned programs keeps) ends upper
  have bound := bound_of simulated profiles clashes
  ⟨simulated, keyWhole, bound, figure_of bound, host_holds, rows_of profiles⟩
end MoulinMajority
