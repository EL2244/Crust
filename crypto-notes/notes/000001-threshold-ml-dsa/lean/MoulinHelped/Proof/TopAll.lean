import MoulinHelped.Proof.EndAll
import MoulinHelped.Proof.TopCallsProfiles
import MoulinHelped.Proof.TopClashAll
import MoulinHelped.Proof.TopEngineAll
import MoulinHelped.Proof.TopJoin
import MoulinHelped.Proof.TopJoinBound
import MoulinHelped.Proof.TopJoinNum
import MoulinHelped.Proof.TopJoinRows
noncomputable section
namespace MoulinHelped

theorem held_of (stops : CheckSound) (redraws : Redraws) (planned : Planned) (programs : ProgramLaws) (keeps : Keeps)
    (upper : Simulation) (keyWhole : KeyConsistent) : Claims :=
  have simulated := simulated_of (engine_of (opens_of stops redraws) planned programs keeps) ends upper
  have bound := bound_of simulated profiles clashes
  ⟨simulated, keyWhole, bound, figure_of bound, host_holds, rows_of profiles⟩
end MoulinHelped
