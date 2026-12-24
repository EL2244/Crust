import ExactSeeds.Joined.Proof.RunsMore
/-! # The claims with a factor for the names that all honest holders have started -/
namespace ExactSeeds.Joined

theorem runs_reduce : RunsReduce := Proof.runsReduce
theorem one_cap : OneCap := Proof.oneCap
theorem runs_unforgeable : RunsUnforgeable := Proof.runsUnforgeable
theorem whole_runs_reduce : WholeRunsReduce := Proof.wholeRunsReduce
theorem runs_calls : RunsCalls := Proof.runsCalls
theorem whole_runs_unforgeable : WholeRunsUnforgeable := Proof.wholeRunsUnforgeable
theorem whole_runs_standard : WholeRunsStandard := Proof.wholeRunsStandard
theorem whole_runs_at_design : WholeRunsAtDesign := Proof.wholeRunsAtDesign_of written_at_design keys_size
theorem listed : Listed := Proof.listed
theorem refusing : Refusing := Proof.refusing
theorem capped_reduce : CappedReduce := Proof.cappedReduce
theorem runs_solver_calls : RunsSolverCalls := Proof.runsSolverCalls
theorem runs_deployed : RunsDeployed := Proof.runsDeployed
theorem runs_deployed_at_design : RunsDeployedAtDesign := Proof.runsDeployedAtDesign_of whole_runs_at_design
end ExactSeeds.Joined
