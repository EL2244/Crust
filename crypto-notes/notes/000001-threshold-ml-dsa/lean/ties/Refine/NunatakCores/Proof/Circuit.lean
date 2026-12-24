import Refine.NunatakCores.Proof.Circuit.Runs
import Refine.NunatakCores.Proof.Circuit.Values
/-! # The claims on circuits -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical

theorem runsCircuits_holds : RunsCircuits := runsCircuits
theorem adding_holds : Adding := adding

end Refine.NunatakCores.Proof
