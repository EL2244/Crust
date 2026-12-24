import Refine.NunatakCores.Proof.Keygen.Claims
import Refine.NunatakCores.Proof.Keygen.Program
/-! # The claims on key generation -/
noncomputable section
namespace Refine.NunatakCores.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Classical
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof
open seed_engine (Abort)
open seed_engine.program (Plan Wire Public Form Family)
open seed_engine.keys (Terms Keys)
open nunatak_cores.profile (Profile)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq rq AllRed IsMatrix used matrixOf)
open Build (word set vec)

theorem starts_holds [nunatak_cores.Ext] : Starts := starts_of programs_holds
theorem hosting_holds [nunatak_cores.Ext] : Hosting := hosting_of programs_holds
theorem steps_holds : Steps := steps_of programs_holds
theorem safe_holds : Safe := safe_of programs_holds

end Refine.NunatakCores.Keygen
