import Refine.NunatakCores.Proof.Layout.Program
import Refine.NunatakCores.Proof.Layout.Runs
/-! # The claim on layouts -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical

theorem laysOut_holds : LaysOut := fun W p terms preparers o ho => by
  by_cases h : Accepts p terms preparers o
  · obtain ⟨r, e, q⟩ := spec_imp_exists (program_ok W ho h)
    refine spec_mono (new_runs W ho h e) ?_
    rintro _ rfl
    rw [if_pos h]; exact ⟨e, q⟩
  · exact spec_mono (new_refuses W ho h) fun r e => by rw [if_neg h]; exact e

end Refine.NunatakCores.Proof
