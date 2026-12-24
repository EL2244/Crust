import Refine.NunatakCores.Statement.Cores
import Rust.Std.Spec
/-! # Profiles for other signers -/
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores

theorem makesCores_holds : MakesCores := fun n f stages sizes => by
  unfold profile.Profile.cores
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  refine ⟨?_, rfl, rfl, rfl⟩
  have l : sizes.val.length = 4 := sizes.property
  subst ha hb hc hd
  refine List.ext_getElem (by simp [l]) fun i hi _ => ?_
  have : i < 4 := by simpa using hi
  interval_cases i <;> simp

end Refine.NunatakCores.Proof
