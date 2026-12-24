import Refine.NunatakCores.Statement.Families
import Refine.NunatakCores.Proof.Keys.Record
import Refine.NunatakCores.Proof.Keys.Write
import Refine.NunatakCores.Proof.Profile
/-! # Keys on a family are refused -/
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine.Proof

theorem offFamilies_holds [nunatak_cores.Ext] : OffFamilies := fun W k h => ⟨fun x => ⟨(off_family x k h).1, (off_family x k h).2, by
    obtain ⟨b, e, -⟩ := spec_imp_exists ((rows_holds W).1 x.group.profile)
    unfold party.Party.new
    rw [e, bind_tc_ok, (off_family x k h).1, bind_tc_ok]
    cases b <;> rfl⟩, fun p o g fresh few => by
  unfold keygen.Keygen.new
  simp [recorded_eq W k o few, sealed_eq, family_eq, family_empty, h]⟩

end Refine.NunatakCores.Proof
