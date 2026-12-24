import Refine.Serac.Statement.Families
import Refine.Serac.Proof.Keys.Write
import Refine.NunatakCores.Proof.Keys.Record
/-! # Keys on a family are refused -/
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine.Proof

theorem offFamilies_holds [serac.Ext] : OffFamilies := fun W k h => ⟨fun x => ⟨(off_family x k h).1, (off_family x k h).2, by
    obtain ⟨b, e, -⟩ := spec_imp_exists (valid_spec W x.group.profile)
    unfold party.Party.new
    rw [e, bind_tc_ok, (off_family x k h).1, bind_tc_ok]
    cases b <;> rfl⟩, fun p d salt few => ⟨fun o own => by
    simp [keygen.Keygen.new, NunatakCores.Proof.recorded_eq W k _ few, sealed_eq, family_eq, family_empty, h],
  by simp [keygen.Keygen.sealed, NunatakCores.Proof.recorded_eq W k _ few, family_eq, family_empty, h]⟩⟩

end Refine.Serac.Proof
