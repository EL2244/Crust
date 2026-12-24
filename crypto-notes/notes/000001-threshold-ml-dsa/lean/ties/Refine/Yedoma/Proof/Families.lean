import Refine.Yedoma.Statement.Families
import Refine.Yedoma.Proof.Key
/-! # Keys on a family are refused -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Refine.SeedEngine.Proof

theorem offFamilies : OffFamilies := fun W _ k h => ⟨fun x => ⟨(off_family W x k h).1, (off_family W x k h).2, by
    obtain ⟨b, e, -⟩ := spec_imp_exists ((onProfiles W).2.2 x.group.profile).1
    unfold party.Party.new
    rw [e, bind_tc_ok, (off_family W x k h).1]
    cases b <;> simp⟩, fun c dealer kems fresh few => by
  unfold keygen.Keygen.new
  simp [recorded_eq W k dealer few, profile_sealed, sealed_eq, family_eq, family_empty, h]⟩

end Refine.Yedoma.Proof
