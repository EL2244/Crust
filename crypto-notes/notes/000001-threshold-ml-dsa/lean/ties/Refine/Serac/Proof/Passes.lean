import Refine.Serac.Proof.Passes.Plans
import Refine.Serac.Proof.Passes.Attempts
import Refine.Serac.Proof.Joined.KeygenPlan
/-! # The engine takes the programs -/
namespace Refine.Serac.Proof

theorem passes_holds : Passes := fun W _ _ hp ht hv => ⟨(Joined.keygen_passes W ht hp hv).imp fun _ a => a.1, fun _ _ hS hA =>
  ⟨fun _ _ => Pass.attempts_passes W hp ht hv hS hA, fun one count h =>
    ⟨Pass.nonces_passes W hp ht hv one hS hA count h, Pass.kits_passes W hp ht hv one hS hA count h⟩⟩⟩

end Refine.Serac.Proof
