import Refine.Serac.Proof.Programs.Nonces
import Refine.Serac.Proof.Programs.Kits
/-! # The programs for nonces and kits -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical Scripts

theorem noncesStarts_holds [X : serac.Ext] : Nonces.Starts := fun W _ _ S count hp hL =>
  ⟨fun t A => OnNonces.new_runs W S A count hp hL t, fun _ _ _ _ _ _ _ ht e j => by
    obtain ⟨_, h, rfl, -⟩ := spec_imp_exists (OnNonces.new_runs W S _ count hp hL _ _ ht e)
    exact OnNonces.start_runs h j⟩
theorem kitsStarts_holds [X : serac.Ext] : Kits.Starts := fun W _ S count hp =>
  ⟨fun t A r ht e => ⟨OnKits.new_runs W S A count hp t r ht e, by
    obtain ⟨_, h, rfl, -⟩ := spec_imp_exists (OnKits.new_runs W S A count hp t r ht e)
    exact OnKits.plan_runs h⟩, fun _ _ _ _ _ _ ep ht e j => by
    obtain ⟨_, h, rfl, -⟩ := spec_imp_exists (OnKits.new_runs W S _ count hp _ _ ht e)
    exact OnKits.start_runs (ep ▸ h) j⟩

end Refine.Serac.Proof
