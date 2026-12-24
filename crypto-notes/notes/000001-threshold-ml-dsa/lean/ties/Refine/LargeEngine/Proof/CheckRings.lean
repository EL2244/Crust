import Refine.LargeEngine.Proof.Chk
/-! # The check rings -/
namespace Refine.LargeEngine
open Proof

theorem checkRings_holds : CheckRings := fun _ h =>
  ⟨size_chk h, ofCoefs_coef h, fun f _ => coef_ofCoefs h f, fun y _ => coef_past h y, fun _ hi _ hj => knot_unit h hi hj, modulus_rootOf h⟩

end Refine.LargeEngine
