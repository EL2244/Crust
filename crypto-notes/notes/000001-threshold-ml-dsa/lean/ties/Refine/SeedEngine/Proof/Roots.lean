import Refine.SeedEngine.Proof.Roots.Digits
import Refine.SeedEngine.Proof.Roots.Gamma
/-! # Bits and trits modulo q, and the map γ -/
namespace Refine.SeedEngine.Proof

theorem roots_holds : Roots := fun a b o n hl hn ha ra =>
  ⟨Roots.bits_spec a o n hl hn ha ra, fun hb rb => Roots.trits_spec a b o n hl hn ha ra hb rb⟩
theorem bitsAndTrits_holds : BitsAndTrits := Roots.bitsAndTrits
theorem gammaCalls_holds : GammaCalls := Roots.gammaCalls

end Refine.SeedEngine.Proof
