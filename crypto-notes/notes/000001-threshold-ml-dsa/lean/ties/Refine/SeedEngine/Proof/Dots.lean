import Refine.SeedEngine.Proof.Dots.Shorts
import Refine.SeedEngine.Proof.Dots.Bits
/-! # Dots in the check -/
namespace Refine.SeedEngine.Batch.Check.Proof

theorem joins_holds : Joins := Dots.joins
theorem joinsShorts_holds : JoinsShorts := Dots.shorts_spec
theorem joinsBits_holds : JoinsBits := Dots.bits_spec

end Refine.SeedEngine.Batch.Check.Proof
