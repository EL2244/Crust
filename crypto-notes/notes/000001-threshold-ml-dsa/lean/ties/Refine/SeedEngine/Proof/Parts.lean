import Refine.SeedEngine.Proof.Parts.Pads
import Refine.SeedEngine.Proof.Parts.Negated
import Refine.SeedEngine.Proof.Parts.Cells
import Refine.SeedEngine.Proof.Parts.Last
import Refine.SeedEngine.Proof.Terms
/-! # The claims on the free functions of run.rs

putsParts_holds, cuts_holds and lastReads_holds stand in the files above. -/
namespace Refine.SeedEngine.Batch.Proof

theorem covers_holds : Covers := fun W => ⟨Parts.cover_spec W, Parts.negated_spec W⟩
theorem helps_holds : Helps := ⟨Parts.nothing_spec, Parts.clear_fill_spec, Parts.beside_spec, Parts.raise_spec⟩

end Refine.SeedEngine.Batch.Proof
