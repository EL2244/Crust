import Refine.SeedEngine.Proof.CheckShort.Whole
import Refine.SeedEngine.Proof.CheckShort.Rows
import Refine.SeedEngine.Proof.CheckShort.Cross
import Refine.SeedEngine.Proof.CheckShort.Fold
/-! # The small part of the check modulo p -/
namespace Refine.SeedEngine.Batch.Check.Proof

theorem wholeP_holds : WholeP := fun W => ⟨fun st _ _ n out _ _ hn ho g e => Short.draw_manyP W st n out hn ho g e,
  fun v w size count hv hw h1 h8 _ hl => Short.mixP v w size count hv hw h1 h8 hl⟩
theorem bigP_holds : BigP := fun W P _ _ => ⟨fun _ _ w products hc h hp hw hl => Short.rowsP W hc h hp P w products hw hl,
  fun _ h => ⟨Short.crossP W P h, fun first next a b h8 hf ha hb => Short.foldP W h first h8 hf P next a b ha hb⟩⟩

end Refine.SeedEngine.Batch.Check.Proof
