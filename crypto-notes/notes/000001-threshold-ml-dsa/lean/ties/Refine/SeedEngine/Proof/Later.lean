import Refine.SeedEngine.Proof.Later.Bundle
import Refine.SeedEngine.Proof.Later.Check
import Refine.SeedEngine.Proof.Later.Verdict
/-! # Honest steps of sections 10 and 11 -/
namespace Refine.SeedEngine.Batch.Proof.Later

theorem honestShort_holds : HonestShort :=
  ⟨drawShort_holds, pickShares_holds, formShort_holds, termsParts_holds, alsoShares_holds, bundleShort_holds, runVerdict_holds⟩

end Refine.SeedEngine.Batch.Proof.Later
