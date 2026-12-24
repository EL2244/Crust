import Refine.SeedEngine.Proof.Honest.WideDraw
import Refine.SeedEngine.Proof.Honest.WideForms
import Refine.SeedEngine.Proof.Honest.WideBundles
import Refine.SeedEngine.Proof.Honest.WidePads
/-! # Honest steps modulo 2^n and P -/
namespace Refine.SeedEngine.Batch.Proof

theorem honestWide_holds : HonestWide :=
  ⟨Wide.drawWide_holds, Wide.lowWide_holds, Wide.formWide_holds, Wide.termsWide_holds, Wide.bundlesWide_holds⟩
theorem padsWide_holds : PadsWide := Wide.padsWide_holds

end Refine.SeedEngine.Batch.Proof
