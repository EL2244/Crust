import Graupel.Proof.Signer.WCSpec
import Graupel.Proof.Signer.WCText
noncomputable section
namespace Graupel.Proof.Signer.W.Chain
open Classical Finset Function Common MeasureTheory
open Graupel (Key)
open Graupel (RealPair chance)

def Apart (A : Mat) : Prop := ∀ wt k k', k ≠ k' → roundedHigh (offsetPoint A wt k) ≠ roundedHigh (offsetPoint A wt k')

def Cells : Prop := ∀ r A mu aw sh y,
  chance (unif (Vec 6 Fq)) (fun w => ∃ j, points r A mu (steered w aw sh) j = y) ≤ .ofReal eCell

end Graupel.Proof.Signer.W.Chain
