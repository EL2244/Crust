import Graupel.Proof.TwoBindSizes
import Graupel.Proof.TwoBindWitCount
namespace Graupel.Reshare.ZeroRows

theorem claims : Claims := ⟨draws, further, rare, lists, innerProduct, misses⟩
theorem witnesses : Witnesses := ⟨⟨listsMet, fitsOften, listsReached, halvesReached, missesMet⟩,
  ⟨noRange, noFurther, noSpread, noGood, noShort, sharedWeights, rowLeftOut, late⟩,
  twoRows, largerBound, smallerInner, highLane, otherPowers⟩
theorem held : Claims ∧ Witnesses := ⟨claims, witnesses⟩

end Graupel.Reshare.ZeroRows
