import Common.MLDSA
open Common

noncomputable section
namespace Shared.Games
open Classical Finset Function
open scoped ENNReal

abbrev Rho := Fin 32 → Fin 256

def Solves' : Prop := ∀ (A : Mat) (tk : Vec 6 Fq) (z : Vec 5 Fq) (h : Vec 6 Bool) (o : Out),
  let c := sampleInBall o
  let w1 := fun i => useHint (h i) ((A.app z - scale c fun i => ((high tk i).val * 2 ^ 13 : Fq)) i)
  size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk))) ≤ 724481

end Shared.Games
