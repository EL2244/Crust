import Shared.Games.SpecRime
open Common

noncomputable section
namespace Shared.GamesRime
open Classical Finset Function
open scoped ENNReal

variable {n m : ℕ}

def Encodings : Prop := (∀ w1, (w1Encode w1).length = 768) ∧ Injective w1Encode ∧
  (∀ k : PK, k.encode.length = 1952) ∧ (∀ k k' : PK, k.encode = k'.encode → k.rho = k'.rho ∧ k.t1 = k'.t1) ∧
  (∀ m o, m ≤ 256 → (take m o).length = m) ∧ ∀ t, dec (enc 23 t) = t
def Solves : Prop := ∀ (A : Mat) (tk : Vec 6 Fq) (z : Vec 5 Fq) (h : Vec 6 Bool) (o : Out),
  let c := sampleInBall o
  let w1 := fun i => useHint (h i) ((A.app z - scale c fun i => ((high tk i).val * 2 ^ 13 : Fq)) i)
  size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk))) ≤ 724481

end Shared.GamesRime
