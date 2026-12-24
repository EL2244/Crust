import Graupel.Proof.Games.Spec
import Graupel.Statement.Plain
open Common

noncomputable section
namespace Graupel.Proof.Games
open Classical Finset Function
open scoped ENNReal

variable {n m : ℕ}

def Encodings : Prop := (∀ w1, (w1Encode w1).length = 768) ∧ Injective w1Encode ∧
  (∀ k : PK, k.encode.length = 1952) ∧ (∀ k k' : PK, k.encode = k'.encode → k.rho = k'.rho ∧ k.t1 = k'.t1) ∧
  (∀ m o, m ≤ 256 → (take m o).length = m) ∧ ∀ t, dec (roundTo 23 t) = t

end Graupel.Proof.Games
