import Flurry.Proof.Base.BaseOra
import Common.MLDSA
import Common.Oracle
import Common.Basic

/-! # The high part that the verifier recomputes -/

noncomputable section
open Common
namespace Flurry
namespace End
open Classical Finset Function
open scoped ENNReal

variable {α β : Type}

def w1Of (k : PK) (s : Sig) (o : Out) : Vec 6 (ZMod 16) := fun i =>
  useHint (s.h i) ((k.A.app s.z - scale (sampleInBall o) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)

end End
end Flurry
