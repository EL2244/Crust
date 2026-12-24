import Sylvanite.Spec.Cost.Layer
import Sylvanite.Spec.Math.Cost.Law
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Final.RedEarly
/-! `Code.Fine`: code that is sequential, always returns, and hashes at most `n` strings. -/
open ENNReal Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp Privacy Impl
variable {α : Type} {H : Bytes → Block}
/-- The code is sequential, always returns, and hashes at most `n` strings. -/
structure Code.Fine (f : Code α) (n : ℕ) : Prop where
  seq : f.Seq
  total : f.Total
  few : ∀ H, (f H).asked.length ≤ n

end Sylvanite.Cost
