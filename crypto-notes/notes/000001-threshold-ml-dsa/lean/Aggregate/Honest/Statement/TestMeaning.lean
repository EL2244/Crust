import Aggregate.Circuit.Statement.Fidelity.ListMeaning
import Aggregate.Honest.Statement.Test

/-! # What the test on a table shows -/

namespace Aggregate.Honest.Run
open Aggregate.Iop Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields

/-- The numbers that the test reads of a system, for any field of draws, and the table as elements. -/
def numbers {E : Type} [Field E] [Algebra E E4] (S : Sys K E E4) : Lay :=
  ⟨S.ly.mu, S.ly.lu, S.ly.nn, S.ly.nb, S.ly.na, S.ly.mi, S.ly.sl, S.ly.cut, S.MU, S.M, S.lty⟩
@[inherit_doc numbers] noncomputable def tableOf (W : Array UInt64) (y : ℕ) : K := word (W.getD y 0).toNat

/-- **The test on tables is sound.** Let a system have the basis of bits, the matrices of a list and the statement `st`. A
table that passes at the system's type meets its rows, calls and statement. The test on the accumulated claim has no claim of its own,
and the claims on samples cover it. -/
def Sound : Prop := ∀ (E : Type) [Field E] [Algebra E E4] (S : Sys K E E4) L W (st : List UInt64), S.β = β →
  S.Ms = mats L → S.stmt = st.map (word ·.toNat) → witness (numbers S) W L S.ty st = true → S.Witness (tableOf W)

end Aggregate.Honest.Run
