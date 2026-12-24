import Refine.SeedEngine.Statement.LinkJoined
import Refine.SeedEngine.Statement.Build
/-! # The plans of the builder meet the premises on the rows of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- **The wires of the rows are distinct** in each plan that finish gives on a program of Built. -/
def BuiltApart : Prop := ∀ c n, Built c n → ∀ P ∈ finish c, RowsApart P
/-- The plan has the two lines of dealer d over K. -/
def Lined (P : Plan) (d : Dealer) : Prop :=
  (∃ L ∈ P.lines.val, L.ring = .K ∧ L.count = d.depth ∧ L.form.products.val = [(d.left, d.right)] ∧ L.form.linear = none ∧
    L.wire = some d.claims ∧ L.public = none ∧ L.slot = some 0#usize) ∧
  ∃ L ∈ P.lines.val, L.ring = .K ∧ L.form.products.val = [] ∧ L.form.linear = some d.last ∧ L.wire = none ∧ L.public = none ∧ L.slot = none
/-- **Each dealer has its two lines** in these plans. With 64-bit words, Closes in Statement/Program puts each line in a ring that is checked. -/
def BuiltLines : Prop := ∀ c n, Built c n → ∀ P ∈ finish c, ∀ d ∈ dealers P, Lined P d

end Refine.SeedEngine.Batch.Build
