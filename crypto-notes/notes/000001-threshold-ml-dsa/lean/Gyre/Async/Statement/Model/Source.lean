import Gyre.Async.Statement.Model.Claims
/-! # One source for the signature of an index

A result of the game's circuit is a mark with no value, since the signature follows from opened values. There
`OneSignature` compares two marks. `OneSource` compares what the signature is computed from. -/

namespace Gyre.Async.Ctx

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P) (F : Faults)

/-- The memory `M` holds the start of step 8 of attempt `r` on `pub` and the values `xs` taken for that step, and rule R13
gives the result `sg` from them. The session, `r`, `pub` and `xs` are all that the rule reads. -/
def Signs (M : List (Fact P A)) (s : Sid P A) (r : ℕ) (pub : Pub P A) (xs : List A) (sg : A) : Prop :=
  .used s (.lam r) 1 pub ∈ M ∧ .opened s (.lam r) xs ∈ M ∧ ∃ m ∈ pub.msg,
    c.attemptResult s (c.shapeOn F s pub) m (valsAt ((.lam r, xs) :: pub.vals)) r = some sg

/-- A process that recorded a result for index `j` holds values that give it. Over all honest processes, the values that give
a result for one session and index belong to one attempt, with one `pub` (the DEAL, the messages and the values of the
earlier steps) and one list of values of step 8. -/
def OneSource (σ : State P A) : Prop :=
  (∀ x ∈ σ.procs, ∀ s j sg, .result s j sg ∈ x.mem → ∃ r pub xs, c.Signs F x.mem s r pub xs sg ∧ pub.msgs.length = j) ∧
  ∀ x ∈ σ.procs, ∀ x' ∈ σ.procs, ∀ s r r' pub pub' xs xs' sg sg', c.Signs F x.mem s r pub xs sg →
    c.Signs F x'.mem s r' pub' xs' sg' → pub.msgs.length = pub'.msgs.length → r = r' ∧ pub = pub' ∧ xs = xs'

end Gyre.Async.Ctx
