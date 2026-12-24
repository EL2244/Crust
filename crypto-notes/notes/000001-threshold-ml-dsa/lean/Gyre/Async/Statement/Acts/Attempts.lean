import Gyre.Async.Statement.Acts.Arithmetic
/-! # The acts of box C

This module defines the acts of box C, in which a member finishes a signing attempt. Steps 6 to 8 of an attempt run
through the acts of OPEN and of certificate entries, under the gate. The gate reads the attempt sets of
`Gyre.Async.Statement.Model.Attempts` (rules C1 to C4).

The model leaves out two parts of rule C5. First, the frame of rule C5 passes on a signature that follows from opened
values and moves no count. Second, the "no result" of rule C5 serves progress alone. -/

namespace Gyre.Async

/-- An act of box C. The single constructor records the signature that an attempt gives, by rule R13. -/
inductive AttemptAct (P A : Type) where
  /-- The act that records the signature that attempt `r` gives in session `s`, by rule R13. -/
  | result (s : Sid P A) (r : ℕ)

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (x : Proc P A)

/-- The outcome of attempt `r` in session `s`, by rule R13. By that rule an outcome follows from the member's own taken
values alone, by a table in the specification. The first component is the index of the MSG that the attempt set of
attempt `r` serves, taken as the length of `msgs` when step 8 starts. The second component is the result of step 8 on
that message. It is `none` when the attempt gives no signature. The outcome is defined once the member has started
step 8 for the mask m of attempt `r` and has decoded its opened values (rule C2). -/
def outcome (s : Sid P A) (r : ℕ) : Option (ℕ × Option A) :=
  (x.startedOn s (.lam r) 1).bind fun pub => (x.openedAt s (.lam r)).bind fun xs => pub.msg.map fun m =>
    (pub.msgs.length, c.attemptResult s (c.shapeOn F s pub) m (valsAt ((.lam r, xs) :: pub.vals)) r)

/-- The result act of rule R13. A live member that has a signature from attempt `r` records it as a fact, together with
the index of the MSG that its attempt set serves. The act is undefined when the member is not live or when the attempt
gives no signature. -/
def actResult (s : Sid P A) (r : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ => (c.outcome F x s r).bind fun z => z.2.map fun sg => { facts := [.result s z.1 sg] }

/-- One act of box C, given as `AttemptAct`. It ignores its first argument, so it reads no signature of an identity key. -/
def actAttempt (_au : P → Signed P A → Bool) (x : Proc P A) : AttemptAct P A → Option (Res P A)
  | .result s r => c.actResult F x s r

end Ctx

end Gyre.Async
