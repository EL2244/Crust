import Gyre.Async.Statement.Acts.Attempts
import Gyre.Async.Statement.Acts.Dealing
import Gyre.Async.Statement.Acts.Outputs
/-! # The acts of a process

This module, `Gyre.Async.Statement.Acts.All`, collects every act that a process can take in the asynchronous protocol
with an honest majority. Each act either belongs to one of four groups, or is one of the four basic acts of
`Gyre.Async.Statement.Acts.Base`.

The four groups each have a module of their own:
- dealing (box D) in `Gyre.Async.Statement.Acts.Dealing`;
- the arithmetic on boxes O, K, M and P in `Gyre.Async.Statement.Acts.Arithmetic`;
- the attempts in `Gyre.Async.Statement.Acts.Attempts`;
- the outputs and box S in `Gyre.Async.Statement.Acts.Outputs`.

The four basic acts are joining, echoing a decision, holding a decision and sending a frame.

The parameter `au` says whether a party's signature passes. -/

namespace Gyre.Async

/-- An act of a process. It is an act of one of four groups or one of four basic acts. The groups are box D, the boxes O,
K, M and P, the attempts, and the outputs with box S. The basic acts are joining, echoing a decision, holding a
decision and sending a frame. -/
inductive Local (P A : Type) where
  /-- An act of box D (dealing). -/
  | deal (a : DealAct P A)
  /-- An act on the boxes O, K, M and P. -/
  | arith (a : Calc P A)
  /-- An act of the attempts. -/
  | attempts (a : AttemptAct P A)
  /-- An act on the outputs and box S. -/
  | out (a : OutAct P A)
  /-- The process joins `s`. -/
  | join (s : Sid P A)
  /-- The process echoes the decision `k` for `s`. -/
  | echo (s : Sid P A) (k : Dec)
  /-- The process holds the decision `k` for `s`. -/
  | hold (s : Sid P A) (k : Dec)
  /-- The process sends a frame for `s` with the number `l` and the payload `pay`. -/
  | send (s : Sid P A) (l : ℕ) (pay : Pay P A)

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- One act of the process `x` under the flags `F`. The function passes each act to the function of its group or basic
act: `actDealing`, `actCalc`, `actAttempt`, `actOut`, `actJoin`, `actEcho`, `actHold` or `actSend`. Only the four
groups receive the signature check `au`. -/
def Ctx.act (c : Ctx K A P) (F : Faults) (au : P → Signed P A → Bool) (x : Proc P A) : Local P A → Option (Res P A)
  | .deal a => c.actDealing F au x a
  | .arith a => c.actCalc F au x a
  | .attempts a => c.actAttempt F au x a
  | .out a => c.actOut F au x a
  | .join s => c.actJoin F x s
  | .echo s k => c.actEcho F x s k
  | .hold s k => c.actHold F x s k
  | .send s l pay => c.actSend F x s l pay

end Gyre.Async
