import Gyre.Async.Quantum.Statement.BuiltTwo
/-! # Solvers with separate counts for the problem's oracles and their own oracles

This module defines `BuiltApart`, a variant of `Built` that puts two bounds on the same code. One bound counts the
calls of the problem's oracles. The other counts the calls of the solver's own oracles. As in `Built`, random draws
carry no count. The module also defines `Wrap.Reads`, which gives the count of the solver's own oracle calls. -/
noncomputable section
namespace Quantum
open Classical Common
variable {I Q G α β : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {K : Keeps R RG}
/-- `w.Reads o p r` holds when the wrapper `w`, run around the program family `p`, makes at most `r` calls of the solver's
own oracles, apart from its answers to the calls that `o` marks. It counts only the calls that `Sum.isRight` marks. It does not count calls of the problem's oracles. -/
def Wrap.Reads (w : Wrap K I α β) (o : Q → Bool) (p : I → Prog Q R α) (r : ℕ) : Prop :=
  Law.Spends Sum.isRight w.first r fun y m => w.Own o Sum.isRight (p y.1) y.2 m
/-- `BuiltApart K o a k n r P view F` holds when some wrapper `w` satisfies `w.Ok o a k` and `F c` behaves the same as
`w.run (view c)` for every `c`. Whenever `P c` holds, this code must make at most `n` calls of the problem's oracles
and at most `r` calls of its own oracles, apart from its answers to the calls that `o` marks. -/
def BuiltApart (K : Keeps R RG) (o : Q → Bool) (a : G → Bool) (k n r : ℕ) (P : C → Prop) (view : C → I → Prog Q R α)
    (F : C → Prog G RG β) : Prop := ∃ w : Wrap K I α β, w.Ok o a k ∧ ∀ c, Same (F c) (w.run (view c)) ∧
  (P c → w.Calls o a (view c) n ∧ w.Reads o (view c) r)
end Quantum
