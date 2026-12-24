import Quantum.Statement.Built
/-! # Solvers with two counts of classical calls

The definition `Built` bounds the classical calls of a solver with a single count. That count covers both the calls of
the problem's oracles and the calls of the solver's own oracles. Suppose a solver's honest steps use its tables as
plain functions. Such a solver reads the tables whole at the start, so the single count must include their size.

This module defines `BuiltTwo`, which keeps the same code and adds a second count. The second count covers the calls
of the problem's oracles alone. The module also defines `Wrap.Calls`, the predicate behind that second count.

`BuiltTwo` gives no bound on the entries that an honest step needs. -/
noncomputable section
namespace Quantum
open Classical Common
variable {I Q G α β : Type} {C : Type*} {R : Q → Type} {RG : G → Type} {K : Keeps R RG}
/-- The wrapped code `w`, run on the programs `p`, makes at most `n` of the calls that `a` marks on the problem's oracles.
The count includes none of the calls of the solver's own oracles. -/
def Wrap.Calls (w : Wrap K I α β) (o : Q → Bool) (a : G → Bool) (p : I → Prog Q R α) (n : ℕ) : Prop :=
  Law.Spends (Sum.elim a fun _ => false) w.first n fun y m => w.Own o (Sum.elim a fun _ => false) (p y.1) y.2 m
/-- This is `Built` with two counts. Some wrapper `w` satisfies `w.Ok o a k`, and for every `c` the code `F c` behaves the
same as `w.run (view c)`. When `P c` holds, the code makes at most `n` calls of the problem's oracles, as counted by
`Wrap.Calls`. In that case it also makes at most `Nat.card K.Z + n` calls in all, counted by `Wrap.Counted`. This
total is `n` more than the number of points of its own oracles. -/
def BuiltTwo (K : Keeps R RG) (o : Q → Bool) (a : G → Bool) (k n : ℕ) (P : C → Prop) (view : C → I → Prog Q R α)
    (F : C → Prog G RG β) : Prop := ∃ w : Wrap K I α β, w.Ok o a k ∧ ∀ c, Same (F c) (w.run (view c)) ∧
  (P c → w.Counted o a (view c) (Nat.card K.Z + n) ∧ w.Calls o a (view c) n)
def BuildsTwo : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) (K : Keeps R RG) (w : Wrap K I α β)
  (A : Attacker I Q R α) (p : I → Prog Q R α) o a j k q d h n, w.Ok o a k → A.Caps o j q d h → (∀ i, Alike (p i) (A.shadow i)) →
  w.Calls o a p n → ((A.wrap w).tree ()).Live (Sum.elim a fun _ => false) A.start (n + k * h)
end Quantum
