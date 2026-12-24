import Gyre.Async.Quantum.Statement.BuiltApart
import Gyre.Async.Quantum.Statement.Joined
/-! # Joined claims also carry solvers of the other two forms

The standing claim for a joined program covers solvers built in the `BuiltTwo` form. This module states that a program
that stands for an adversary `A` also carries two other kinds of solver. It carries each `BuiltApart` solver together
with its count of reads. It also carries each `Built` solver with a single count, such as the forms that are closed
under range keys. -/
open Common.Coin
noncomputable section
namespace Quantum
open Classical Common
/-- The wrapper `w` carries the solver `F` at `c`. `w` is well formed for `o`, `mark` and `k`, and `F` on any family `c'`
equals the run of `w` on the coins of `c'`. On `c`, `F` has the distribution of the quantum program that `w` builds
from `B`, and lies within `η` of the one that `w` builds from `A`. Both wrapped adversaries have `q` slots in `d`
layers. -/
def Carried {I Q G α β : Type} {R : Q → Type} {RG : G → Type} {K : Keeps R RG} (w : Wrap K I α β) (A B : Attacker I Q R α)
    (o : Q → Bool) (mark : G → Bool) (i k q d : ℕ) (η : ℝ) (F : (I → Coin.Prog Q R α) → Common.Prog G RG β)
    (c : I → Coin.Prog Q R α) : Prop := w.Ok o mark k ∧ (∀ c', Same (F c') (w.run fun i => ofCoins (c' i))) ∧
  Same (F c) (aside K.ν ((B.wrap w).shadow ())) ∧ Nearby η (F c) (aside K.ν ((A.wrap w).shadow ())) ∧
  ∀ D ∈ [A, B], (D.wrap w).Meets (fun _ => false) (Law.Plain (Sum.elim mark fun _ => true) · i) q d 0
/-- Assume adversary `A` meets its caps and stands for `B` at `c`. Then every `BuiltApart` solver `F` with call count `n`
and read count `r` is carried by some wrapper `w`. That wrapper keeps both counts wherever `P` holds. If `P c` holds,
the wrapped `B` stays live within `n + k * h` marked calls and `r + k * h` reads. Every `Built` solver with one count
`n` is carried in the same way. -/
def StandsApart : Prop := ∀ (I Q G α β : Type) (R : Q → Type) (RG : G → Type) (A B : Attacker I Q R α) o j q d h a η c
  (K : Keeps R RG) mark k n P (F : (I → Coin.Prog Q R α) → Common.Prog G RG β), A.Caps o j q d h → A.Stands o j q d h a η B c →
  let view (c : I → Coin.Prog Q R α) i := ofCoins (c i)
  let live (w : Wrap K I α β) m n := ((B.wrap w).tree ()).Live m B.start (n + k * h)
  (∀ r, BuiltApart K o mark k n r P view F → ∃ w, Carried w A B o mark (j * k) k q d η F c ∧
    (∀ c', P c' → w.Calls o mark (view c') n ∧ w.Reads o (view c') r) ∧
    (P c → live w (Sum.elim mark fun _ => false) n ∧ live w Sum.isRight r)) ∧
  (Built K o mark k n P view F → ∃ w, Carried w A B o mark (j * k) k q d η F c ∧
    (∀ c', P c' → w.Counted o mark (view c') n) ∧ (P c → live w (Sum.elim mark fun _ => true) n))
end Quantum
