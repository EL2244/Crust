import Gyre.Async.Quantum.Statement.Counts
import Quantum.Witness.Examples
/-! # A witness for all three signers: Deutsch's step on two routines, then one message

This module defines an adversary that runs Deutsch's step on two routines and then sends one message. It also defines
the routines with one call and with two calls that compute a predicate bit. It states two claims: the parity claim
says what this adversary counts, draws and outputs, and the second claim says that an adversary has at most one chance
in a game. -/
noncomputable section
namespace Quantum.Wit
open Classical Common
variable {I Q α : Type} {R : Q → Type}
/-- One slot holds both inputs. The adversary measures the sum of the bits of the two routines `f`, sends the message `m`
and outputs `out` at that sum. -/
def parity (f : Fin 2 → Prog Q R (ZMod 2)) (m : Q) (out : Fin 2 → α) : Attacker I Q R α :=
  ⟨one 2, first 2, fun _ => .layer {0} f (.act 1 signs fun i => .ask m fun _ => .ret (out i))⟩
/-- This routine makes one call at `x` and returns the bit that says whether the answer meets the predicate `t`. -/
def single (x : Q) (t : R x → Prop) : Prog Q R (ZMod 2) := .ask x fun r => .ret (if t r then 1 else 0)
/-- This routine makes two calls, at `x` and then at `y`, and returns the bit that says whether the two answers meet the
predicate `t`. -/
def pair (x y : Q) (t : R x → R y → Prop) : Prog Q R (ZMod 2) := .ask x fun r => single y (t r)
/-- The adversary `parity` has one slot in one layer and one message, draws nothing, and some program with coins plays it.
On fixed answers its output is sure, and it is `out` at the sum of the bits of both routines. -/
def Parity : Prop := ∀ (I Q α : Type) (R : Q → Type) (f : Fin 2 → Prog Q R (ZMod 2)) (m : Q) (out : Fin 2 → α) o ok,
  o m = false → (∀ i, ok (f i)) → (∀ i, NoDraw (f i)) → let A : Attacker I Q R α := parity f m out
  A.Counts o ok 1 1 0 1 ∧ (∀ i, (A.tree i).Drawless) ∧ (∃ c, A.Plays c) ∧
  ∀ i g (v : Fin 2 → ZMod 2), (∀ x, fixed g (f x) = .pure (v x)) →
    fixed g (A.shadow i) = .pure (out (if v 0 + v 1 = 1 then 1 else 0))
/-- An adversary that meets its caps has at most one chance in a game. Any two values that `ChanceIn` allows for it are
equal. -/
def OneChance : Prop := ∀ (I Q G α : Type) (R : Q → Type) (RG : G → Type) [Nonempty α] (A : Attacker I Q R α) o j q d h ν F x x',
  A.Caps o j q d h → A.ChanceIn (RG := RG) o ν F x → A.ChanceIn o ν F x' → x = x'
end Quantum.Wit
