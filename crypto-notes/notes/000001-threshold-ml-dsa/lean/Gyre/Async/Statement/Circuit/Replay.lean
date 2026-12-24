import Gyre.Async.Statement.Circuit.Base
/-! # Running a circuit on forms, one call at a time

A game that models an engine does not run the signing circuits as programs. Instead, it asks which values each step
opens, given the values that earlier steps opened. This module gives that reading.

`opens` lists the calls that open values, together with the shared values that each call opens. It assumes three
things: fresh values come from a supply, the hash is `H`, and each opening gets the next answer of a list. `ends`
gives the result of the circuit on the same reading.

`Consistent` says that each answer is the value of its call under an evaluation `φ`. Gyre.Async.Proof.Forms.Ideal
shows that such answers exist.

The shared values that a game uses are the scalar forms of Gyre.Async.Statement.Circuit.Forms. -/
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

variable {S : Type} [AddCommGroup S] [Module Fq S] {α : Type}

/-- The calls of the circuit `c` that open values, in order. The reading has three parts:
- the fresh values of the run are `sup u`, `sup (u + 1)` and on;
- `H` answers each call of the hash;
- the openings get the answers `ans` in turn.

A coordinate missing from an answer reads as 0. The list ends in one of three ways:
- it includes the first call for which no answer is left, and stops after it;
- it stops when the circuit returns;
- it stops at a coin.

The circuits of the protocol draw no coins. -/
def opens (H : Bytes → Out) (sup : ℕ → S) : Circ S α → ℕ → List (List Fq) → List (Op S)
  | .ret _, _, _ => []
  | .coin _ _, _, _ => []
  | .ask (.fresh n) k, u, ans => opens H sup (k fun i => sup (u + i)) (u + n) ans
  | .ask (.hash x) k, u, ans => opens H sup (k (H x)) u ans
  | .ask (.reveal n v) k, u, ans => .reveal n v :: match ans with
      | [] => []
      | a :: ans => opens H sup (k fun i => a.getD i 0) u ans
  | .ask (.multiply n x y l) k, u, ans => .multiply n x y l :: match ans with
      | [] => []
      | a :: ans => opens H sup (k fun i => a.getD i 0) u ans

/-- The result of the circuit `c` on the same reading as `opens`. It is `some a` when the circuit returns `a` exactly when
the answers `ans` are used up. It is `none` in three cases:
- the circuit returns with answers left over;
- an opening finds no answer left;
- the circuit reaches a coin. -/
def ends (H : Bytes → Out) (sup : ℕ → S) : Circ S α → ℕ → List (List Fq) → Option α
  | .ret a, _, [] => some a
  | .ret _, _, _ :: _ => none
  | .coin _ _, _, _ => none
  | .ask (.fresh n) k, u, ans => ends H sup (k fun i => sup (u + i)) (u + n) ans
  | .ask (.hash x) k, u, ans => ends H sup (k (H x)) u ans
  | .ask (.reveal _ _) k, u, ans => match ans with
      | [] => none
      | a :: ans => ends H sup (k fun i => a.getD i 0) u ans
  | .ask (.multiply _ _ _ _) k, u, ans => match ans with
      | [] => none
      | a :: ans => ends H sup (k fun i => a.getD i 0) u ans

def value (φ : S →ₗ[Fq] Fq) : Op S → List Fq
  | .reveal _ v => List.ofFn (φ ∘ v)
  | .multiply _ x y l => List.ofFn ((φ ∘ x) * (φ ∘ y) - φ ∘ l)
  | _ => []

def Consistent (φ : S →ₗ[Fq] Fq) (H : Bytes → Out) (sup : ℕ → S) (c : Circ S α) (u : ℕ)
    (ans : List (List Fq)) : Prop :=
  ∀ j (h : j < ans.length), ∃ op, (opens H sup c u (ans.take j))[j]? = some op ∧ ans[j] = value φ op

theorem getD_ofFn {n : ℕ} (f : Fin n → Fq) : (fun i : Fin n => (List.ofFn f).getD i 0) = f := by
  funext i
  simp [List.getD_eq_getElem?_getD]

end Forms
end Gyre.Async.Arith
