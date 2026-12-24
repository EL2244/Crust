import Common.Oracle
/-! # Layers between an adversary and what lies below it

A layer is the common shape of a game and of a straight-line reduction. It is fixed before the adversary, and runs it once, from start to end. It
makes the adversary's input from its own, answers the adversary's calls, and turns the adversary's output into its own.
It may call what lies below it (the oracles and the challenger of a hard problem) and private random oracles. -/
noncomputable section
namespace Common
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The adversary takes an input in `I`, makes calls in `Q` and returns a value in `α`. The layer takes an input in `I'`,
makes calls in `Q'` and returns a value in `α'`. It keeps a state in `σ`, and `ν z` is the distribution of its private
oracle at the point `z`. -/
structure Layer (I : Type) {Q : Type} (R : Q → Type) (α I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) where
  (σ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
  (first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × σ)) (host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ))
  (last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α')
/-- The program that the layer makes of the adversary `A`. -/
def Layer.run (L : Layer I R α I' R' α') (A : I → Prog Q R α) (i : I') : Prog Q' R' α' :=
  aside L.ν (L.first i >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2)
end Common
