import Common.Hops.Statement.LastCall
import Quantum.Lift.Statement.Circuits
/-! # The circuits that a reduction makes of a quantum adversary

Around a quantum adversary `A`, the layer `L` is the circuit `A.through L`: the adversary's own registers, operations, slots
and layers, with the layer's classical code between them and its answers as the routines. Two steps bring it to the usual
model, in which a slot adds one answer of one oracle. Dead branches are cut before they pass the count of classical calls.
Then a routine of `k` calls becomes single queries: `2 k` in general, `2 k - 1` if its last call adds its code to a value that the
earlier answers fix, and one if it forwards a call or gives a value. Each step keeps the operations that it finds, and
adds fixed permutations of basis states. -/
noncomputable section
namespace Common.Hop
open Classical Function Quantum Quantum.Unrolled

namespace Widen
variable {Q α : Type} {R : Q → Type} {S : Regs} (G : Type) [Fintype G] [AddCommGroup G]
/-- The registers with a further value in `G` beside each answer. -/
abbrev wider (S : Regs) : Regs := { X := S.X, V := S.V × G, W := S.W, K := S.K }
def split : (wider G S).Basis ≃ S.Basis × (Fin S.K → G) where
  toFun z := ((z.1, fun i => (z.2.1 i).1, z.2.2), fun i => (z.2.1 i).2)
  invFun y := (y.1.1, fun i => (y.1.2.1 i, y.2 i), y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
/-- The same tree on the wider registers. Operations act on the old part, and routines add `0` in `G`. -/
def pad : Tree S Q R α → Tree (wider G S) Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => pad (k b)
  | .ask x k => .ask x fun r => pad (k r)
  | .act m op k => .act m (fun i => widen (split G) (op i)) fun i => pad (k i)
  | .layer l f k => .layer l (fun x => (fun v => (v, (0 : G))) <$> f x) (pad k)
/-- The adversary with the group of answers widened by `G`. -/
def padded {I : Type} (A : Quantum.Attacker I Q R α) : Quantum.Attacker I Q R α :=
  ⟨wider G A.S, Unrolled.beside (split G) 0 A.start, fun i => pad G (A.tree i)⟩
end Widen

namespace Last
variable {Q α : Type} {R : Q → Type} {S : Regs} {J : ℕ}
section
variable (o : Q → Bool) (enc : (x : Q) → R x → S.V) (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
/-- The point of the last call and the offset. p is the point of the call before, and c its code. -/
def finalOf (p : Q) (c : S.V) : Prog Q R S.V → Q × S.V
  | .ask x k => if o x then (x, if h : ∃ b, ∀ r, k r = .ret (b + enc x r) then h.choose else 0) else (x₀, 0)
  | .ret b => (p, b - c)
  | .draw .. => (x₀, 0)
def final (x : (wide S S.V J).X) : Q × S.V :=
  finalOf o enc x₀ (point o x₀ (walk enc (f x.1) (get x.2) (J - 1))) (get x.2 (J - 1)) (walk enc (f x.1) (get x.2) J)
def lastCall (x : (wide S S.V J).X) : Prog Q R S.V := .ask (final o enc x₀ f x).1 fun r => .ret (enc _ r)
/-- Adds the offset to each old answer. -/
def offset (z : (wide S S.V J).Basis) : (wide S S.V J).Basis :=
  (z.1, z.2.1, fun i => if i ∈ l then z.2.2.1 i - (final o enc x₀ f (z.1 i)).2 else z.2.2.1 i, z.2.2.2)
/-- Exchanges the old and the new answers. -/
def trade (z : (wide S S.V J).Basis) : (wide S S.V J).Basis := (z.1, z.2.2.1, z.2.1, z.2.2.2)
end
variable (o : Q → Bool) (enc : (x : Q) → R x → S.V)
/-- Makes the calls from number m on, makes the last call on the old answers, and erases the others. -/
def around (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) :
    (m n : ℕ) → Tree (wide S S.V J) Q R α → Tree (wide S S.V J) Q R α
  | _, 0, k => step (offset o enc x₀ l f) (step trade (.layer l (lastCall o enc x₀ f) (step trade k)))
  | m, n + 1, k => if h : m < J then .layer l (routine o enc x₀ f m) (step (Unrolled.swap id ⟨m, h⟩)
      (around x₀ l f (m + 1) n (step (Unrolled.swap Neg.neg ⟨m, h⟩) (.layer l (routine o enc x₀ f m) k)))) else k
/-- If no call is marked, each routine is a value, and a layer needs no call. -/
def unrolled (J : ℕ) : Tree S Q R α → Tree (wide S S.V J) Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => unrolled J (k b)
  | .ask x k => .ask x fun r => unrolled J (k r)
  | .act m op k => .act m (fun i => widen split (op i)) fun i => unrolled J (k i)
  | .layer l f k => if hx : ∃ x, o x then around o enc hx.choose l f 0 J (unrolled J k) else step (adds enc l f) (unrolled J k)
end Last

variable {I Q α I' Q' α' V : Type} {R : Q → Type} {R' : Q' → Type}
/-- Routines of `j` calls whose last call adds its code, as `2 j - 1` single queries. -/
def unrolledLast (A : Attacker I Q R α) (o : Q → Bool) (enc : (x : Q) → R x → A.S.V) (j : ℕ) : Attacker I Q R α :=
  ⟨wide A.S A.S.V (j - 1), Unrolled.beside Unrolled.split 0 A.start, fun i => Last.unrolled o enc (j - 1) (A.tree i)⟩
variable (L : Layer I R α I' R' α') (o' : Q' → Bool) (A : Attacker I Q R α) (b : α') (n k : ℕ)
/-- The layer around the adversary, which stops with `b` before a classical call that would pass the count `n`. -/
def core : Attacker I' (Q' ⊕ L.Z) (Two R' L.V) α' := (A.through L).trimmed (Sum.elim o' fun _ => true) b n
/-- The circuit with `2 k` queries a slot, for codes in any finite group. -/
def general [Fintype V] [AddCommGroup V] (code : (y : Q' ⊕ L.Z) → Two R' L.V y → V) :=
  (core L o' A b n).unrolled (Sum.elim o' fun _ => true) code k
/-- The three circuits for codes in the adversary's own group, with `2 k`, `2 k - 1` and one query a slot. -/
def circuits (code : (y : Q' ⊕ L.Z) → Two R' L.V y → A.S.V) : List (Attacker I' (Q' ⊕ L.Z) (Two R' L.V) α') :=
  [general L o' A b n k code, unrolledLast (core L o' A b n) (Sum.elim o' fun _ => true) code k,
    (core L o' A b n).padded (Sum.elim o' fun _ => true) code]
end Common.Hop
