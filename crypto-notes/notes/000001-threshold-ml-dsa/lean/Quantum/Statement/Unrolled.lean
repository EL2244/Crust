import Quantum.Statement.Shadow
/-! # The circuit that unrolls routines into single queries

Each slot gets j work values. A layer whose routines make j calls becomes j layers that fill the work values with the
codes of the answers, one permutation that adds each routine's value to the old answer, and j layers that erase the work
values again. A permutation after each filling layer exchanges the new answers with one work value of each slot, and one before each erasing layer exchanges
them back with a change of sign. All other steps are the adversary's own, on wider registers. -/
noncomputable section
namespace Quantum.Unrolled
section
open Classical Common Matrix
variable {Q α σ C : Type} {R : Q → Type} {S S' : Regs}
/-- The matrix that reads a vector through the map π of basis states. -/
def pull (π : S.Basis → S.Basis) : Matrix S.Basis S.Basis ℂ := Matrix.of fun z z' => if z' = π z then 1 else 0
/-- An operation with one outcome. -/
def step (π : S.Basis → S.Basis) (k : Tree S Q R α) : Tree S Q R α := .act 0 (fun _ => pull π) fun _ => k
variable [Fintype C] (e : S'.Basis ≃ S.Basis × C)
/-- The old vector beside the fixed value c of the new registers. -/
def beside (c : C) (ψ : S.Basis → ℂ) : S'.Basis → ℂ := fun z => if (e z).2 = c then ψ (e z).1 else 0
/-- The old operation, which leaves the new registers alone. -/
def widen (M : Matrix S.Basis S.Basis ℂ) : Matrix S'.Basis S'.Basis ℂ :=
  Matrix.of fun z z' => if (e z).2 = (e z').2 then M (e z).1 (e z').1 else 0
end
section
open Classical Common
variable {Q α β σ V : Type} {R : Q → Type} {S : Regs} (o : Q → Bool) (enc : (x : Q) → R x → V) (x₀ : Q)
/-- The rest of a routine after an answer with the code v. -/
def onward : Prog Q R β → V → Prog Q R β
  | .ask x k, v => if h : ∃ r, enc x r = v then k h.choose else .ask x k
  | p, _ => p
/-- The point that a routine calls next. A routine that has ended calls x₀, since each input of a layer makes a call. -/
def point : Prog Q R β → Q
  | .ask x _ => if o x then x else x₀
  | _ => x₀
/-- The rest of a routine after the first m codes of w. -/
def walk (p : Prog Q R β) (w : ℕ → V) : ℕ → Prog Q R β
  | 0 => p
  | m + 1 => onward enc (walk p w m) (w m)
/-- The value of a routine that has ended. -/
def out [Zero β] : Prog Q R β → β
  | .ret b => b
  | _ => 0
end
open Classical Common Function
variable {Q α σ : Type} {R : Q → Type} {S : Regs} {V : Type} [Fintype V] [AddCommGroup V] {j : ℕ}
/-- An input holds the old input and j work values. The old answers move into the memory. -/
abbrev wide (S : Regs) (V : Type) [Fintype V] [AddCommGroup V] (j : ℕ) : Regs :=
  { X := S.X × (Fin j → V), V := V, W := (Fin S.K → S.V) × S.W, K := S.K }
/-- The work values and the new answers. -/
abbrev Work (S : Regs) (V : Type) (j : ℕ) := (Fin S.K → Fin j → V) × (Fin S.K → V)
def split : (wide S V j).Basis ≃ S.Basis × Work S V j where
  toFun z := ((fun i => (z.1 i).1, z.2.2.1, z.2.2.2), fun i => (z.1 i).2, z.2.1)
  invFun y := (fun i => (y.1.1 i, y.2.1 i), y.2.2, y.1.2.1, y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
def get (w : Fin j → V) (n : ℕ) : V := if h : n < j then w ⟨n, h⟩ else 0
/-- Exchanges each new answer, read through s, with the work value number m. -/
def swap (s : V → V) (m : Fin j) (z : (wide S V j).Basis) : (wide S V j).Basis :=
  (fun i => ((z.1 i).1, update (z.1 i).2 m (s (z.2.1 i))), fun i => (z.1 i).2 m, z.2.2)
section
variable (o : Q → Bool) (enc : (x : Q) → R x → V) (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
/-- The call number m of each routine. -/
def routine (m : ℕ) (x : (wide S V j).X) : Prog Q R V :=
  .ask (point o x₀ (walk enc (f x.1) (get x.2) m)) fun r => .ret (enc _ r)
/-- Adds each routine's value, read from the work values, to the old answer. -/
def adds (z : (wide S V j).Basis) : (wide S V j).Basis :=
  (z.1, z.2.1, fun i => if i ∈ l then z.2.2.1 i - out (walk enc (f (z.1 i).1) (get (z.1 i).2) j) else z.2.2.1 i, z.2.2.2)
end
variable (o : Q → Bool) (enc : (x : Q) → R x → V)
/-- Makes the calls from number m on, adds the routines' values, and erases the answers in the reverse order. -/
def nest (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) :
    (m n : ℕ) → Tree (wide S V j) Q R α → Tree (wide S V j) Q R α
  | _, 0, k => step (adds enc l f) k
  | m, n + 1, k => if h : m < j then .layer l (routine o enc x₀ f m) (step (swap id ⟨m, h⟩)
      (nest x₀ l f (m + 1) n (step (swap Neg.neg ⟨m, h⟩) (.layer l (routine o enc x₀ f m) k)))) else k
/-- If no call is marked, each routine is a value, and a layer needs no call. -/
def unroll (j : ℕ) : Tree S Q R α → Tree (wide S V j) Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => unroll j (k b)
  | .ask x k => .ask x fun r => unroll j (k r)
  | .act m op k => .act m (fun i => widen split (op i)) fun i => unroll j (k i)
  | .layer l f k => if hx : ∃ x, o x then nest o enc hx.choose l f 0 j (unroll j k) else step (adds enc l f) (unroll j k)
end Quantum.Unrolled
