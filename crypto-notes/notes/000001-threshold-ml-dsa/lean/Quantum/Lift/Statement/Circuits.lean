import Common.Layer
import Quantum.Statement.Unrolled
import Quantum.Statement.Logged
/-! # The circuits that reductions make of a quantum adversary

Each definition here builds one quantum algorithm from another. The claims of `Lift` name these circuits, so that a reader
sees what runs: the adversary's own operations, the reduction's own classical code, and a few fixed permutations. -/
noncomputable section
namespace Quantum
open Classical Common
variable {Q G Z I J V κ α β σ : Type} {R : Q → Type} {RG : G → Type} {W : Z → Type} {S : Regs}

/-- The code of a straight-line reduction or game: a first step that makes the adversary's input, answers to the
adversary's calls, and a last step on its output. -/
structure Code (I : Type) {Q : Type} (R : Q → Type) (α J : Type) {G : Type} (RG : G → Type) (β : Type) where
  (σ : Type) (first : J → Prog G RG (I × σ)) (host : (x : Q) → σ → Prog G RG (R x × σ)) (last : α → σ → Prog G RG β)
/-- The code around a program, which it runs once. -/
def Code.run (c : Code I R α J RG β) (p : I → Prog Q R α) (j : J) : Prog G RG β :=
  c.first j >>= fun y => (p y.1).serve c.host y.2 >>= fun r => c.last r.1 r.2
/-- The code around a quantum adversary: its registers, first vector, operations, slots and layers, with the code's
classical steps between them and the code's answers as the routines of the layers. -/
def Attacker.inside (A : Attacker I Q R α) (c : Code I R α J RG β) : Attacker J G RG β :=
  ⟨A.S, A.start, fun j => after (c.first j) fun y => (A.tree y.1).serve c.host c.last y.2⟩
/-- The same for a layer, whose private oracles stand beside the oracles below. -/
def Attacker.through (A : Attacker I Q R α) (L : Layer I R α J RG β) : Attacker J (G ⊕ L.Z) (Two RG L.V) β :=
  A.inside ⟨L.σ, L.first, L.host, L.last⟩
/-- The same for code that passes every call on. -/
def Attacker.around (A : Attacker I Q R α) (pre : J → Prog Q R (I × σ)) (post : α → σ → Prog Q R β) : Attacker J Q R β :=
  A.inside ⟨σ, pre, fun x s => (·, s) <$> call x, post⟩
/-- Stops with the output `b` before a classical call that would pass the count `n`. -/
def Attacker.trimmed (A : Attacker I Q R α) (c : Q → Bool) (b : α) (n : ℕ) : Attacker I Q R α :=
  ⟨A.S, A.start, fun i => (A.tree i).cut c b n⟩
/-- Routines of `j` calls as single queries: compute, add, uncompute. -/
def Attacker.unrolled [Fintype V] [AddCommGroup V] (A : Attacker I Q R α) (o : Q → Bool) (enc : (x : Q) → R x → V) (j : ℕ) :
    Attacker I Q R α :=
  ⟨Unrolled.wide A.S V j, Unrolled.beside Unrolled.split 0 A.start, fun i => Unrolled.unroll o enc j (A.tree i)⟩
/-- Draws a key, and answers the private oracles from the tables `tab k`. -/
def Attacker.keyed (A : Attacker I (Q ⊕ Z) (Two R W) α) (ω : PMF κ) (tab : κ → (z : Z) → W z) : Attacker I Q R α :=
  ⟨A.S, A.start, fun i => .draw ω fun k => (A.tree i).fixSide (tab k)⟩

/-! ## Slots whose value is known
A layer of the usual model queries the oracle at each basis state of each slot. Where the value to add is known, the
answer register changes places with a spare register in the uniform state, which no added value changes. -/
namespace Skip
open Unrolled
/-- The routine is one query, or a value. -/
def Known {β : Type} (o : Q → Bool) (enc : (x : Q) → R x → β) (f : Prog Q R β) : Prop := Once o enc f ∨ ∃ v, f = .ret v
abbrev spare (S : Regs) : Regs := { X := S.X, V := S.V, W := (Fin S.K → S.V) × S.W, K := S.K }
def split : (spare S).Basis ≃ S.Basis × (Fin S.K → S.V) where
  toFun z := ((z.1, z.2.1, z.2.2.2), z.2.2.1)
  invFun y := (y.1.1, y.1.2.1, y.2, y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
def amp (S : Regs) : ℝ := (√(Fintype.card (Fin S.K → S.V)))⁻¹
/-- The old vector beside spare registers in the uniform state. -/
def spread (ψ : S.Basis → ℂ) : (spare S).Basis → ℂ := fun z => ψ (split z).1 * amp S
variable (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
def fixedAt (i : Fin S.K) (x : S.X) : Prop := i ∈ l ∧ ∃ v, f x = .ret v
def out {β : Type} [Zero β] : Prog Q R β → β | .ret b => b | _ => 0
def swap (z : (spare S).Basis) : (spare S).Basis :=
  (z.1, fun i => if fixedAt l f i (z.1 i) then z.2.2.1 i else z.2.1 i,
    fun i => if fixedAt l f i (z.1 i) then z.2.1 i else z.2.2.1 i, z.2.2.2)
def adds (z : (spare S).Basis) : (spare S).Basis :=
  (z.1, fun i => if fixedAt l f i (z.1 i) then z.2.1 i - out (f (z.1 i)) else z.2.1 i, z.2.2)
variable (o : Q → Bool) (enc : (x : Q) → R x → S.V)
/-- The routine itself, or a query at x₀ in place of a value. -/
def filled (x₀ : Q) (x : S.X) : Prog Q R S.V := if ∃ v, f x = .ret v then .ask x₀ fun r => .ret (enc x₀ r) else f x
def skip : Tree S Q R α → Tree (spare S) Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => skip (k b)
  | .ask x k => .ask x fun r => skip (k r)
  | .act m op k => .act m (fun i => widen split (op i)) fun i => skip (k i)
  | .layer l f k => if hx : ∃ x, o x then step (swap l f) (.layer l (filled f enc hx.choose)
      (step (swap l f) (step (adds l f) (skip k)))) else step (adds l f) (skip k)
end Skip
export Skip (Known)
def Attacker.padded (A : Attacker I Q R α) (o : Q → Bool) (enc : (x : Q) → R x → A.S.V) : Attacker I Q R α :=
  ⟨Skip.spare A.S, Skip.spread A.start, fun i => Skip.skip o enc (A.tree i)⟩
end Quantum
