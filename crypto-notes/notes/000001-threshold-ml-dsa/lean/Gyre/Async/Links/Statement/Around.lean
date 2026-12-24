import Common.Layer
import Quantum.Statement.Built
/-! # A layer around a quantum adversary, as one adversary

A layer that answers each query by one call, with no draw and no change of state, makes a quantum program of a quantum
adversary, beside the layer's private oracles (through). For a bound on adversaries with no such oracles, they become
coins (around): before a layer of queries the program draws the values at all points that the layer may read, one for
each input of a register. No solver should run that form. It has the distribution of the first, which holds the
oracles as random functions, and needs a PRF or an independent family for them. -/
noncomputable section
namespace Gyre.Async.Links
open Classical Common Function Quantum
variable {I Q α I' Q' α' Z β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Regs} (ν : (z : Z) → PMF (V z))

/-- Draws the listed points that the table lacks. -/
def fill : List Z → ((z : Z) → Option (V z)) → (((z : Z) → Option (V z)) → Tree S Q R α) → Tree S Q R α
  | [], T, k => k T
  | z :: l, T, k => match T z with
    | some _ => fill l T k
    | none => .draw (ν z) fun v => fill l (update T z (some v)) k
/-- The private point that a routine calls first. -/
def point : Prog (Q ⊕ Z) (Two R V) β → Option Z | .ask (.inr z) _ => some z | _ => none
/-- The table as a function, with any value where it is empty. -/
def total (T : (z : Z) → Option (V z)) (z : Z) : V z := (T z).getD (ν z).support_nonempty.some
/-- The tree with its private oracles drawn by itself. -/
def absorb : Tree S (Q ⊕ Z) (Two R V) α → ((z : Z) → Option (V z)) → Tree S Q R α
  | .ret a, _ => .ret a
  | .draw p k, T => .draw p fun b => absorb (k b) T
  | .ask (.inl x) k, T => .ask x fun r => absorb (k r) T
  | .ask (.inr z) k, T => match T z with
    | some v => absorb (k v) T
    | none => .draw (ν z) fun v => absorb (k v) (update T z (some v))
  | .act m op k, T => .act m op fun o => absorb (k o) T
  | .layer l f k, T => fill ν (Finset.univ.toList.filterMap fun x => point (f x)) T fun T' =>
      .layer l (fun x => fixSide (total ν T') (f x)) (absorb k T')
/-- The quantum program that the layer L makes of A. It calls the game below and the layer's private oracles. -/
def through (L : Layer I R α I' R' α') (A : Attacker I Q R α) : Attacker I' (Q' ⊕ L.Z) (Two R' L.V) α' :=
  ⟨A.S, A.start, fun i => after (L.first i) fun y => (A.tree y.1).serve L.host L.last y.2⟩
/-- The same program, with those oracles as its coins. -/
def around (L : Layer I R α I' R' α') (A : Attacker I Q R α) : Attacker I' Q' R' α' :=
  ⟨A.S, A.start, fun i => absorb L.ν ((through L A).tree i) fun _ => none⟩
/-- Both act as the layer around A's shadow, and keep the slots and layers. The classical calls are those of the layer
around A's classical steps. -/
def Absorbs : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') (A : Attacker I Q R α)
  o o' c (q d h : ℕ), Law.Pointwise o (Sum.elim o' fun _ => true) 1 L.host → A.Meets c (Law.Plain o · 1) q d h →
  (∀ i, Same ((around L A).shadow i) (L.run A.shadow i) ∧ Same ((around L A).shadow i) (aside L.ν ((through L A).shadow i))) ∧
  (around L A).Meets (fun _ => false) (Law.Plain o' · 1) q d 0 ∧
  (through L A).Meets (fun _ => false) (Law.Plain (Sum.elim o' fun _ => true) · 1) q d 0 ∧
  ∀ c' n i, Law.Calls c' (L.run (fun j => (A.tree j).skel) i) n → Law.Calls c' ((around L A).tree i).skel n
end Gyre.Async.Links
