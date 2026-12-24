import Quantum.Proof.Bridge
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # The parts of Bridge

SideMean draws the side tables whole, and Prune cuts the outcomes that no answers make possible. -/
noncomputable section
namespace Quantum
open Classical Common Matrix MeasureTheory
open scoped ENNReal
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} {S : Regs}

/-- Side tables drawn as they are read have the law of tables drawn whole, with values in the supports. -/
def SideMean : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)),
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (val : Ω → (z : Z) → V z),
    (∀ g z, val g z ∈ (ν z).support) ∧ ∀ (Q α σ : Type) (R : Q → Type) (p : Prog (Q ⊕ Z) (Two R V) α)
      (host : (x : Q) → σ → PMF (R x × σ)) s φ, (Measurable fun g => mean host (fixSide (val g) p) s φ) ∧
      mean host (aside ν p) s φ = ∫⁻ g, mean host (fixSide (val g) p) s φ ∂μ
/-- A path on fixed tables inside the supports is a path of the program that draws them, and fixing commutes with shadows. -/
def SideWalk : Prop := (∀ (Q Z α : Type) (R : Q → Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z)
    (p : Prog (Q ⊕ Z) (Two R V) α) l e, (∀ z, g z ∈ (ν z).support) → Walk (fixSide g p) l e → Walk (aside ν p) l e) ∧
  ∀ (Q Z α : Type) (R : Q → Type) (V : Z → Type) (S : Regs) (g : (z : Z) → V z) (t : Tree S (Q ⊕ Z) (Two R V) α) ψ,
    (t.fixSide g).shadow ψ = fixSide g (t.shadow ψ)
/-- A tree whose branches all follow paths of the shadow, with the same counts and the same law under every host. -/
def Prune : Prop := ∀ (Q α : Type) (R : Q → Type) [Nonempty α] (S : Regs) (t : Tree S Q R α) ψ (a : Q → Bool),
  (∃ o ok q d h, t.Caps o ok q d h ∧ ∀ f, ok f → ∃ j, Law.Plain a f j) →
  ∃ t' : Tree S Q R α, (∀ o ok q d h, t.Caps o ok q d h → t'.Caps o ok q d h) ∧ Paths a t'.skel (t.shadow ψ) ∧
    Alike (t'.shadow ψ) (t.shadow ψ)
/-- Counts of calls can be read on paths. -/
def WalkCalls : Prop := ∀ (Q α : Type) (R : Q → Type) (c : Q → Bool) (p : Prog Q R α) (n : ℕ),
  Law.Calls c p n ↔ ∀ l e, Walk p l e → (l.filter fun y => c y.1).length + (e.elim false c).toNat ≤ n
end Quantum
