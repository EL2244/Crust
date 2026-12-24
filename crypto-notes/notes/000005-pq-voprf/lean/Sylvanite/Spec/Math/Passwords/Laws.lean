import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Uc.Functionality
/-!
The setting of the password proofs: the ideal world of Spec/Uc over an arbitrary effect that reads the oracle, masked
at the points that an operation cannot read.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc

/-- The ideal world's oracle. -/
abbrev X := Bytes ⊕ Point
abbrev RX (O : Type) : X → Type := SumR H fun _ => O

/-- An effect with a state of its own whose operations read the oracle. -/
structure Effect (O : Type) where
  E : Type
  RE : E → Type
  τ : Type
  t₀ : τ
  impl : ∀ e, τ → Comp X (RX O) (RE e × τ)
  cost : E → ℕ

variable {O : Type} [Fintype O] [Nonempty O]

instance : ∀ q : X, Fintype (RX O q) := by rintro (q | q) <;> infer_instance
instance : ∀ q : X, Nonempty (RX O q) := by rintro (q | q) <;> infer_instance

open Classical in
/-- The oracle with `blank` at the points of `L`. -/
noncomputable def masked (blank : O) (L : Point → Prop) : ∀ q : X, Comp X (RX O) (RX O q)
  | .inl b => Comp.ask (R := RX O) (.inl b)
  | .inr p => if L p then pure blank else Comp.ask (R := RX O) (.inr p)

/-- The operations of `ef`, each with the set of points that it cannot read. -/
noncomputable def Effect.model (ef : Effect O) (blank : O) : Model X (RX O) :=
  (rom X (RX O)).extend (E := ef.E × (Point → Prop)) (RE := fun e => ef.RE e.1)
    (fun e t => (ef.impl e.1 t).subst (masked blank e.2)) ef.t₀ fun e => ef.cost e.1

noncomputable def Effect.world (ef : Effect O) (bytes : O → Bytes) (blank : O) : World Bytes H O where
  M := ef.model blank
  gate L e := Comp.ask (Q := (ef.E × (Point → Prop)) ⊕ X) (R := SumR (fun e => ef.RE e.1) (RX O))
    (.inl (e.1, fun p => L p ∨ e.2 p))
  bytes := bytes
  blank := blank

instance {P P' : Type} {A : Type} {RP : P' → Type} [Fintype A] [∀ p, Fintype (RP p)] :
    ∀ q : P ⊕ P', Fintype (SumR (fun _ => A) RP q) := by rintro (q | q) <;> infer_instance
instance {P P' : Type} {A : Type} {RP : P' → Type} [Nonempty A] [∀ p, Nonempty (RP p)] :
    ∀ q : P ⊕ P', Nonempty (SumR (fun _ => A) RP q) := by rintro (q | q) <;> infer_instance

end Sylvanite.Pw
