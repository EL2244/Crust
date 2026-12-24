import Refine.MoulinUnaided.Statement.Rows
import MoulinUnaided.Statement.Messages
/-! # Rows and openings against the model's rows and claims

The model names rows by ι and the values of a row by κ. The code numbers both. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset
variable {ι κ : Type} {n w : ℕ}

/-- R stores the model's rows h, with row i at e i and value k at m k. -/
def Carries (R : mac.Rows) (first : Bool) (e : ι ≃ Fin n) (m : κ ≃ Fin w) (h : ι → Held κ) : Prop :=
  ∃ S : RowsOf n w, Stores R first S ∧
    ∀ i, h i = ((S.held first (e i)).1, (S.held first (e i)).2.1 ∘ m, (S.held first (e i)).2.2 ∘ m)
/-- Row e i of o opens y₀ i plus the linear form of the claim c i on the model's row h i. -/
def OpensAs [Fintype κ] (o : mac.Opening) (first : Bool) (e : ι ≃ Fin n) (h : ι → Held κ) (c : ι → Claim κ) (y₀ : ι → F) : Prop :=
  ∃ (w : ℕ) (S : RowsOf n w) (a : Fin n → Fin w → F), Opens o first S a (y₀ ∘ e.symm) ∧ ∀ i y,
    (S.held first (e i)).opening ⟨a (e i), y⟩ = (h i).opening (c i) ∧
    (S.held first (e i)).check ⟨a (e i), y⟩ = (h i).check ⟨(c i).a, y⟩
/-- An opening with its returned values, or with none if it claims 0, has the check share δ. -/
def SetChecks (first : Bool) (s : mac.Opening × alloc.vec.Vec U64) (δ : F) : Prop :=
  ∃ (n w : ℕ) (S : RowsOf n w) (a : Fin n → Fin w → F) (y₀ : Fin n → F) (x : Fin (3 * n) → Fp), Opens s.1 first S a y₀ ∧
    (Below P s.2.val x ∨ s.2.val = [] ∧ x = 0) ∧ δ = ∑ r, (S.held first r).check ⟨a r, group x r - y₀ r⟩

variable [X : Ext]
/-- The shares that an opening sends are the model's, and so is its check share on returned values x or on the claim 0. -/
def Shown : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n : ℕ) o first (e : ι ≃ Fin n) (h : ι → Held κ) c y₀,
  OpensAs o first e h c y₀ → 3 * n ≤ Usize.max →
  mac.Opening.shares o ⦃ s => Below P s.val (n := 3 * n)
    (ungroup ((openings h c + if first then y₀ else 0) ∘ e.symm)) ⦄ ∧
  (∀ (l : alloc.vec.Vec U64) (x : Fin (3 * n) → Fp), Below P l.val x →
    SetChecks first (o, l) (checks h fun i => ⟨(c i).a, group x (e i) - y₀ i⟩)) ∧
  SetChecks first (o, alloc.vec.Vec.new U64) (checks h fun i => ⟨(c i).a, -y₀ i⟩)
end Refine.MoulinUnaided
