import QuorumLock.Statement.Span
/-! # The relation among few messages, cut to small groups -/
open Finset
open scoped BigOperators

namespace QuorumLock

def SmallRelation {F : Type} [Field F] {ι G : Type} [DecidableEq G] (K D : ℕ) (x : ι → F) (H : G → Fin K → F) : Prop :=
  ∃ (S : Finset (Option ι)) (grp : Option ι → G) (lam : Option ι → F),
    none ∈ S ∧ (∀ a ∈ S, lam a ≠ 0) ∧ (∀ g, ∃ a ∈ S, grp a = g) ∧
    (∀ g, (S.filter (fun a => grp a = g)).card ≤ D) ∧
    ∑ a ∈ S, lam a • tensor (D := D) (mult (H (grp a))) (point x a) = 0

def SmallRelationBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G]
    [DecidableEq G] (x : ι → F) (n f g K : ℕ),
    Function.Injective x → (∀ i, x i ≠ 0) → 3 ≤ Fintype.card F → 3 * f + 1 ≤ n → g ≤ f →
    Fintype.card ι ≤ n - g → 2 ≤ Fintype.card G →
    tableProb K (SmallRelation (G := G) K (n - f - g) x) ≤
      spanBound (Fintype.card F) K (Fintype.card G) n f g (n - f - g)

def NoSingleMessage : Prop :=
  ∀ (F : Type) [Field F] (ι G : Type) [Unique G] [DecidableEq G] (x : ι → F) (K D : ℕ) (H : G → Fin K → F),
    Function.Injective x → (∀ i, x i ≠ 0) → ¬ SmallRelation K D x H

def Reduce : Prop :=
  ∀ (F : Type) [Field F] (ι G : Type) [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (x : ι → F)
    (K D : ℕ) (H : G → Fin K → F) (vote : ι → Option G),
    Function.Injective x → (∀ i, x i ≠ 0) → 1 ≤ D →
    KeyInSpan K D x H vote → ∃ T : Finset G, 2 ≤ T.card ∧ SmallRelation K D x (fun g : T => H g)

def CodimClosedForm : Prop :=
  ∀ (K r n f g : ℕ), 1 ≤ K → 3 * f + 1 ≤ n → g ≤ f →
    (∃ (N : ℕ) (e : Fin K → ℕ), Admissible r n g (n - f - g) N e) →
    (r : ℤ) * (K - 1) - 2 * K < 2 * (codim K r n g (n - f - g) : ℤ)

def NoLargeRelation : Prop :=
  ∀ (F : Type) [Field F] (ι G : Type) [Fintype ι] [Fintype G] [DecidableEq G] (x : ι → F) (K D : ℕ)
    (H : G → Fin K → F), Fintype.card ι + 1 < Fintype.card G → ¬ SmallRelation K D x H

end QuorumLock
