import LowerBounds.Reject.Masked.Rows.Statement
import LowerBounds.Reject.Masked.Counts.Proof.Defs
/-! # The steps towards the counts for smaller groups -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows
open Finset
open LowerBounds.Reject.Masked.Counts

/-- The set `S` carries a chain of real coalitions with first pads 1/200, a sum of costs up to `C` and a value of `v` or more. -/
def Carries {T N M : ℕ} (L : ℕ) (C v : ℝ) (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) (S : Sets N T) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → Sets N (T - 1)) (X : Chain T M L ι),
    X.Ok a ∧ (∀ J, X.miss J = miss S (e J)) ∧ (∀ J, X.lack J = ψ (e J)) ∧ (∀ J, 0 < X.pad J) ∧
    (∀ h, X.pad (X.first h) = 1 / 200) ∧ crowd X ≤ C ∧ ∀ Ξ, X.Shift Ξ → v ≤ value Ξ

/-- For each sharing, some signer set carries such a chain. -/
def Placed (T N L : ℕ) (C v : ℝ) : Prop :=
  ∀ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ), Sharing a ψ → ∃ S : Sets N T, Carries L C v a ψ S

/-- On the best sharing, two coalitions that differ in one party have one product, between `lo` and `hi`. -/
def Near (T N : ℕ) (lo hi : ℝ) : Prop :=
  ∀ (M : ℕ) (ψ : Sets N (T - 1) → Fin M → ℝ), Best ψ →
    ∃ γ, lo ≤ γ ∧ γ ≤ hi ∧ ∀ K K' : Sets N (T - 1), #(K.1 ∩ K'.1) = T - 2 → ψ K ⬝ᵥ ψ K' = γ

/-- All products of the best sharing at 7 of 10, by the overlap. -/
def GramSeven : Prop :=
  ∀ (M : ℕ) (ψ : Sets 10 (7 - 1) → Fin M → ℝ), Best ψ → ∃ γ : ℕ → ℝ, (∀ J J', ψ J ⬝ᵥ ψ J' = γ #(J.1 ∩ J'.1)) ∧ γ 6 = 1 ∧
    |γ 5 - 0.39976| ≤ 0.0001 ∧ |γ 4 - 0.15133| ≤ 0.0001 ∧ |γ 3 - 0.00521| ≤ 0.0001 ∧ |γ 2 + 0.09471| ≤ 0.0001

/-- On the best sharing at 7 of 10, each set carries a chain of value 1.61. -/
def PlacedSeven : Prop :=
  ∀ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 10 (7 - 1) → Fin M → ℝ), Sharing a ψ → Best ψ → ∀ S : Sets 10 7, Carries 3 10100 1.61 a ψ S

end LowerBounds.Reject.Masked.Rows
