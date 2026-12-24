import LowerBounds.Reject.Masked.Counts.Statement
import LowerBounds.Reject.Masked.Proof.Frame
/-! # The steps towards the counts at 17 of 25 -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Real Finset
open scoped ENNReal InnerProductSpace

variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The value of the first level of a chain. -/
def one (X : Chain T M L ι) (Ξ : Fin T → Euc (Fin M ⊕ ι)) : ℝ := value fun h => (X.fresh 0).starProjection (Ξ h)

/-- The sum of `1 + 1 / μ_J` over the coalitions of each later level. -/
def crowd (X : Chain T M L ι) : ℝ := ∑ r with r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)

/-- The first level of a chain, as a chain. -/
def head (X : Chain T M L ι) : Chain T M 0 (Fin T) where
  miss h := X.miss (X.first h)
  lack h := X.lack (X.first h)
  block _ h := h
  level _ := 0
  first h := h
  pad h := X.pad (X.first h)

/-- The chain with the pads of the later levels raised by a factor `t`. -/
def raise (X : Chain T M L ι) (t : ℝ) : Chain T M L ι := { X with pad := fun J => if X.level J = 0 then X.pad J else t * X.pad J }

/-- Any test vectors bound the chain value from below. -/
def DualBound : Prop :=
  ∀ (T M L : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) (a : Fin M → ℝ) (Ξ : Fin T → Euc (Fin M ⊕ ι))
    (x : Fin (L + 1) → Fin T → ι → ℝ) (i : ι → Fin T), X.Ok a → X.Shift Ξ → (∀ r h J, r < X.level J → x r h J = 0) →
    (∀ J, i J ∈ X.miss J) →
    ∑ r : Fin (L + 1), ∑ h, (2 * ∑ J, x r h J * (X.avg r (i J) h - X.avg (r + 1) (i J) h) - ‖∑ J, x r h J • X.padded J‖ ^ 2) ≤
      ∑ h, ‖Ξ h‖ ^ 2

/-- Raising the later pads lowers the chain value to any number above the value of the first level. -/
def Raise : Prop :=
  ∀ (T M L : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) (a : Fin M → ℝ) (Ξ : Fin T → Euc (Fin M ⊕ ι))
    (v : ℝ), X.Ok a → (∀ J, 0 < X.pad J) → X.Shift Ξ → one X Ξ < v → v ≤ value Ξ →
    ∃ t Ξ', 1 ≤ t ∧ (raise X t).Shift Ξ' ∧ value Ξ' = v

/-- The first level of a chain and the chain of that level alone have one value. -/
def HeadValue : Prop :=
  ∀ (T M L : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (X : Chain T M L ι) (a : Fin M → ℝ) (Ξ : Fin T → Euc (Fin M ⊕ ι))
    (Ξ₀ : Fin T → Euc (Fin M ⊕ Fin T)), X.Ok a → X.Shift Ξ → (head X).Shift Ξ₀ → (head X).Ok a ∧ value Ξ₀ = one X Ξ

/-- For each sharing, some signer set carries a chain of value 1.84 or more. -/
def Placement : Prop :=
  ∀ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ), Sharing a ψ →
    ∃ (S : Sets 25 17) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e : ι → Sets 25 (17 - 1)) (X : Chain 17 M 3 ι),
      X.Ok a ∧ (∀ J, X.miss J = miss S (e J)) ∧ (∀ J, X.lack J = ψ (e J)) ∧ (∀ J, 0 < X.pad J) ∧
      (∀ h, X.pad (X.first h) = 1 / 200) ∧ crowd X ≤ 88400 ∧ ∀ Ξ, X.Shift Ξ → 1.84 ≤ value Ξ

/-- On the best sharing, two coalitions that differ in one party have a product near 0.5159. -/
def BestGram : Prop :=
  ∀ (M : ℕ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ), Best ψ → ∀ J J' : Sets 25 (17 - 1), #(J.1 ∩ J'.1) = 15 →
    ∃ γ, 0.5157 ≤ γ ∧ γ ≤ 0.516 ∧ ∀ K K' : Sets 25 (17 - 1), #(K.1 ∩ K'.1) = 15 → ψ K ⬝ᵥ ψ K' = γ

/-- What the counts read of the widths: the shift is at least the shortest one, and no polynomial has over a fifth of it. -/
def Wide {D : Type} [MeasurableSpace D] (P : Model 17 11 256 M D) : Prop :=
  0.020277 ^ 2 ≤ P.base 49 ∧ ∀ r, 0 ≤ P.weight 49 r ∧ P.weight 49 r ≤ 1 / 5

/-- The count from a whole chain whose joint shift has the reference length. -/
def LateCount : Prop :=
  ∀ (M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (P : Model 17 11 256 M D) (X : Chain 17 M L ι)
    (Ξ : Fin 17 → Euc (Fin M ⊕ ι)), P.Ok 49 → Wide P → X.Ok P.key → (∀ J, 0 < X.pad J) → (∀ h, X.pad (X.first h) = 1 / 200) →
    crowd X ≤ 88400 → X.Shift Ξ → value Ξ * P.base 49 = 1.84 * 0.020277 ^ 2 → KeyFree P X.miss X.lack (1 / 2 ^ 64) →
    P.pass ≤ 1 / 27

/-- The count from a first level whose shift is long enough alone. -/
def HeadCount : Prop :=
  ∀ (M : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (P : Model 17 11 256 M D) (X : Chain 17 M 0 ι)
    (Ξ : Fin 17 → Euc (Fin M ⊕ ι)), P.Ok 49 → Wide P → X.Ok P.key → (∀ h, X.pad (X.first h) = 1 / 200) → X.Shift Ξ →
    1.84 * 0.020277 ^ 2 ≤ value Ξ * P.base 49 → KeyFree P X.miss X.lack (1 / 2 ^ 64) → P.pass ≤ 1 / 27

/-- The count from a first level with no pads, unit vectors and equal products near 0.5159. -/
def EvenCount : Prop :=
  ∀ (M : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (P : Model 17 11 256 M D) (X : Chain 17 M 0 ι)
    (γ : ℝ), P.Ok 49 → Wide P → X.Ok P.key → (∀ J, X.pad J = 0) → 0.5157 ≤ γ → γ ≤ 0.516 →
    (∀ h h', X.lack (X.first h) ⬝ᵥ X.lack (X.first h') = if h = h' then 1 else γ) →
    KeyFree P X.miss X.lack (1 / 2 ^ 64) → P.pass ≤ 1 / 43

end LowerBounds.Reject.Masked.Counts
