import LowerBounds.Reject.Masked.Statement
/-! # A joint test under masks: the bound with smaller losses

The model, the chain and the letters are those of `LowerBounds.Reject.Masked.LowerBound`, which follows from the bound here: its
premises give these, and no term here is larger.

* The error of the later levels has the factor `exp((s - 1) b² / 4)`, for any `s > 1`, with no premise that ties `s` to the
  stretch. The correlation is `ϱ = (s + 1) / (s - 1) · late`, which is `(2 s' - 1) · late` for the conjugate `s'` of `s`.
* The coalitions up to a level enter by the plain sum of `1 + 1/μ_J`.
* For small `α' l` the loss `ω` is about `1.5 l`, in place of `3 l`, where `l` bounds the squared stretch of the joint shift.

At 17 of 25, the reference widths, a hard pair and an error of `2^-64` this form gives 30 attempts or more for all sharings (computed in floating point by
`code/calc/variants/masked_sharing_sharp.py`), and the count 27 of `LowerBounds.Reject.Masked.Counts` is proved from
it and the first level. With one level alone, `LowerBounds.Reject.Masked.FirstLevel` is a separate bound, and a better one
for `K ≥ 1`. The limits of `LowerBounds.Reject.Masked` hold here too. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Sharp
open Real Finset
open LowerBounds.Reject.Gauss (discount)

/-- **The lower bound with smaller losses.** Any numbers `j`, `l`, `ω`, `x₁` and `x₂` above the least ones serve. The
other letters are as in `Masked.LowerBound`. -/
def LowerBound : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (τ ε K κ lam ς α α' s j l ω x₁ x₂ : ℝ),
    S.Ok τ → X.Ok S.key → (∀ J, 0 < X.pad J) → X.Shift Ξ → 0 < ε → KeyFree S X.miss X.lack ε →
    0 < K → 0 < κ → 0 < lam → X.Gap lam → X.Peak Ξ ς → ς ≤ 1 → α.HolderConjugate α' → 1 < s →
    let b := T * √(value Ξ * S.base τ)
    let late := 1 - X.share Ξ 0
    let ϱ := (s + 1) / (s - 1) * late
    1 ≤ j → κ * α / 2 ≤ j → (∀ r, b ^ 2 * τ * S.weight τ r / n ≤ l) → (∀ r, 2 * j * τ * S.weight τ r < n) →
    2 * α' * l < 1 → ϱ < 1 → 1 / √(1 - α' * l) + 1 / √(1 - 2 * α' * l) - 1 ≤ exp (α' * ω) →
    √(1 / tail K) * √(2 * T * ε / lam) ≤ x₁ →
    2 * √(ε * exp κ) * exp ((s - 1) * b ^ 2 / 4) *
      √(both K ϱ * ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) ≤ x₂ →
    κ ≤ depth K κ * b * (discount n (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) * discount n (j * τ) (S.weight τ) ^ (late / 2)) →
    x₁ + x₂ < 1 → S.pass ≤ ENNReal.ofReal (exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)))

end LowerBounds.Reject.Masked.Sharp
