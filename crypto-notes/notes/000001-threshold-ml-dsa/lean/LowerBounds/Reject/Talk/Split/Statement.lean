import LowerBounds.Reject.Talk.Statement
/-! # A public coin may pick the split of the nonce

In `LowerBounds.Reject.Talk` the widths, the split of the nonce's variance and the deviations of the key parts are fixed. Here
a public coin `a`, drawn before the states, picks them, and it picks the data's distribution and the protocol too. So the
coin may hold the challenge. The bound of `Talk.ManyChallenges`, with its factor `J`, stays if each choice meets the
conditions on pieces, challenges and key parts. The weights and `b₀` may read the coin, and one `κ` serves all its
values, so the weakest choice sets the bound, however rare it is. The error is counted in the mean over the coin, so the
proof may err more on some values of the coin than on others.

A split that messages, private coins or the choice among the attempts of a block pick is outside. These limits of
`LowerBounds.Reject.Talk` stay: the Gaussian model, honest play, one attempt on fresh states, all but one party in the
coalition, a statistical proof that reads no public key, hashes as ideal boxes, and a transcript that holds no opening,
in which neither a message nor the verdict reads another party's opening or the public key, except through the
challenge. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Split
open MeasureTheory Real
open LowerBounds.Reject.Gauss (Vec Weights level gain discount)
open scoped ENNReal

variable {T R n J : ℕ} {A D Ω Msg : Type} [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Ω]

/-- The chance of a pass when the coin has the distribution `μ` and picks the protocol `P a`. It is a lower integral if the
chance under `P a` is not measurable in `a`. -/
def pass (μ : Measure A) (P : A → Plain T R n J D Ω Msg) : ℝ≥0∞ := ∫⁻ a, (P a).pass ∂μ

/-- A key-free proof whose simulation also reads the coin. Its error is measurable in the coin, which always holds for
a coin from a countable set with measurable points, and its mean is at most `ε` times the chance of a pass. -/
def KeyFree (μ : Measure A) (P : A → Plain T R n J D Ω Msg) (ε : ℝ) : Prop :=
  ∀ j, ∃ G : A → List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ, (∀ a v k, Measurable (G a v k)) ∧
    Measurable (fun a => (P a).simError j ((P a).chance j) (G a)) ∧
    ∫⁻ a, (P a).simError j ((P a).chance j) (G a) ∂μ ≤ ENNReal.ofReal ε * pass μ P

/-- **A chosen split does not lower the bound**, which is `J` times the bound for one challenge. -/
def LowerBound : Prop :=
  ∀ (T R n J : ℕ) (A D Ω Msg : Type) [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (μ : Measure A) [IsProbabilityMeasure μ] (P : A → Plain T R n J D Ω Msg) (τ ε K κ : ℝ) (b₀ : A → ℝ)
    (w : A → Fin R → ℝ),
    (∀ a, (P a).Ok ∧ (P a).gauss.PiecesOk ∧ (P a).ChallengesOk τ ∧ Weights n τ (w a) ∧ (P a).gauss.Wide τ (w a) (b₀ a) ∧
      κ ≤ level K * √(discount n τ (w a) * T) * b₀ a) →
    0 < τ → 0 < ε → KeyFree μ P ε → 0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 →
    pass μ P ≤ ENNReal.ofReal (J * ((exp (-κ) / (1 - gain ε K)) ^ T / (1 - T * gain ε K)))

end LowerBounds.Reject.Talk.Split
