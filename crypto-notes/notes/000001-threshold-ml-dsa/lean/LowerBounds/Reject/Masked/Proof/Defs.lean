import LowerBounds.Reject.Masked.Proof.Normal
/-! # The steps of the proof, as separate facts about normal vectors -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal InnerProductSpace

/-- If the projections on the `U h` sum to at least `lam` on `W`, resampling in `W` moves a function by at most `1 / lam` times
what resampling in each `U h` moves it. -/
def SweepGap : Prop :=
  ∀ (α : Type) [Fintype α] (T : ℕ) (U : Fin T → Submodule ℝ (Euc α)) (W : Submodule ℝ (Euc α)) (lam : ℝ) (f : Euc α → ℝ),
    0 ≤ lam → (∀ h, U h ≤ W) → (∀ x, lam * ‖W.starProjection x‖ ^ 2 ≤ ∑ h, ‖(U h).starProjection x‖ ^ 2) →
    Measurable f → MemLp f 2 (normal α) →
    ENNReal.ofReal lam * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f (mix W x y)) ^ 2) ∂normal α ∂normal α ≤
      ∑ h, ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f (mix (U h) x y)) ^ 2) ∂normal α ∂normal α

/-- A smoothed function has a bounded mean square under the shifted density, also when a part of `g` is resampled. -/
def TiltBound : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (B : Euc β →L[ℝ] Euc α) (s ρ : ℝ), 1 < s → 0 ≤ ρ → ρ ^ 2 = (s - 1) / (s + 1) →
    ∃ N : Euc β → ℝ≥0∞, Measurable N ∧ ∫⁻ z, N z ∂normal β ≤ ENNReal.ofReal (exp ((s - 1) * frob B / 2)) ∧
      ∀ (U : Submodule ℝ (Euc α)) (z : Euc β) (F : Euc α → ℝ≥0∞), Measurable F →
        ∫⁻ g, ∫⁻ y, ENNReal.ofReal (ratio B z (mix U g y)) * smooth ρ F g ^ 2 ∂normal α ∂normal α ≤
          N z * ∫⁻ g, F g ^ 2 ∂normal α

/-- The mean of the weight `W(x + √(1 - t) Y)` over a standard normal `Y`. -/
def cut (K t x : ℝ) : ℝ := tail ((K - x) / √(1 - t)) / tail K

/-- The part along `e` of `cut K (θ + θ') ⟨d + d', g⟩ - cut K θ' ⟨d', g⟩`. -/
def part {α : Type} [Fintype α] (K θ θ' : ℝ) (d d' e g : Euc α) : ℝ :=
  ∫ u in (0 : ℝ)..1, (⟪e, g⟫_ℝ + u * ⟪e, d⟫_ℝ * (u * ⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ - K) / (1 - θ' - u ^ 2 * θ)) *
    gaussianPDFReal 0 (1 - θ' - u ^ 2 * θ).toNNReal (u * ⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ - K) / tail K

/-- The parts are measurable in all vectors, add up, and give the whole difference at `e = d`. -/
def PartSum : Prop :=
  ∀ (α : Type) [Fintype α] (K θ θ' : ℝ), 0 ≤ θ → 0 ≤ θ' → θ + θ' < 1 →
    Measurable (fun p : Euc α × Euc α × Euc α × Euc α => part K θ θ' p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (∀ (ι : Type) (s : Finset ι) (e : ι → Euc α) d d' g, part K θ θ' d d' (∑ J ∈ s, e J) g = ∑ J ∈ s, part K θ θ' d d' (e J) g) ∧
    ∀ d d' g : Euc α, ‖d‖ ^ 2 = θ →
      part K θ θ' d d' d g = cut K (θ + θ') (⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ) - cut K θ' ⟪d', g⟫_ℝ

/-- A part has mean zero along each subspace that holds `e`. -/
def PartMean : Prop :=
  ∀ (α : Type) [Fintype α] (K θ θ' : ℝ) (U : Submodule ℝ (Euc α)) (d d' e g : Euc α), 0 ≤ θ → 0 ≤ θ' → θ + θ' < 1 →
    e ∈ U → ⟪e, d'⟫_ℝ = 0 → Integrable (fun y => part K θ θ' d d' e (mix U g y)) (normal α) ∧
      ∫ y, part K θ θ' d d' e (mix U g y) ∂normal α = 0

/-- A part is the smoothing of the part of the longer vectors. -/
def PartSmooth : Prop :=
  ∀ (α : Type) [Fintype α] (K θ θ' ρ : ℝ) (d d' e g : Euc α), 0 < ρ → ρ < 1 → θ + θ' < ρ ^ 2 → ‖d‖ ^ 2 = θ → ‖d'‖ ^ 2 = θ' →
    ⟪d, d'⟫_ℝ = 0 → ⟪e, d'⟫_ℝ = 0 → ‖part K θ θ' d d' e g‖ₑ ≤
      smooth ρ (fun y => ‖part K (θ / ρ ^ 2) (θ' / ρ ^ 2) (ρ⁻¹ • d) (ρ⁻¹ • d') (ρ⁻¹ • e) y‖ₑ) g

/-- The mean square of a part, against that of the whole difference. -/
def PartNorm : Prop :=
  ∀ (α : Type) [Fintype α] (K θ θ' : ℝ) (d d' e : Euc α), 0 < θ → θ + θ' < 1 → ‖d‖ ^ 2 = θ → ‖d'‖ ^ 2 = θ' →
    ⟪d, d'⟫_ℝ = 0 → ⟪e, d'⟫_ℝ = 0 → both K θ' ≤ both K (θ + θ') ∧
      ∫⁻ g, ‖part K θ θ' d d' e g‖ₑ ^ 2 ∂normal α ≤ ENNReal.ofReal (‖e‖ ^ 2 / θ * (both K (θ + θ') - both K θ'))

/-- The length of a linear image stays near its root mean square. -/
def Spread : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (B : Euc β →L[ℝ] Euc α) (l m a : ℝ), (∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) →
    frob B = m ^ 2 → 0 < m → 0 ≤ a → 4 * a * l < 1 →
    ∫⁻ z, ENNReal.ofReal (exp (a * (‖B z‖ - m) ^ 2)) ∂normal β ≤
      ENNReal.ofReal (1 / √(1 - 2 * a * l) + 1 / √(1 - 4 * a * l) - 1)

/-- Inverse moments of real order from a bound on the Laplace transform. -/
def Inverse : Prop :=
  ∀ (Z ι : Type) [MeasurableSpace Z] [Fintype ι] (μ : Measure Z) [IsProbabilityMeasure μ] (Q : Z → ℝ) (A w : ι → ℝ) (a j : ℝ),
    Measurable Q → (∀ z, 0 ≤ Q z) → 1 ≤ j → (∀ r, 0 ≤ A r) → (∀ r, 0 ≤ w r) → ∑ r, w r = 1 → (∀ r, j * w r < a) →
    (∀ r, 0 < w r → 0 < A r) → (∀ t, 0 ≤ t → ∫ z, exp (-(Q z * t)) ∂μ ≤ ∏ r, (1 + A r * t) ^ (-a)) →
    ∫⁻ z, ENNReal.ofReal (Q z) ^ (-j) ∂μ ≤ ENNReal.ofReal ((∏ r, (w r / (A r * (a - j * w r))) ^ w r) ^ j)

/-- The model in standard units. The hidden values are `g`, the pieces are `y`, and the shifted pieces are `z = y + Bᵀ g`. -/
structure Frame (α β ι D : Type) (T L : ℕ) [Fintype α] [Fintype β] [MeasurableSpace D] where
  data : Measure D
  B : D → Euc β →L[ℝ] Euc α
  acc : D → Euc α → Euc β → ℝ≥0
  /-- The hidden directions of level `r`. -/
  P : Fin (L + 1) → Submodule ℝ (Euc α)
  /-- What the coalitions of level `r` see of `z`. -/
  V : Fin (L + 1) → Submodule ℝ (Euc β)
  /-- What coalition `J` lacks. -/
  U : ι → Submodule ℝ (Euc α)
  level : ι → Fin (L + 1)
  first : Fin T → ι
  /-- The term of coalition `J` in a vector of the span. -/
  term : ι → Euc α →L[ℝ] Euc α
  /-- The number `1 + 1 / μ_J`. -/
  cost : ι → ℝ

namespace Frame
variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [Fintype ι] [MeasurableSpace D] (F : Frame α β ι D T L)

/-- The chance of a pass. -/
def pass : ℝ≥0∞ := ∫⁻ d, ∫⁻ g, ∫⁻ y, F.acc d g y ∂normal β ∂normal α ∂F.data

/-- The density of `z` on a pass, over the standard normal density. -/
def dens (d : D) (z : Euc β) (g : Euc α) : ℝ := F.acc d g (z - (F.B d).adjoint g) * ratio (F.B d) z g

/-- The part of `B z` on level `r`. Its length is `χ_r`. -/
def score (d : D) (r : Fin (L + 1)) : Euc β →L[ℝ] Euc α := (F.P r).starProjection ∘L F.B d

/-- The vector `d_r` of squared length `θ r` that points against the part of `B z` on level `r`. -/
def dir (θ : Fin (L + 1) → ℝ) (d : D) (z : Euc β) (r : Fin (L + 1)) : Euc α :=
  -(√(θ r) / ‖F.score d r z‖) • F.score d r z

/-- What all steps use: measurable maps, orthogonal levels that hold `B z`, the shares `θ` of the squared length `b2`, the
stretch `l`, and inverse moments of order `j`. -/
def Sound (θ Γ : Fin (L + 1) → ℝ) (b2 l j : ℝ) : Prop :=
  IsProbabilityMeasure F.data ∧ Measurable (fun p : D × Euc β => F.B p.1 p.2) ∧
    Measurable (fun p : D × Euc α => (F.B p.1).adjoint p.2) ∧
    Measurable (fun p : D × Euc α × Euc β => F.acc p.1 p.2.1 p.2.2) ∧ (∀ d g y, F.acc d g y ≤ 1) ∧
    (Pairwise fun r r' => F.P r ⟂ F.P r') ∧ (∀ d z, F.B d z = ∑ r, F.score d r z) ∧
    (∀ r, 0 ≤ θ r) ∧ ∑ r, θ r = 1 ∧ 0 < b2 ∧ (∀ r, 0 < Γ r) ∧ (∀ d r, frob (F.score d r) = θ r * b2) ∧
    (∀ d r z, ‖F.score d r z‖ ^ 2 ≤ θ r * l * ‖z‖ ^ 2) ∧
    ∀ d r, 0 < θ r → ∫⁻ z, ENNReal.ofReal (‖F.score d r z‖ ^ 2 / θ r) ^ (-j) ∂normal β ≤ ENNReal.ofReal ((Γ r * b2) ^ (-j))

/-- The coalitions of level 0 see all of `z`, so its density hardly moves when what one of them lacks is resampled. -/
def Early (lam ε : ℝ) : Prop :=
  (∀ h, F.U (F.first h) ≤ F.P 0) ∧
    (∀ x, lam * ‖(F.P 0).starProjection x‖ ^ 2 ≤ ∑ h, ‖(F.U (F.first h)).starProjection x‖ ^ 2) ∧
    ∀ h, ∫⁻ d, ∫⁻ z, ∫⁻ g, ∫⁻ y, ENNReal.ofReal (hell (F.dens d z g) (F.dens d z (mix (F.U (F.first h)) g y)))
      ∂normal α ∂normal α ∂normal β ∂F.data ≤ 2 * (ENNReal.ofReal ε * F.pass)

/-- The geometry of the later levels. -/
def LateShape : Prop :=
  Antitone F.V ∧ (∀ d r z, z ∈ (F.V r)ᗮ → F.score d r z = 0) ∧ (∀ J r, F.level J < r → F.U J ⟂ F.P r) ∧
    (∀ J, 0 < F.cost J) ∧ (∀ J x, F.term J x ∈ F.U J) ∧
    ∀ r, ∀ x ∈ F.P r, ∑ J with F.level J ≤ r, F.term J x = x ∧ ∑ J with F.level J ≤ r, ‖F.term J x‖ ^ 2 / F.cost J ≤ ‖x‖ ^ 2

/-- A function that `J` can compute up to what it lacks, with mean zero there, has a small mean on passes. -/
def LateError (ε : ℝ) : Prop :=
  ∀ (J : ι) (f : D → Euc β → Euc α → ℝ) (a b : ℝ), Measurable (fun p : D × Euc β × Euc α => f p.1 p.2.1 p.2.2) →
    (∀ d z z' g, z - z' ∈ (F.V (F.level J))ᗮ → f d z g = f d z' g) →
    (∀ d z g, Integrable (fun y => f d z (mix (F.U J) g y)) (normal α) ∧ ∫ y, f d z (mix (F.U J) g y) ∂normal α = 0) →
    0 ≤ a → 0 ≤ b →
    ∫⁻ d, ∫⁻ z, ∫⁻ g, ENNReal.ofReal (ratio (F.B d) z g) * ‖f d z g‖ₑ ^ 2 ∂normal α ∂normal β ∂F.data ≤
      ENNReal.ofReal (a ^ 2) →
    ∫⁻ d, ∫⁻ z, ∫⁻ g, ∫⁻ y, ENNReal.ofReal (ratio (F.B d) z (mix (F.U J) g y)) * ‖f d z g‖ₑ ^ 2
      ∂normal α ∂normal α ∂normal β ∂F.data ≤ ENNReal.ofReal (b ^ 2) →
    |∫ p, F.dens p.1 p.2.1 p.2.2 * f p.1 p.2.1 p.2.2 ∂F.data.prod ((normal β).prod (normal α))| ≤
      √(ε * F.pass.toReal) * (a + b)

/-- The chance of a pass under the weight that is averaged over level 0. -/
def passLate (θ : Fin (L + 1) → ℝ) (K : ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ z, ∫⁻ g, ENNReal.ofReal (F.dens d z g * cut K (1 - θ 0) ⟪∑ r with r ≠ 0, F.dir θ d z r, g⟫_ℝ)
    ∂normal α ∂normal β ∂F.data

/-- The weighted mean of the bound `exp ⟨B z, g⟩` on the density. -/
def weighed (θ : Fin (L + 1) → ℝ) (K : ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ∫⁻ z, ∫⁻ g in {g | K < ⟪∑ r, F.dir θ d z r, g⟫_ℝ}, ENNReal.ofReal (exp ⟪F.B d z, g⟫_ℝ / tail K)
    ∂normal α ∂normal β ∂F.data

end Frame

/-- The later levels cost at most their errors. -/
def LateStep : Prop :=
  ∀ (α β ι D : Type) (T L : ℕ) [Fintype α] [Fintype β] [Fintype ι] [MeasurableSpace D] (F : Frame α β ι D T L)
    (θ Γ : Fin (L + 1) → ℝ) (b2 l j ε K s : ℝ), F.Sound θ Γ b2 l j → 0 < j → F.LateShape → F.LateError ε → 0 < ε → 1 < s →
    (s + 1) / (s - 1) * (1 - θ 0) < 1 →
    F.pass ≤ F.passLate θ K + ENNReal.ofReal (2 * √(ε * F.pass.toReal) * exp ((s - 1) * b2 / 4) *
      √(both K ((s + 1) / (s - 1) * (1 - θ 0)) * ∑ r with r ≠ 0 ∧ θ r ≠ 0, ∑ J with F.level J ≤ r, F.cost J))

/-- The first level. The constant `c` is `√2 B` in general, and `1 + B` if the first level holds the whole shift. -/
def EarlyStep : Prop :=
  ∀ (α β ι D : Type) (T L : ℕ) [Fintype α] [Fintype β] [Fintype ι] [MeasurableSpace D] (F : Frame α β ι D T L)
    (θ Γ : Fin (L + 1) → ℝ) (b2 l j ε K lam x c : ℝ), F.Sound θ Γ b2 l j → 0 < j → F.Early lam ε → 0 < ε → 0 < lam → 0 < θ 0 →
    0 < x → x < 1 → (c = √2 * √(1 / tail K) ∨ θ 0 = 1 ∧ c = 1 + √(1 / tail K)) →
    F.passLate θ K ≤ ENNReal.ofReal (1 / (1 - x)) * F.weighed θ K + ENNReal.ofReal (c ^ 2 * T * ε / (lam * x)) * F.pass

/-- The weighted density. With the whole shift on the first level there is no loss. -/
def WeighStep : Prop :=
  ∀ (α β ι D : Type) (T L : ℕ) [Fintype α] [Fintype β] [Fintype ι] [MeasurableSpace D] (F : Frame α β ι D T L)
    (θ Γ : Fin (L + 1) → ℝ) (b2 l j K κ : ℝ), F.Sound θ Γ b2 l j → 0 < K → 0 < κ →
    κ ≤ depth K κ * √b2 * ∏ r, Γ r ^ (θ r / 2) →
    (θ 0 = 1 → κ / 2 ≤ j → F.weighed θ K ≤ ENNReal.ofReal (exp (-κ))) ∧
    ∀ a a' ω : ℝ, a.HolderConjugate a' → κ * a / 2 ≤ j → 2 * a' * l < 1 →
      1 / √(1 - a' * l) + 1 / √(1 - 2 * a' * l) - 1 ≤ exp (a' * ω) → F.weighed θ K ≤ ENNReal.ofReal (exp (-κ + ω))

end LowerBounds.Reject.Masked
