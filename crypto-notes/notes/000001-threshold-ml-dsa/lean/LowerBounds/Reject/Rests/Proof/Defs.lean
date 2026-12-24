import LowerBounds.Reject.Rests.Statement
import LowerBounds.Reject.Masked.Proof.Tens
/-! # The steps of the proof, as separate facts about normal vectors -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

/-- The mean square by which resampling in `U` moves a function. -/
def moved {β : Type} [Fintype β] (U : Submodule ℝ (Euc β)) (f : Euc β → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f (mix U x y)) ^ 2) ∂normal β ∂normal β

/-- The vectors that vanish outside the rows in `A`. -/
def rows {T : ℕ} (σ : Type) (A : Finset (Fin T)) : Submodule ℝ (Euc (Fin T × σ)) where
  carrier := {z | ∀ q : Fin T × σ, q.1 ∉ A → z q = 0}
  add_mem' ha hb q hq := by simp [ha q hq, hb q hq]
  zero_mem' _ _ := rfl
  smul_mem' c z hz q hq := by simp [hz q hq]

/-- Row `h` of a vector. -/
def row {T : ℕ} {σ : Type} (h : Fin T) (z : Euc (Fin T × σ)) : Euc σ := WithLp.toLp 2 fun c => z (h, c)

/-- A matrix acts on each polynomial. -/
def app {R n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (u : Euc (Fin R × Fin n)) : Euc (Fin R × Fin m) :=
  WithLp.toLp 2 fun c => ∑ b, C c.2 b * u (c.1, b)

/-- Functions that ignore subspaces which turn with `ω` and together fill `W` cannot be both far from constant on `W` and near
each other. -/
def Turn : Prop :=
  ∀ (β Ω : Type) [Fintype β] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Submodule ℝ (Euc β))
    (U : Ω → Submodule ℝ (Euc β)) (f : Ω → Euc β → ℝ) (lam : ℝ), 0 ≤ lam → lam ≤ 1 → (∀ ω, U ω ≤ W) →
    Measurable (fun p : Ω × Euc β => (U p.1).starProjection p.2) → Measurable (fun p : Ω × Euc β => f p.1 p.2) →
    (∀ ω, ∫⁻ z, ENNReal.ofReal (f ω z ^ 2) ∂normal β ≤ 1) → (∀ ω x y, f ω (mix (U ω) x y) = f ω x) →
    (∀ x, lam * ‖W.starProjection x‖ ^ 2 ≤ ∫ ω, ‖(U ω).starProjection x‖ ^ 2 ∂μ) →
    ENNReal.ofReal lam * ∫⁻ ω, moved W (f ω) ∂μ ≤
      ∫⁻ ω, ∫⁻ ω', ∫⁻ z, ENNReal.ofReal ((f ω z - f ω' z) ^ 2) ∂normal β ∂μ ∂μ

/-- The second and fourth moments of a shifted linear image. -/
def Fourth : Prop :=
  ∀ (α γ : Type) [Fintype α] [Fintype γ] (L : Euc α →L[ℝ] Euc γ) (d : Euc γ) (l : ℝ), 0 ≤ l → (∀ x, ‖L x‖ ^ 2 ≤ l * ‖x‖ ^ 2) →
    MemLp (fun y => ‖d + L y‖ ^ 2) 2 (normal α) ∧ ∫ y, ‖d + L y‖ ^ 2 ∂normal α = ‖d‖ ^ 2 + frob L ∧
      ∫ y, (‖d + L y‖ ^ 2) ^ 2 ∂normal α ≤ (‖d‖ ^ 2 + frob L) ^ 2 + 2 * l * frob L + 4 * l * ‖d‖ ^ 2

/-- A shifted linear image keeps an angle to `k` given directions. -/
def Angle : Prop :=
  ∀ (α γ : Type) [Fintype α] [Fintype γ] (L : Euc α →L[ℝ] Euc γ) (d : Euc γ) (k : ℕ) (e : Fin k → Euc γ) (m l r : ℝ),
    (Pairwise fun i j => ⟪e i, e j⟫_ℝ = 0) → (∀ i, ‖e i‖ ^ 2 = m) → 0 ≤ m → (∀ x, ‖L x‖ ^ 2 ≤ l * ‖x‖ ^ 2) → 0 ≤ l →
    k * l < frob L → ‖d‖ ^ 2 ≤ r * frob L →
    Integrable (fun y => ∑ i, ⟪e i, d + L y⟫_ℝ ^ 2 / ‖d + L y‖ ^ 2) (normal α) ∧
      ∫ y, ∑ i, ⟪e i, d + L y⟫_ℝ ^ 2 / ‖d + L y‖ ^ 2 ∂normal α ≤
        m * (1 - (frob L - k * l) ^ 2 / ((frob L - k * l + 2 * l) * ((1 + r) * frob L)))

/-- A squared length rarely exceeds `θ` times its mean. -/
def Chernoff : Prop :=
  ∀ (α γ : Type) [Fintype α] [Fintype γ] (L : Euc α →L[ℝ] Euc γ) (c θ : ℝ), 0 < c → 1 < θ →
    (∀ x, ‖L x‖ ^ 2 ≤ c * frob L * ‖x‖ ^ 2) →
    normal α {y | θ * frob L < ‖L y‖ ^ 2} ≤ ENNReal.ofReal (exp (-(θ - 1 - log θ) / (2 * c)))

/-- The number `B_N²` from the roots of the shares. -/
def weightOf {T : ℕ} (K : ℝ) (ω : Fin T → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ, (both K (∑ h ∈ A, ω h ^ 2) - 1)) / T.choose k)

/-- At fixed hidden values, a density under the shifted normal is bounded by its weighted mean and by what resampling of
single rows moves. -/
def Point : Prop :=
  ∀ (T : ℕ) (σ : Type) [Fintype σ] [Nonempty σ] (ω : Fin T → ℝ) (δ : Euc (Fin T × σ)) (Φ : Euc (Fin T × σ) → ℝ) (K x : ℝ),
    (∀ h, 0 < ω h) → ∑ h, ω h ^ 2 = 1 → Measurable Φ → (∀ z, 0 ≤ Φ z ∧ Φ z ≤ exp (⟪δ, z⟫_ℝ - ‖δ‖ ^ 2 / 2)) → 1 ≤ K →
    0 < x → x < 1 → ∫⁻ z, ENNReal.ofReal (Φ z) ∂normal _ ≤
      ENNReal.ofReal (1 / (1 - x)) * ∑ h, ENNReal.ofReal (ω h ^ 2) * ENNReal.ofReal (keep K (‖row h δ‖ / ω h)) +
        ENNReal.ofReal ((1 + √(weightOf K ω)) ^ 2 / (2 * x)) * ∑ h, moved (rows σ {h}) fun z => √(Φ z)

/-- The mean of `u` at the length of a linear image lies under its mean at a gamma variable. -/
def KeepMean : Prop :=
  ∀ (α γ : Type) [Fintype α] [Fintype γ] (L : Euc α →L[ℝ] Euc γ) (K m ς : ℝ), 0 ≤ K → 0 < m → 0 < ς → m ≤ frob L →
    (∀ x, ‖L x‖ ^ 2 ≤ ς * frob L * ‖x‖ ^ 2) →
    ∫⁻ y, ENNReal.ofReal (keep K ‖L y‖) ∂normal α ≤ ENNReal.ofReal (kept K m ς)

/-- The ring multiples of a vector split over the pairs of complex roots. -/
def Roots : Prop :=
  ∀ (n n₀ : ℕ), n = n₀ + n₀ → ∃ C : Fin n₀ → Matrix (Fin 2) (Fin n) ℝ,
    (∀ j, ∑ a, ∑ b, C j a b ^ 2 = n ∧ ∀ v : Fin n → ℝ, ∑ a, (∑ b, C j a b * v b) ^ 2 ≤ n / 2 * ∑ b, v b ^ 2) ∧
    ∀ (R : ℕ) (x : Euc (Fin R × Fin n)), ∃ (e : Fin n₀ → Fin 2 → Euc (Fin R × Fin 2)) (m : Fin n₀ → ℝ),
      (∀ j, (Pairwise fun i i' => ⟪e j i, e j i'⟫_ℝ = 0) ∧ (∀ i, ‖e j i‖ ^ 2 = m j) ∧ 0 ≤ m j) ∧ ∑ j, m j ≤ ‖x‖ ^ 2 ∧
      ∀ (u : Euc (Fin R × Fin n)) (c : Fin n → ℝ), ⟪x, ∑ i, c i • app (rot i) u⟫_ℝ ^ 2 ≤
        (∑ j, ∑ i, ⟪e j i, app (C j) u⟫_ℝ ^ 2 / ‖app (C j) u‖ ^ 2) * ‖∑ i, c i • app (rot i) u‖ ^ 2

end LowerBounds.Reject.Rests
