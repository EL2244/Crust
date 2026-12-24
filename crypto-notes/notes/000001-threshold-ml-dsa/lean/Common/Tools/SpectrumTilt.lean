import Common.Tools.Subgaussian
import Common.Lattice
/-! # Tilted generating functions

A value has the tilt bound if the mean of `exp(-μ y² + u y)` is at most a factor times its mean for a normal value of variance
`v`. Discrete Gaussians have it, and independent sums keep it: variances add and factors multiply. -/
noncomputable section
namespace Common.Spectrum
open Classical Finset Real MeasureTheory Common.Subgaussian
open scoped ENNReal
variable {X Y ι κ β : Type} [Fintype ι] [Fintype κ]

/-- The mean of `exp(-μ y² + u y)` for a normal value `y` of mean 0 and variance `v`. -/
def normalTilt (v μ u : ℝ) : ℝ := (√(1 + 2 * μ * v))⁻¹ * exp (u ^ 2 * v / (2 * (1 + 2 * μ * v)))
/-- The tilt bound for one value, at the tilt `μ`. -/
def TiltAt (ν : PMF β) (f : β → ℝ) (v μ : ℝ) (C : ℝ≥0∞) : Prop := ∀ u : ℝ,
  mean ν (fun b => .ofReal (exp (-μ * f b ^ 2 + u * f b))) ≤ C * .ofReal (normalTilt v μ u)
/-- The tilt bound for a vector, as if its coordinates were independent. -/
def Tilt (P : PMF X) (φ : X → ι → ℝ) (v μ : ι → ℝ) (C : ℝ≥0∞) : Prop := ∀ u : ι → ℝ,
  mean P (fun x => .ofReal (exp (∑ i, (-μ i * φ x i ^ 2 + u i * φ x i)))) ≤ C * .ofReal (∏ i, normalTilt (v i) (μ i) (u i))

theorem normalTilt_nonneg (v μ u : ℝ) : 0 ≤ normalTilt v μ u := by unfold normalTilt; positivity

theorem Tilt.mono {P : PMF X} {φ : X → ι → ℝ} {v μ : ι → ℝ} {C C' : ℝ≥0∞} (h : Tilt P φ v μ C) (hC : C ≤ C') :
    Tilt P φ v μ C' := fun u => (h u).trans (by gcongr)
theorem TiltAt.mono {ν : PMF β} {f : β → ℝ} {v μ : ℝ} {C C' : ℝ≥0∞} (h : TiltAt ν f v μ C) (hC : C ≤ C') :
    TiltAt ν f v μ C' := fun u => (h u).trans (by gcongr)

/-- Independent coordinates. -/
theorem TiltAt.pi {B : ι → Type} {P : ∀ i, PMF (B i)} {f : ∀ i, B i → ℝ} {v μ : ι → ℝ} {C : ι → ℝ≥0∞}
    (h : ∀ i, TiltAt (P i) (f i) (v i) (μ i) (C i)) : Tilt (Subgaussian.pi P) (fun y i => f i (y i)) v μ (∏ i, C i) := by
  intro u
  calc mean (Subgaussian.pi P) (fun y => .ofReal (exp (∑ i, (-μ i * f i (y i) ^ 2 + u i * f i (y i)))))
      = ∏ i, mean (P i) (fun b => .ofReal (exp (-μ i * f i b ^ 2 + u i * f i b))) := by
        simp_rw [ofReal_exp_sum]; exact mean_pi_prod P fun i b => .ofReal (exp (-μ i * f i b ^ 2 + u i * f i b))
    _ ≤ ∏ i, C i * .ofReal (normalTilt (v i) (μ i) (u i)) := prod_le_prod' fun i _ => h i (u i)
    _ = _ := by rw [prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ => normalTilt_nonneg _ _ _]

/-- The step of the sum rule on one coordinate. -/
theorem normalTilt_step {v₁ v₂ μ : ℝ} (h1 : 0 ≤ v₁) (h2 : 0 ≤ v₂) (hμ : 0 ≤ μ) (u : ℝ) :
    (∀ y, exp (-μ * y ^ 2 + u * y) * normalTilt v₁ μ (u - 2 * μ * y) = normalTilt v₁ μ u *
      exp (-(μ / (1 + 2 * μ * v₁)) * y ^ 2 + u / (1 + 2 * μ * v₁) * y)) ∧
    normalTilt v₁ μ u * normalTilt v₂ (μ / (1 + 2 * μ * v₁)) (u / (1 + 2 * μ * v₁)) = normalTilt (v₁ + v₂) μ u := by
  have p1 : 0 < 1 + 2 * μ * v₁ := by positivity
  have p2 : 0 < 1 + 2 * μ * (v₁ + v₂) := by positivity
  have e : 1 + 2 * (μ / (1 + 2 * μ * v₁)) * v₂ = (1 + 2 * μ * (v₁ + v₂)) / (1 + 2 * μ * v₁) := by field_simp; ring
  refine ⟨fun y => ?_, ?_⟩
  · unfold normalTilt
    rw [mul_left_comm, mul_assoc (√(1 + 2 * μ * v₁))⁻¹, ← exp_add, ← exp_add]
    congr 2
    field_simp
    ring
  · unfold normalTilt
    rw [e, Real.sqrt_div' _ p1.le, mul_mul_mul_comm, ← exp_add]
    have s1 := Real.sqrt_pos.2 p1
    have s2 := Real.sqrt_pos.2 p2
    congr 1
    · field_simp
    · congr 1
      field_simp
      ring

/-- The sum rule. A first draw `y` gives `ψ y`, and a second draw, whose distribution may read the first, adds to it. -/
theorem Tilt.bind {P : PMF Y} {Q : Y → PMF X} {φ : X → ι → ℝ} {ψ : Y → ι → ℝ} {v₁ v₂ μ : ι → ℝ} {C₁ C₂ : ℝ≥0∞}
    (h1 : ∀ i, 0 ≤ v₁ i) (h2 : ∀ i, 0 ≤ v₂ i) (hμ : ∀ i, 0 ≤ μ i)
    (hQ : ∀ y, Tilt (Q y) (fun x i => φ x i - ψ y i) v₁ μ C₁) (hP : Tilt P ψ v₂ (fun i => μ i / (1 + 2 * μ i * v₁ i)) C₂) :
    Tilt (P.bind Q) φ (v₁ + v₂) μ (C₁ * C₂) := by
  intro u
  rw [mean_bind]
  have inner : ∀ y, mean (Q y) (fun x => .ofReal (exp (∑ i, (-μ i * φ x i ^ 2 + u i * φ x i)))) ≤
      (C₁ * .ofReal (∏ i, normalTilt (v₁ i) (μ i) (u i))) * .ofReal (exp (∑ i,
        (-(μ i / (1 + 2 * μ i * v₁ i)) * ψ y i ^ 2 + u i / (1 + 2 * μ i * v₁ i) * ψ y i))) := by
    intro y
    have e : ∀ x, ENNReal.ofReal (exp (∑ i, (-μ i * φ x i ^ 2 + u i * φ x i))) =
        .ofReal (exp (∑ i, (-μ i * ψ y i ^ 2 + u i * ψ y i))) *
        .ofReal (exp (∑ i, (-μ i * (φ x i - ψ y i) ^ 2 + (u i - 2 * μ i * ψ y i) * (φ x i - ψ y i)))) := fun x => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← sum_add_distrib]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [mean_mul]
    refine (mul_le_mul' le_rfl (hQ y fun i => u i - 2 * μ i * ψ y i)).trans (le_of_eq ?_)
    rw [mul_left_comm, mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (prod_nonneg fun i _ => normalTilt_nonneg _ _ _), exp_sum, exp_sum, ← prod_mul_distrib,
      ← prod_mul_distrib]
    congr 2
    exact prod_congr rfl fun i _ => (normalTilt_step (h1 i) (h2 i) (hμ i) (u i)).1 _
  refine (mean_mono P fun y _ => inner y).trans ?_
  rw [mean_mul]
  refine (mul_le_mul' le_rfl (hP fun i => u i / (1 + 2 * μ i * v₁ i))).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (prod_nonneg fun i _ => normalTilt_nonneg _ _ _), ← prod_mul_distrib]
  congr 2
  exact prod_congr rfl fun i _ => (normalTilt_step (h1 i) (h2 i) (hμ i) (u i)).2

/-- The sum rule for two independent draws. -/
theorem Tilt.add {P₁ : PMF X} {P₂ : PMF Y} {φ₁ : X → ι → ℝ} {φ₂ : Y → ι → ℝ} {v₁ v₂ μ : ι → ℝ} {C₁ C₂ : ℝ≥0∞}
    (h1 : ∀ i, 0 ≤ v₁ i) (h2 : ∀ i, 0 ≤ v₂ i) (hμ : ∀ i, 0 ≤ μ i) (hP₁ : Tilt P₁ φ₁ v₁ μ C₁)
    (hP₂ : Tilt P₂ φ₂ v₂ (fun i => μ i / (1 + 2 * μ i * v₁ i)) C₂) :
    Tilt (P₂.bind fun y => P₁.map (·, y)) (fun z => φ₁ z.1 + φ₂ z.2) (v₁ + v₂) μ (C₁ * C₂) :=
  Tilt.bind h1 h2 hμ (fun y u => by simpa using hP₁ u) hP₂

/-- A map of the draw. -/
theorem Tilt.map {P : PMF X} {g : X → Y} {φ : Y → ι → ℝ} {v μ : ι → ℝ} {C : ℝ≥0∞} :
    Tilt (P.map g) φ v μ C ↔ Tilt P (fun x => φ (g x)) v μ C := by simp only [Tilt, mean_map]

theorem pi_update (P : κ → PMF β) (j : κ) :
    Subgaussian.pi P = (Subgaussian.pi P).bind fun y => (P j).map (Function.update y j) := by
  refine ext_mean fun g => ?_
  rw [mean_bind]
  simp only [mean_map]
  have key (g : (κ → β) → ℝ≥0∞) : mean (Subgaussian.pi P) g = ∑' z : {k // k ≠ j} → β, (∏ k : {k // k ≠ j}, P k (z k)) *
      mean (P j) fun b => g ((Equiv.funSplitAt j β).symm (b, z)) := by
    unfold mean
    rw [← (Equiv.funSplitAt j β).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    have h2 : ∏ k : {k // k ≠ j}, P k ((Equiv.funSplitAt j β).symm (b, z) k) = ∏ k : {k // k ≠ j}, P k (z k) :=
      prod_congr rfl fun k _ => by simp [k.2]
    rw [pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j, h2]
    simp [mul_assoc, mul_left_comm]
  rw [key, key]
  refine tsum_congr fun z => ?_
  congr 1
  have e (b b' : β) : Function.update ((Equiv.funSplitAt j β).symm (b, z)) j b' = (Equiv.funSplitAt j β).symm (b', z) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  simp only [e, mean_const]

/-- The sum rule for many independent draws, each with the bound at all tilts up to `μ`. -/
theorem Tilt.sum {P : κ → PMF β} {φ : κ → β → ι → ℝ} {v : κ → ι → ℝ} {μ : ι → ℝ} {C : κ → ℝ≥0∞} (hv : ∀ k i, 0 ≤ v k i)
    (h : ∀ k, ∀ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i ∧ μ' i ≤ μ i) → Tilt (P k) (φ k) (v k) μ' (C k)) (s : Finset κ) :
    ∀ μ' : ι → ℝ, (∀ i, 0 ≤ μ' i ∧ μ' i ≤ μ i) →
      Tilt (Subgaussian.pi P) (fun y => ∑ k ∈ s, φ k (y k)) (∑ k ∈ s, v k) μ' (∏ k ∈ s, C k) := by
  induction s using Finset.induction_on with
  | empty => intro μ' _ u; simp [normalTilt]
  | insert j s hj ih =>
    intro μ' hμ
    rw [pi_update P j, sum_insert hj, prod_insert hj]
    have ih' := ih (fun i => μ' i / (1 + 2 * μ' i * v j i)) fun i => by
      have h1 := hv j i
      have h2 := (hμ i).1
      exact ⟨by positivity, (div_le_self h2 (by nlinarith [mul_nonneg h2 h1])).trans (hμ i).2⟩
    refine Tilt.bind (hv j) (fun i => ?_) (fun i => (hμ i).1) (fun y => ?_) ih'
    · rw [Finset.sum_apply]; exact sum_nonneg fun k _ => hv k i
    · rw [Tilt.map]
      convert h j μ' hμ using 2 with b
      funext i
      rw [sum_insert hj, Function.update_self, sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hj)]]
      simp

/-- A multiple of a centred discrete Gaussian, for any width `a` below the tilted width. -/
theorem tiltAt_gauss {s μ a : ℝ} (w : ℝ) (ha : 0 < a) (hμ : 0 ≤ μ) (hs : 0 < s)
    (has : a ^ 2 * (1 + 2 * μ * (w ^ 2 * s ^ 2)) ≤ s ^ 2) :
    TiltAt (gauss s 0) (fun z => w * z) (w ^ 2 * s ^ 2) μ (.ofReal (1 + Gauss.delta a)) := by
  intro u
  set D := 1 + 2 * μ * (w ^ 2 * s ^ 2) with hD
  have D0 : 0 < D := by positivity
  have sD := Real.sqrt_pos.2 D0
  set s' := s / √D with hs'
  have s'0 : 0 < s' := div_pos hs sD
  have sq : s' ^ 2 = s ^ 2 / D := by rw [hs', div_pow, Real.sq_sqrt D0.le]
  have as' : a ≤ s' := by
    refine (pow_le_pow_iff_left₀ ha.le s'0.le two_ne_zero).1 ?_
    rw [sq, le_div_iff₀ D0]; exact has
  have t0 := Gauss.theta_pos hs 0
  have key : ∀ z : ℤ, gauss s 0 z * .ofReal (exp (-μ * (w * z) ^ 2 + u * (w * z))) =
      .ofReal (exp (u ^ 2 * (w ^ 2 * s ^ 2) / (2 * D)) / Gauss.theta s 0 * Gauss.rho s' ((z : ℝ) - s' ^ 2 * (u * w))) := by
    intro z
    rw [Gauss.gauss_apply hs.ne', ← ENNReal.ofReal_mul (div_nonneg (Gauss.rho_pos _ _).le t0.le)]
    congr 1
    unfold Gauss.rho
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
    congr 2
    rw [sq]
    field_simp
    rw [hD]
    ring
  unfold mean
  simp_rw [key]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (div_nonneg (exp_pos _).le t0.le) (Gauss.rho_pos _ _).le)
    ((Gauss.summable_rho s'0 _).mul_left _), tsum_mul_left,
    ← ENNReal.ofReal_mul (by linarith [Gauss.delta_nonneg a])]
  apply ENNReal.ofReal_le_ofReal
  have ht := (Gauss.theta_mem ha as' (s' ^ 2 * (u * w))).2
  have hl := Gauss.le_theta_zero hs
  rw [show (∑' z : ℤ, Gauss.rho s' ((z : ℝ) - s' ^ 2 * (u * w))) = Gauss.theta s' (s' ^ 2 * (u * w)) from rfl]
  unfold normalTilt
  rw [← hD, div_mul_eq_mul_div, mul_div_assoc, mul_comm (exp _), ← mul_assoc (1 + Gauss.delta a)]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [div_le_iff₀ t0]
  have hp : 0 < √(2 * π) := by positivity
  have hd := Gauss.delta_nonneg a
  calc _ ≤ s' * √(2 * π) * (1 + Gauss.delta a) := ht
    _ = (1 + Gauss.delta a) * (√D)⁻¹ * (s * √(2 * π)) := by rw [hs']; field_simp
    _ ≤ _ := by gcongr
end Common.Spectrum
