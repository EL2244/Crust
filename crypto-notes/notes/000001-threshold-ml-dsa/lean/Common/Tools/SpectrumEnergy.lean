import Common.Tools.SpectrumTilt
import Common.Tools.SpectrumMgf
import Common.Tools.NormSpectral
/-! # From the tilt bound on coefficients to the energies at the roots of `X^256 + 1`

An exponent from `-μ₀` on is a nonnegative exponent less `μ₀`. By Parseval's identity the second part tilts each coefficient,
and the first is a nonnegative quadratic form in an orthogonal family. -/
noncomputable section
namespace Common.Spectrum
open Classical Finset Real MeasureTheory Common.Subgaussian ComplexConjugate
open scoped ENNReal
variable {X ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem quad_weighted_aux [Countable X] {P : PMF X} {W : X → ℝ} {φ : X → ι → ℝ} {v : ι → ℝ} {K : ℝ≥0∞}
    (h : ∀ a : ι → ℝ, mean P (fun x => .ofReal (exp (W x + ∑ i, a i * φ x i))) ≤ K * .ofReal (exp ((∑ i, v i * a i ^ 2) / 2)))
    [DecidableEq κ] {e : κ → ι → ℝ} {n : κ → ℝ} (he : ∀ k l, ∑ i, v i * (e k i * e l i) = if k = l then n k else 0) {μ : κ → ℝ}
    (h0 : ∀ k, 0 ≤ μ k) (h1 : ∀ k, n k * μ k < 1) (s : Finset κ) : ∀ a : ι → ℝ, (∀ k ∈ s, ∑ i, v i * (a i * e k i) = 0) →
    mean P (fun x => .ofReal (exp (W x + ∑ i, a i * φ x i + ∑ k ∈ s, μ k * (∑ i, e k i * φ x i) ^ 2 / 2))) ≤
      K * .ofReal (exp ((∑ i, v i * a i ^ 2) / 2) * ∏ k ∈ s, (√(1 - n k * μ k))⁻¹) := by
  induction s using Finset.induction_on with
  | empty => intro a _; simpa using h a
  | insert k0 s hk ih =>
    intro a ha
    have ha0 : ∑ i, v i * (a i * e k0 i) = 0 := ha k0 (mem_insert_self _ _)
    set a' : ℝ → ι → ℝ := fun g i => a i + √(μ k0) * g * e k0 i
    have hs : ∀ g, ∀ k ∈ s, ∑ i, v i * (a' g i * e k i) = 0 := by
      intro g k hk'
      have hne : k0 ≠ k := fun h => hk (h ▸ hk')
      have : ∑ i, v i * (a' g i * e k i) = ∑ i, v i * (a i * e k i) + √(μ k0) * g * ∑ i, v i * (e k0 i * e k i) := by
        simp only [a', mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [this, he k0 k, if_neg hne, ha k (mem_insert_of_mem hk')]; ring
    have hsq : ∀ g, ∑ i, v i * a' g i ^ 2 = ∑ i, v i * a i ^ 2 + n k0 * μ k0 * g ^ 2 := by
      intro g
      have : ∑ i, v i * a' g i ^ 2 = ∑ i, v i * a i ^ 2 + 2 * (√(μ k0) * g) * ∑ i, v i * (a i * e k0 i) +
          (√(μ k0) * g) ^ 2 * ∑ i, v i * (e k0 i * e k0 i) := by
        simp only [a', mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [this, ha0, he k0 k0, if_pos rfl, mul_pow, Real.sq_sqrt (h0 k0)]; ring
    set B : X → ℝ := fun x => ∑ k ∈ s, μ k * (∑ i, e k i * φ x i) ^ 2 / 2
    have key : ∀ x, ENNReal.ofReal (exp (W x + ∑ i, a i * φ x i + ∑ k ∈ insert k0 s, μ k * (∑ i, e k i * φ x i) ^ 2 / 2)) =
        ∫⁻ g, .ofReal (w g) * .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x)) := by
      intro x
      set y := ∑ i, e k0 i * φ x i
      have e1 : ∀ g, ENNReal.ofReal (w g) * .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x)) =
          .ofReal (exp (W x + ∑ i, a i * φ x i + B x)) * .ofReal (w g * exp ((√(μ k0) * y) * g)) := by
        intro g
        rw [← ENNReal.ofReal_mul (w_pos g).le, ← ENNReal.ofReal_mul (exp_pos _).le]
        congr 1
        have : ∑ i, a' g i * φ x i = ∑ i, a i * φ x i + √(μ k0) * y * g := by
          simp only [a', y, add_mul, sum_add_distrib]; congr 1
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
        rw [this, mul_left_comm, ← exp_add]; congr 2; ring
      simp_rw [e1]
      rw [lintegral_const_mul _ (measurable_w_lin _), lintegral_w_lin, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 2
      rw [sum_insert hk, mul_pow, Real.sq_sqrt (h0 k0)]; simp only [B, y]; ring
    simp_rw [key]
    have hw : Measurable fun g => ENNReal.ofReal (w g) := (Continuous.measurable (by unfold w; fun_prop)).ennreal_ofReal
    have hm : ∀ x, Measurable fun g => ENNReal.ofReal (w g) * .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x)) :=
      fun x => hw.mul (Continuous.measurable (by simp only [a']; fun_prop)).ennreal_ofReal
    rw [mean_lintegral P (fun x g => ENNReal.ofReal (w g) * .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x))) hm]
    have bound : ∀ g, mean P (fun x => ENNReal.ofReal (w g) * .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x))) ≤
        (K * .ofReal (exp ((∑ i, v i * a i ^ 2) / 2) * ∏ k ∈ s, (√(1 - n k * μ k))⁻¹)) *
          .ofReal (w g * exp ((n k0 * μ k0) * g ^ 2 / 2)) := by
      intro g
      rw [mean_mul]
      have := ih (a' g) (hs g)
      calc ENNReal.ofReal (w g) * mean P (fun x => .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x)))
          ≤ .ofReal (w g) * (K * .ofReal (exp ((∑ i, v i * a' g i ^ 2) / 2) * ∏ k ∈ s, (√(1 - n k * μ k))⁻¹)) := by gcongr
        _ = _ := by
          rw [mul_left_comm, mul_assoc, ← ENNReal.ofReal_mul (w_pos g).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [hsq, add_div, exp_add]; ring_nf
    calc ∫⁻ g, mean P (fun x => ENNReal.ofReal (w g) * .ofReal (exp (W x + ∑ i, a' g i * φ x i + B x)))
        ≤ ∫⁻ g, (K * .ofReal (exp ((∑ i, v i * a i ^ 2) / 2) * ∏ k ∈ s, (√(1 - n k * μ k))⁻¹)) *
          .ofReal (w g * exp ((n k0 * μ k0) * g ^ 2 / 2)) := lintegral_mono bound
      _ = _ := by
        rw [lintegral_const_mul _ (Continuous.measurable (by unfold w; fun_prop)).ennreal_ofReal, lintegral_w_sq (h1 k0),
          mul_assoc, ← ENNReal.ofReal_mul (by positivity), prod_insert hk]
        congr 2; ring

/-- Sums of powers of two roots in the upper half plane. -/
theorem sum_roots (j l : Fin 128) : (∑ k : Fin 256, Spectral.zz j ^ (k : ℕ) * Spectral.zz l ^ (k : ℕ) = 0) ∧
    ∑ k : Fin 256, Spectral.zz j ^ (k : ℕ) * conj (Spectral.zz l ^ (k : ℕ)) = if j = l then 256 else 0 := by
  have geo : ∀ r : ℂ, r ^ 256 = 1 → r ≠ 1 → ∑ k : Fin 256, r ^ (k : ℕ) = 0 := fun r h1 h2 => by
    have h4 := geom_sum_mul r 256
    rw [h1, sub_self, Finset.sum_range] at h4
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h2)
  have two : ∀ a b : ℕ, (a + b + 1) % 256 ≠ 0 → ∑ k : Fin 256, Spectral.zz a ^ (k : ℕ) * Spectral.zz b ^ (k : ℕ) = 0 := by
    intro a b hab
    simp only [← mul_pow]
    refine geo _ (by rw [mul_pow, Spectral.zz_pow, Spectral.zz_pow]; ring) fun h => hab ?_
    unfold Spectral.zz at h
    rw [← pow_add, Spectral.om_prim.pow_eq_one_iff_dvd] at h
    omega
  have hj := j.2
  have hl := l.2
  refine ⟨two j l (by omega), ?_⟩
  split_ifs with h
  · subst h
    simp only [Complex.mul_conj', norm_pow, Spectral.zz_norm]
    simp
  · have : j.val ≠ l.val := fun e => h (Fin.ext e)
    simp only [map_pow, Spectral.conj_zz l (by omega)]
    exact two j (255 - l) (by omega)

/-- The real or the imaginary part of the power `k` of the root `j`. -/
def wave (j : Fin 128) (b : Bool) (k : Fin 256) : ℝ :=
  if b then (Spectral.zz j ^ (k : ℕ)).re else (Spectral.zz j ^ (k : ℕ)).im

theorem wave_orth (j l : Fin 128) (b b' : Bool) :
    ∑ k, wave j b k * wave l b' k = if j = l ∧ b = b' then 128 else 0 := by
  obtain ⟨h1, h2⟩ := sum_roots j l
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  have i2 := congrArg Complex.im h2
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    sum_sub_distrib, sum_add_distrib, mul_neg, sum_neg_distrib, Complex.zero_re, Complex.zero_im] at r1 i1 r2 i2
  by_cases h : j = l
  · simp only [if_pos h, Complex.re_ofNat, Complex.im_ofNat] at r2 i2
    cases b <;> cases b' <;> simp [wave, h] <;> subst h <;> linarith
  · simp only [if_neg h, Complex.zero_re, Complex.zero_im] at r2 i2
    cases b <;> cases b' <;> simp [wave, h] <;> linarith

theorem norm_ev_sq (x : Fin 256 → ℝ) (j : Fin 128) :
    ‖Spectral.ev x (Spectral.zz j)‖ ^ 2 = ∑ b, (∑ k, wave j b k * x k) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Fintype.sum_bool]
  simp only [Spectral.ev, wave, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul, if_true,
    Bool.false_eq_true, if_false, mul_comm (x _)]
  ring

/-- The energy at the root `j` of a list of polynomials, each over its squared deviation. -/
def energy (σ : κ → ℝ) (x : κ × Fin 256 → ℝ) (j : Fin 128) : ℝ :=
  ∑ p, ‖Spectral.ev (fun k => x (p, k)) (Spectral.zz j)‖ ^ 2 / σ p ^ 2

theorem energy_nonneg (σ : κ → ℝ) (x : κ × Fin 256 → ℝ) (j : Fin 128) : 0 ≤ energy σ x j :=
  sum_nonneg fun _ _ => by positivity

/-- The joint generating function of the energies. Polynomial `p` has the variance `v p` a coefficient, the tilt
`128 μ₀/σ_p²`, and the weight `256 v_p/σ_p²`. -/
theorem Tilt.energy_le [Countable X] {P : PMF X} {φ : X → κ × Fin 256 → ℝ} {σ v : κ → ℝ} {μ₀ : ℝ} {C : ℝ≥0∞}
    (hσ : ∀ p, σ p ≠ 0) (hv : ∀ p, 0 ≤ v p) (hμ : 0 ≤ μ₀)
    (h : Tilt P φ (fun i => v i.1) (fun i => 128 * μ₀ / σ i.1 ^ 2) C) (l : Fin 128 → ℝ) (hl : ∀ j, -μ₀ ≤ l j)
    (hl' : ∀ j p, l j * (256 * v p / σ p ^ 2) < 1) :
    mean P (fun x => .ofReal (exp (∑ j, l j * energy σ (φ x) j))) ≤
      C * .ofReal (∏ j, ∏ p, (1 - l j * (256 * v p / σ p ^ 2))⁻¹) := by
  set D : κ → ℝ := fun p => 1 + 2 * (128 * μ₀ / σ p ^ 2) * v p with hD
  have D0 : ∀ p, 0 < D p := fun p => by have := hv p; simp only [D]; positivity
  have s0 : ∀ p, 0 < σ p ^ 2 := fun p => by have := hσ p; positivity
  have hW : ∀ a : κ × Fin 256 → ℝ, mean P (fun x => .ofReal (exp (∑ i, -(128 * μ₀ / σ i.1 ^ 2) * φ x i ^ 2 + ∑ i, a i * φ x i))) ≤
      (C * .ofReal (∏ i : κ × Fin 256, (√(D i.1))⁻¹)) * .ofReal (exp ((∑ i, v i.1 / D i.1 * a i ^ 2) / 2)) := by
    intro a
    have := h a
    simp only [sum_add_distrib] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), sum_div, exp_sum, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun i _ => ?_
    unfold normalTilt
    congr 2
    have := (D0 i.1).ne'
    change _ / (2 * D i.1) = _
    field_simp
  let e : κ × Fin 128 × Bool → κ × Fin 256 → ℝ := fun q i => if i.1 = q.1 then wave q.2.1 q.2.2 i.2 else 0
  have he : ∀ q r, ∑ i, v i.1 / D i.1 * (e q i * e r i) = if q = r then 128 * (v q.1 / D q.1) else 0 := by
    rintro ⟨p, j, b⟩ ⟨p', j', b'⟩
    rw [Fintype.sum_prod_type, sum_eq_single p (fun p'' _ hp => by simp [e, hp]) (by simp)]
    by_cases hp : p = p'
    · subst hp
      simp only [e, if_true, ← mul_sum, wave_orth, Prod.mk.injEq, true_and]
      split_ifs <;> ring
    · simp [e, hp]
  have lt : ∀ q : κ × Fin 128 × Bool, 1 - 128 * (v q.1 / D q.1) * (2 * (l q.2.1 + μ₀) / σ q.1 ^ 2) =
      (1 - l q.2.1 * (256 * v q.1 / σ q.1 ^ 2)) / D q.1 := fun q => by
    have := (D0 q.1).ne'
    have := (s0 q.1).ne'
    field_simp
    simp only [D]
    field_simp
    ring
  have hq := quad_weighted_aux hW he (μ := fun q : κ × Fin 128 × Bool => 2 * (l q.2.1 + μ₀) / σ q.1 ^ 2)
    (fun q => div_nonneg (by linarith [hl q.2.1]) (s0 q.1).le)
    (fun q => by have := lt q; have := div_pos (sub_pos.2 (hl' q.2.1 q.1)) (D0 q.1); linarith) univ 0 (by simp)
  have left : ∀ x, ∑ j, l j * energy σ (φ x) j = ∑ i, -(128 * μ₀ / σ i.1 ^ 2) * φ x i ^ 2 + ∑ i, (0 : κ × Fin 256 → ℝ) i * φ x i +
      ∑ q : κ × Fin 128 × Bool, 2 * (l q.2.1 + μ₀) / σ q.1 ^ 2 * (∑ i, e q i * φ x i) ^ 2 / 2 := by
    intro x
    have e1 : ∀ q : κ × Fin 128 × Bool, ∑ i, e q i * φ x i = ∑ k, wave q.2.1 q.2.2 k * φ x (q.1, k) := fun q => by
      rw [Fintype.sum_prod_type, sum_eq_single q.1 (fun p'' _ hp => by simp [e, hp]) (by simp)]
      simp [e]
    simp only [e1, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, energy, mul_sum]
    rw [sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have par := Spectral.parseval128 fun k => φ x (p, k)
    have e2 : ∑ q : Fin 128 × Bool, 2 * (l q.1 + μ₀) / σ p ^ 2 * (∑ k, wave q.1 q.2 k * φ x (p, k)) ^ 2 / 2 =
        ∑ j, (l j + μ₀) * (‖Spectral.ev (fun k => φ x (p, k)) (Spectral.zz j)‖ ^ 2 / σ p ^ 2) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [norm_ev_sq, sum_div, mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [e2]
    simp only [add_mul, sum_add_distrib, ← mul_sum, ← sum_div, par]
    ring
  simp_rw [left]
  refine hq.trans (le_of_eq ?_)
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [lt, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sum_const_zero, zero_div,
    exp_zero, one_mul]
  rw [prod_comm, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [Fintype.prod_prod_type]
  dsimp only
  rw [prod_const, card_univ, Fintype.card_fin, show (√(D p))⁻¹ ^ 256 = ((√(D p))⁻¹ ^ 2) ^ 128 by rw [← pow_mul],
    show ((√(D p))⁻¹ ^ 2) ^ 128 = ∏ _j : Fin 128, (√(D p))⁻¹ ^ 2 by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have a1 := sub_pos.2 (hl' j p)
  rw [prod_const, card_univ, Fintype.card_bool, inv_pow, inv_pow, Real.sq_sqrt (D0 p).le,
    Real.sq_sqrt (div_pos a1 (D0 p)).le]
  have := (D0 p).ne'
  have := a1.ne'
  field_simp

/-- Eleven polynomials in two parts of five and six. -/
theorem Tilt.mgf [Countable X] {P : PMF X} {φ : X → Fin 11 × Fin 256 → ℝ} {σ₁ σ₂ v₁ v₂ μ₀ : ℝ} {C : ℝ≥0∞}
    (h1 : σ₁ ≠ 0) (h2 : σ₂ ≠ 0) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hμ : 0 ≤ μ₀)
    (h : Tilt P φ (fun i => if i.1.val < 5 then v₁ else v₂) (fun i => 128 * μ₀ / (if i.1.val < 5 then σ₁ else σ₂) ^ 2) C) :
    Mgf P (fun x => energy (fun p : Fin 11 => if p.val < 5 then σ₁ else σ₂) (φ x)) (256 * v₁ / σ₁ ^ 2) (256 * v₂ / σ₂ ^ 2) μ₀ C := by
  intro l hl
  have := Tilt.energy_le (σ := fun p : Fin 11 => if p.val < 5 then σ₁ else σ₂) (v := fun p => if p.val < 5 then v₁ else v₂)
    (fun p => by split_ifs <;> assumption) (fun p => by split_ifs <;> assumption) hμ h l (fun j => (hl j).1)
    (fun j p => by split_ifs; exacts [(hl j).2.1, (hl j).2.2])
  refine this.trans (le_of_eq ?_)
  congr 2
  refine prod_congr rfl fun j _ => ?_
  have e : ∀ p : Fin 11, (1 - l j * (256 * (if p.val < 5 then v₁ else v₂) / (if p.val < 5 then σ₁ else σ₂) ^ 2))⁻¹ =
      if p.val < 5 then (1 - l j * (256 * v₁ / σ₁ ^ 2))⁻¹ else (1 - l j * (256 * v₂ / σ₂ ^ 2))⁻¹ := fun p => by split_ifs <;> rfl
  simp only [e, gen]
  generalize (1 - l j * (256 * v₁ / σ₁ ^ 2))⁻¹ = x
  generalize (1 - l j * (256 * v₂ / σ₂ ^ 2))⁻¹ = y
  simp [Fin.prod_univ_succ]
  ring
end Common.Spectrum
