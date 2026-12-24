import LowerBounds.Reject.AnyLaw.Covariance.Proof.PieceForm
import LowerBounds.Reject.AnyLaw.Covariance.Proof.PieceWeight
/-! # The bound for one piece

At the response `z` the weight lies on the half-space that points against `(a z, k₂ h)`, where `a z` is a centred linear
image of `z`. The mass of the envelope is at most the chance, over the tail, that a true response meets its own key part
there. At a fixed piece this is the Gaussian event, and it reads the piece only through the length of `(a y, k₂ h)`. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Matrix Finset Function
open LowerBounds.Reject.Gauss (Vec)
open scoped ENNReal NNReal

variable {R n : ℕ}

/-- The centred image of a response under `c r` times `Cᵀ`. -/
def point (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) (μ : Measure (Vec R n)) (z : Vec R n) : Vec R n :=
  fun p => c p.1 * ((∑ a, C a p.2 * z (p.1, a)) - ∫ y, ∑ a, C a p.2 * y (p.1, a) ∂μ)

theorem measurable_point (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) (μ : Measure (Vec R n)) :
    Measurable (point C c μ) := by
  unfold point; fun_prop

theorem measurable_mul' (C : Matrix (Fin n) (Fin n) ℝ) : Measurable (mul (R := R) C) := by
  unfold mul; fun_prop

theorem point_add (C : Matrix (Fin n) (Fin n) ℝ) (c ρ : Fin R → ℝ) (μ : Measure (Vec R n)) (y g : Vec R n) :
    point C c μ (y + mul C fun rk => ρ rk.1 * g rk) = point C c μ y + gram C (fun r => c r * ρ r) *ᵥ g := by
  ext p
  have : ∑ a, C a p.2 * ∑ k, C a k * (ρ p.1 * g (p.1, k)) = ρ p.1 * ∑ a, C a p.2 * ∑ k, C a k * g (p.1, k) := by
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by ring
  simp only [point, Pi.add_apply, gram_mulVec, mul, mul_add, sum_add_distrib, this]
  ring

theorem lintegral_point (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) (μ : Measure (Vec R n)) :
    ∫⁻ y, ENNReal.ofReal (point C c μ y ⬝ᵥ point C c μ y) ∂μ = ∑ r, ENNReal.ofReal (c r ^ 2) * trace C μ r := by
  have e : ∀ y, ENNReal.ofReal (point C c μ y ⬝ᵥ point C c μ y) = ∑ p : Fin R × Fin n, ENNReal.ofReal (c p.1 ^ 2) *
      ‖(∑ a, C a p.2 * y (p.1, a)) - ∫ y, ∑ a, C a p.2 * y (p.1, a) ∂μ‖ₑ ^ 2 := fun y => by
    rw [dotProduct, ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_self_nonneg _]
    refine sum_congr rfl fun p _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      Real.norm_eq_abs, sq_abs, point, ← sq, mul_pow]
  simp_rw [e]
  rw [lintegral_finsetSum _ fun p _ => by fun_prop, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [trace, mul_sum]
  exact sum_congr rfl fun b _ => by rw [lintegral_const_mul _ (by fun_prop), evariance]

/-- From responses to pieces: a shift keeps the measure. -/
theorem lintegral_shift {G V : Type} [MeasurableSpace G] [MeasurableSpace V] [AddCommGroup G] [MeasurableAdd₂ G]
    [MeasurableNeg G] (vol : Measure G) [SFinite vol] [vol.IsAddRightInvariant] (P : Measure V) [SFinite P]
    {w : G × V → ℝ≥0∞} (mw : Measurable w) {f : G → ℝ≥0∞} (mf : Measurable f) {v : V → G} (mv : Measurable v) :
    ∫⁻ z, ∫⁻ p, w (z, p) * f (z - v p) ∂P ∂vol = ∫⁻ y, ∫⁻ p, w (y + v p, p) ∂P ∂vol.withDensity f := by
  have m1 : Measurable fun q : G × V => w q * f (q.1 - v q.2) :=
    mw.mul (mf.comp (measurable_fst.sub (mv.comp measurable_snd)))
  have m2 : Measurable fun q : G × V => w (q.1 + v q.2, q.2) :=
    mw.comp ((measurable_fst.add (mv.comp measurable_snd)).prodMk measurable_snd)
  have m3 : Measurable fun q : G × V => f q.1 * w (q.1 + v q.2, q.2) := (mf.comp measurable_fst).mul m2
  rw [lintegral_lintegral_swap m1.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ mf m2.lintegral_prod_right']
  calc ∫⁻ p, ∫⁻ z, w (z, p) * f (z - v p) ∂vol ∂P = ∫⁻ p, ∫⁻ y, f y * w (y + v p, p) ∂vol ∂P :=
        lintegral_congr fun p => by
          rw [← lintegral_add_right_eq_self _ (v p)]
          simp only [add_sub_cancel_right, mul_comm]
    _ = ∫⁻ y, ∫⁻ p, f y * w (y + v p, p) ∂P ∂vol := (lintegral_lintegral_swap m3.aemeasurable).symm
    _ = _ := lintegral_congr fun y => lintegral_const_mul _ (m2.comp measurable_prodMk_left)

/-- At each response the half-space bounds the envelope. -/
theorem envelope_le_half (h2 : Coins) {F : Vec R n → ℝ≥0} (hF : Measurable F) {ρ : Fin R → ℝ} (hρ : ∀ r, 0 < ρ r)
    (a : Vec R n) (K : ℝ) {a₀ : ℝ} (h0 : 0 < a₀) :
    envelope (keyDist n ρ) (tail K) F ≤ ∫⁻ p, (halfSpace K a₀ a).indicator (fun _ => ENNReal.ofReal (1 / tail K)) p *
      F (fun rk => ρ rk.1 * p.1 rk) ∂(normal (Fin R × Fin n)).prod (gaussianReal 0 1) := by
  have hS : MeasurableSet (halfSpace K a₀ a) := measurable_prodMk_left (measurableSet_half K a₀)
  have ms : Measurable fun (g : Vec R n) (rk : Fin R × Fin n) => ρ rk.1 * g rk := by fun_prop
  have ms' : Measurable fun (u : Vec R n) (rk : Fin R × Fin n) => u rk / ρ rk.1 := by fun_prop
  rw [keyDist_eq]
  refine (envelope_le_of_map h2 _ (gaussianReal 0 1) ms ms' (fun g => funext fun rk => mul_div_cancel_left₀ _ (hρ _).ne')
    hF (weight_indicator _ hS (tail_pos K) (half_real K h0 a))).trans (le_of_eq (lintegral_congr fun p => ?_))
  by_cases hp : p ∈ halfSpace K a₀ a
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; rfl
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; rfl

/-- The mass of the envelope is at most the mean over true pieces of the chance of the half-space, over `δ`. -/
theorem mass_le (h2 : Coins) (C : Matrix (Fin n) (Fin n) ℝ) {f : Vec R n → ℝ≥0} (hf : Measurable f) {ρ : Fin R → ℝ}
    (hρ : ∀ r, 0 < ρ r) {a : Vec R n → Vec R n} (ha : Measurable a) (K : ℝ) {a₀ : ℝ} (h0 : 0 < a₀) :
    ∫⁻ z, envelope (keyDist n ρ) (tail K) (fun u => f (z - mul C u)) ≤
      ∫⁻ y, ENNReal.ofReal (1 / tail K) * ((normal (Fin R × Fin n)).prod (gaussianReal 0 1))
        {p | p ∈ halfSpace K a₀ (a (y + mul C fun rk => ρ rk.1 * p.1 rk))} ∂volume.withDensity fun y => f y := by
  have mv : Measurable fun p : Vec R n × ℝ => mul C fun rk => ρ rk.1 * p.1 rk :=
    (measurable_mul' C).comp (by fun_prop)
  have hS : MeasurableSet {q : Vec R n × Vec R n × ℝ | q.2 ∈ halfSpace K a₀ (a q.1)} :=
    (measurableSet_half K a₀).preimage ((ha.comp measurable_fst).prodMk measurable_snd)
  have e := lintegral_shift volume ((normal (Fin R × Fin n)).prod (gaussianReal 0 1))
    ((measurable_const (a := ENNReal.ofReal (1 / tail K))).indicator hS) hf.coe_nnreal_ennreal mv
  refine (lintegral_mono fun z => envelope_le_half h2 (hf.comp (measurable_const.sub (measurable_mul' C))) hρ (a z) K
    h0).trans (le_of_eq (e.trans (lintegral_congr fun y => ?_)))
  exact lintegral_indicator_const (hS.preimage ((measurable_const.add mv).prodMk measurable_id)) _

theorem measurable_fall (m τ K k₁ h : ℝ) (Ω : Fin R → ℝ) : Measurable (fall m τ K k₁ h Ω) := by
  unfold fall; fun_prop

theorem onePiece_of (h1 : Event) (h2 : Coins) : OnePiece := by
  intro R n C f ρ Ω τ K k₁ k₂ ν h hn hτ hC hf hf1 hρ hK hk₁ hk₂ hν hΩ hsum hh hΩh
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ : Measure (Vec R n) := volume.withDensity fun y => f y with hμ
  have : IsProbabilityMeasure μ := ⟨by rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hf1]⟩
  set c : Fin R → ℝ := fun r => Ω r / (n * τ * ρ r) with hc
  have hcρ : ∀ r, c r * ρ r * τ ^ 2 = τ * Ω r / n := fun r => by
    have := (hρ r).ne'
    rw [hc]; field_simp
  have hc0 : ∀ r, 0 ≤ c r * ρ r := fun r => by
    have := hρ r; have := hΩ r
    rw [hc]; positivity
  have h0 : 0 < k₂ * h := mul_pos (hK.trans hk₂) hh
  have hν0 : 0 ≤ ν := (div_pos (depth_pos K) (sub_pos.2 hk₂)).le.trans hν
  have hδ := tail_pos K
  let A : Vec R n → ℝ := fun y => √(point C c μ y ⬝ᵥ point C c μ y + (k₂ * h) ^ 2)
  have hpp : ∀ y, 0 ≤ point C c μ y ⬝ᵥ point C c μ y := fun y => sum_nonneg fun _ _ => mul_self_nonneg _
  have mp : Measurable fun y => point C c μ y ⬝ᵥ point C c μ y := by
    have := measurable_point C c μ
    unfold dotProduct; fun_prop
  have mA : Measurable A := (mp.add_const _).sqrt
  have mF : Measurable fun x => ENNReal.ofReal (min 1 (fall n τ K k₁ h Ω x)) :=
    (measurable_const.min (measurable_fall _ _ _ _ _ _)).ennreal_ofReal
  refine ⟨μ.map A, (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · refine (ae_map_iff mA.aemeasurable measurableSet_Ici).2 (ae_of_all _ fun y => ?_)
    exact le_sqrt_of_sq_le (le_add_of_nonneg_left (hpp y))
  · rw [lintegral_map (by fun_prop) mA]
    have e : ∀ y, ENNReal.ofReal (A y ^ 2) =
        ENNReal.ofReal (point C c μ y ⬝ᵥ point C c μ y) + ENNReal.ofReal ((k₂ * h) ^ 2) := fun y => by
      rw [sq_sqrt (add_nonneg (hpp y) (sq_nonneg _)), ENNReal.ofReal_add (hpp y) (sq_nonneg _)]
    simp_rw [e]
    rw [lintegral_add_right _ measurable_const, lintegral_point, lintegral_const, measure_univ, mul_one,
      ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
    exact add_le_add_left hsum _
  · refine (mass_le h2 C hf hρ (measurable_point C c μ) K h0).trans ?_
    rw [lintegral_map mF mA, ← mul_one (ENNReal.ofReal (rest _ _ _ _ _ _)), ← measure_univ (μ := μ), ← lintegral_const,
      ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun y => ?_
    have ev := h1 _ (gram C fun r => c r * ρ r) (point C c μ y) K k₁ k₂ ν h
      (fun t => ∏ r, (1 + 2 * t * τ * Ω r / n) ^ (-(n / (2 * τ)) : ℝ)) (gram_posSemidef C hc0)
      (gram_le hC hc0 fun r => (hcρ r).trans_le (hΩh r)) hh hK hk₁ hk₂ hν fun t ht =>
        (gram_laplace hτ hC hc0 ht).trans (le_of_eq (prod_congr rfl fun r _ => by rw [hcρ]; congr 1; ring))
    have b := prod_le_rpow (Ω := Ω) hn' hτ hh hν0 hΩ hΩh
    have hp : 0 < 1 + 2 * ν := by positivity
    have last : exp ((K * ν) ^ 2 / 8) * √(1 + 2 * ν) * ∏ r, (1 + 2 * (ν / h) * τ * Ω r / n) ^ (-(n / (2 * τ)) : ℝ) ≤
        exp ((K * ν) ^ 2 / 8) * (1 + 2 * ν) ^ (1 / 2 - (∑ r, Ω r) / (2 * h)) := by
      rw [sub_eq_add_neg, rpow_add hp, ← sqrt_eq_rpow, mul_assoc]
      gcongr
    have hF0 : 0 ≤ min 1 (fall n τ K k₁ h Ω (A y)) := by
      refine le_min zero_le_one (mul_nonneg (exp_pos _).le (prod_nonneg fun r _ => rpow_nonneg ?_ _))
      have := hΩ r; have := depth_pos K
      have : 0 ≤ A y := sqrt_nonneg _
      positivity
    have hr0 : 0 ≤ rest K k₁ k₂ ν h (∑ r, Ω r) := by
      have := tail_pos k₁; have := tail_pos (k₂ - K)
      unfold rest; positivity
    simp only [point_add]
    rw [← ENNReal.ofReal_add hF0 hr0, ← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, inv_mul_le_iff₀ hδ]
    exact ev.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right last _) _) hδ.le)

end LowerBounds.Reject.AnyLaw.Covariance
