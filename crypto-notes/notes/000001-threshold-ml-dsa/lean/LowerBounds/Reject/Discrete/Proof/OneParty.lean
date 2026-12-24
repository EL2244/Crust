import LowerBounds.Reject.Discrete.Proof.Lift
import LowerBounds.Reject.Discrete.Proof.Growth
import LowerBounds.Reject.Gauss.Proof.OneParty
/-! # The bound for one party on the integers

Real noise is added to the response, so that its density given the key part lies under a real Gaussian of variance
`lifted`. The key part is drawn in two steps. Both are recorded in a model `smooth` of the continuous kind, whose
lemmas on linear forms and inverse moments then apply. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Common Common.Gauss Gauss
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (ρ : Fin T → Fin R → ℝ) (σ : ℝ) (j : Fin T) (d : D)

instance (s : Fin R → ℝ) : IsProbabilityMeasure (gaussVec n s) := by unfold gaussVec; infer_instance

instance : IsProbabilityMeasure (M.keyDist j) := by unfold Model.keyDist; infer_instance

theorem gaussVec_eq (s : Fin R → ℝ) : gaussVec n s = gvec (fun rk : Fin R × Fin n => s rk.1) 0 := rfl

namespace Model

/-- The variance of a piece after noise is added. A narrow piece is widened to 8/27 of an equal share. -/
def lifted (r : Fin R) : ℝ := max (M.piece j r ^ 2 + 9) (M.width r ^ 2 / (27 / 8 * T))

theorem lifted_pos (r : Fin R) : 0 < M.lifted j r := lt_max_of_lt_left (by positivity)

/-- The continuous model with the widened pieces and the centres of the key parts. -/
def smooth : Gauss.Model T R n D where
  data := M.data
  chal d := fun a b => M.chal d a b
  width r := √(1 + ∑ i, M.lifted i r)
  share i r := M.lifted i r / (1 + ∑ i, M.lifted i r)
  spread i r := √(ρ i r ^ 2 - σ ^ 2)
  acc _ _ := 0

theorem total_pos (r : Fin R) : 0 < 1 + ∑ i, M.lifted i r :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (M.lifted_pos i r).le)

theorem smooth_ok : (M.smooth ρ σ).PiecesOk :=
  ⟨fun r => sqrt_pos.2 (M.total_pos r), fun i r => div_pos (M.lifted_pos i r) (M.total_pos r), fun r => by
    simp only [smooth, ← Finset.sum_div]; rw [div_le_one (M.total_pos r)]; linarith⟩

theorem smooth_var (r : Fin R) : ((M.smooth ρ σ).pieceVar j r : ℝ) = M.lifted j r := by
  rw [(M.smooth ρ σ).coe_pieceVar j (M.smooth_ok ρ σ)]
  simp only [smooth]; rw [sq_sqrt (M.total_pos r).le, div_mul_cancel₀ _ (M.total_pos r).ne']

/-- An integer vector as a real one. -/
def cast (u : Vec R n) : Gauss.Vec R n := fun i => u i

theorem cast_mul (u : Vec R n) : cast (M.mul d u) = (M.smooth ρ σ).mul d (cast u) := by
  funext i; simp [cast, mul, Gauss.Model.mul, smooth]

/-- The factor of polynomial `r` in the variance of the integer step, seen from a response. -/
def stepFactor (r : Fin R) : ℝ := σ ^ 2 / M.lifted j r ^ 2

variable {σ} {lo : ℝ}

theorem smooth_key (hσ : 2 * σ ^ 2 ≤ lo ^ 2) (hlo : 0 < lo) (hρ : ∀ r, lo ≤ ρ j r) :
    (M.smooth ρ σ).keyDist j = Measure.pi fun rk : Fin R × Fin n =>
      gaussianReal 0 (ρ j rk.1 ^ 2 - σ ^ 2).toNNReal := by
  unfold Gauss.Model.keyDist; congr 1; funext rk
  simp only [smooth]; rw [sq_sqrt (by nlinarith [hρ rk.1, sq_nonneg σ])]

theorem drift_nonneg (N σ lo : ℝ) : 0 ≤ drift N σ lo := by have := ripple_pos σ; unfold drift; positivity

/-- The step at one noisy response `z`. -/
theorem one_point (hσ : 1 / 2 ≤ σ) (hσ2 : 2 * σ ^ 2 ≤ lo ^ 2) (hlo : 0 < lo) (hρ : ∀ r, lo ≤ ρ j r)
    {K κ η : ℝ} (hK : drift (R * n) σ lo < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) (z : Gauss.Vec R n)
    {F e : Vec R n → ℝ≥0∞} (G m : ℝ≥0∞)
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (hm : ∀ u, F u ≤ m * .ofReal ((M.smooth ρ σ).pieceDensity j (z - (M.smooth ρ σ).mul d (cast u)))) :
    ∫⁻ u, F u ∂gaussVec n (ρ j) ≤
      .ofReal ((1 + η) * (exp (-κ) * (κ / (level K * (1 - drift (R * n) σ lo / K))) ^ κ)) * m *
        (.ofReal ((M.smooth ρ σ).pieceDensity j z) *
          ((ENNReal.ofReal (form ((M.smooth ρ σ).chal d) ((M.smooth ρ σ).factor j) z))⁻¹ ^ (κ / 2) *
            .ofReal (exp (form ((M.smooth ρ σ).chal d) (M.stepFactor σ j) z / 4)))) +
      .ofReal ((1 + 1 / η) * (1 + √(rarity K * blur (R * n) σ)) ^ 2) * ∫⁻ u, e u ∂gaussVec n (ρ j) := by
  set S := M.smooth ρ σ with hSd
  have h := M.smooth_ok ρ σ
  have hν := drift_nonneg (R * n) σ lo
  set ν := drift (R * n) σ lo with hνd
  have hK0 : 0 < K := hν.trans_lt hK
  have hβ : 0 < 1 - ν / K := by rw [sub_pos, div_lt_one hK0]; exact hK
  have hL := level_pos hK0
  have hφ : 0 < S.pieceDensity j z := Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (S.pieceVar_ne j h i.1)
  rcases (form_nonneg (S.chal d) (S.factor_nonneg j) z).eq_or_lt with hq | hq
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [lintegral_congr (g := fun _ => 0) fun u => by simpa using hm u]; simp
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.top_mul (ENNReal.ofReal_pos.2 (exp_pos _)).ne', ENNReal.mul_top (ENNReal.ofReal_pos.2 hφ).ne',
        ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hm0)]
      simp
  set q := form (S.chal d) (S.factor j) z with hqd
  set p := form (S.chal d) (M.stepFactor σ j) z with hpd
  set χ := √q with hχd
  have hχ : 0 < χ := sqrt_pos.2 hq
  have hχ2 : χ ^ 2 = q := sq_sqrt hq.le
  let Y : Gauss.Vec R n → ℝ := fun u => ∑ i, (-S.coef j d z i / χ) * u i
  have hY : Measurable Y := by fun_prop
  have hmap : (S.keyDist j).map Y = gaussianReal 0 1 := by
    rw [Gauss.Model.keyDist, map_linear]; congr 1
    have : ∑ i, (-S.coef j d z i / χ) ^ 2 * ((S.spread j i.1 ^ 2).toNNReal : ℝ) = q / χ ^ 2 := by
      rw [hqd, ← S.sum_coef_sq, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hχ2, div_self hq.ne', Real.toNNReal_one]
  have tr : ∀ {f : ℝ → ℝ≥0∞}, Measurable f → ∫⁻ u, f (Y u) ∂S.keyDist j = ∫⁻ y, f y ∂gaussianReal 0 1 :=
    fun hf => by rw [← hmap, lintegral_map hf hY]
  have hw := measurable_weight K
  have hs0 : σ ≠ 0 := (show 0 < σ by linarith).ne'
  have hdom := two_step_vec (ρ := fun rk : Fin R × Fin n => ρ j rk.1) hσ (fun i => hlo.trans_le (hρ i.1))
    (fun i => hσ2.trans (pow_le_pow_left₀ hlo.le (hρ i.1) 2)) e
  rw [← M.smooth_key ρ j hσ2 hlo hρ, ← gaussVec_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul] at hdom
  have hp := point_lift (gaussVec n (ρ j)) (S.keyDist j) (gvec fun _ => σ) (measurable_lintegral_gvec hs0)
    (W := fun c => weight K (Y c)) (hw.comp hY) G (r := rarity K) (by unfold rarity; positivity) (exp_pos _).le hη
    ((tr hw).trans (weight_mean hK0)) ((tr (f := fun y => weight K y ^ 2) (hw.pow_const 2)).trans_le (weight_sq hK0))
    hdom h1 h2
  refine hp.trans (add_le_add_left ?_ _)
  have hp2 : ∑ i, (S.coef j d z i / 2) ^ 2 * σ ^ 2 = p / 4 := by
    simp only [hpd, Fintype.sum_prod_type, form, seen, Gauss.Model.coef, stepFactor, Finset.mul_sum, Finset.sum_div,
      hSd, M.smooth_var ρ σ j]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by
      rw [← Finset.sum_div, ← Finset.sum_div]; ring
  have habs : 13 * ripple σ * σ ^ 2 * ∑ i, |S.coef j d z i / 2| ≤ ν * χ / 2 := by
    have hv : 0 < lo ^ 2 - σ ^ 2 := by nlinarith [sq_pos_of_ne_zero hs0]
    have c1 : (lo ^ 2 - σ ^ 2) * ∑ i, S.coef j d z i ^ 2 ≤ q := by
      rw [hqd, ← S.sum_coef_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := pow_le_pow_left₀ hlo.le (hρ i.1) 2
      rw [Real.coe_toNNReal _ (sq_nonneg _), mul_comm]
      simp only [hSd, smooth]
      rw [sq_sqrt (by linarith)]; gcongr
    have c2 : (∑ i, |S.coef j d z i|) ^ 2 ≤ (R * n) * ∑ i, S.coef j d z i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |S.coef j d z i|)
      simpa [sq_abs] using this
    have c3 : ∑ i, |S.coef j d z i| ≤ √((R * n) / (lo ^ 2 - σ ^ 2)) * χ := by
      rw [hχd, ← sqrt_mul (by positivity)]
      refine le_sqrt_of_sq_le (c2.trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_assoc, mul_comm _ (lo ^ 2 - σ ^ 2)]; gcongr
    simp_rw [abs_div, abs_two, ← Finset.sum_div]
    have := ripple_pos σ
    calc _ ≤ 13 * ripple σ * σ ^ 2 * (√((R * n) / (lo ^ 2 - σ ^ 2)) * χ / 2) := by gcongr
      _ = _ := by rw [hνd, drift]; ring
  have hA : ∫⁻ c, weight K (Y c) * ∫⁻ u, F u ^ (1 / 2 : ℝ) ∂gvec (fun _ => σ) c ∂S.keyDist j ≤
      (m * .ofReal (S.pieceDensity j z)) ^ (1 / 2 : ℝ) * .ofReal (exp (p / 8)) *
        .ofReal (exp (-κ / 2) * (κ / (χ * (1 - ν / K) * level K)) ^ (κ / 2)) := by
    have hf : Measurable fun y => weight K y * ENNReal.ofReal (exp (-(χ * (1 - ν / K) * y) / 2)) :=
      hw.mul (by fun_prop)
    have hf' : Measurable fun u => weight K (Y u) * ENNReal.ofReal (exp (-(χ * (1 - ν / K) * Y u) / 2)) := hf.comp hY
    refine le_trans ?_ (mul_le_mul_right (weight_exp hK0 (mul_pos hχ hβ) hκ hκ2) _)
    rw [← tr hf, ← lintegral_const_mul _ hf']
    refine lintegral_mono fun c => ?_
    by_cases hc : Y c ∈ Ioi K
    swap
    · simp [Gauss.weight, indicator_of_notMem hc]
    rw [mul_left_comm, mul_assoc]
    refine mul_le_mul_right ?_ _
    have e3 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ (m * .ofReal (S.pieceDensity j z)) ^ (1 / 2 : ℝ) *
        .ofReal (exp (∑ i, S.coef j d z i / 2 * u i)) := fun u => by
      have e2 : S.pieceDensity j (z - S.mul d (cast u)) ≤ S.pieceDensity j z * exp (∑ i, S.coef j d z i * u i) := by
        have := density_shift (fun i => S.pieceVar j i.1) (fun i => S.pieceVar_ne j h i.1) z (S.mul d (cast u))
        rwa [S.sum_coef] at this
      rw [show exp (∑ i, S.coef j d z i / 2 * u i) = exp (∑ i, S.coef j d z i * u i) ^ (1 / 2 : ℝ) by
          rw [← exp_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring,
        ← ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
        ← ENNReal.ofReal_mul hφ.le]
      exact ENNReal.rpow_le_rpow ((hm u).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal e2) _)) (by norm_num)
    refine (lintegral_mono e3).trans ?_
    rw [lintegral_const_mul _ Measurable.of_discrete]
    refine mul_le_mul_right ((mgf_gvec hσ c _).trans ?_) _
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, hp2]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have e1 : ∑ i, S.coef j d z i / 2 * c i = -(χ * Y c) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have e4 : ν ≤ ν / K * Y c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK0]; exact mul_le_mul_of_nonneg_left (le_of_lt hc) hν
    rw [e1]; nlinarith [mul_le_mul_of_nonneg_left e4 hχ.le]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hA (by norm_num)) _).trans (le_of_eq ?_)
  have e4 : (exp (-κ / 2) * (κ / (χ * (1 - ν / K) * level K)) ^ (κ / 2)) ^ (2 : ℝ) =
      exp (-κ) * (κ / (level K * (1 - ν / K))) ^ κ * q⁻¹ ^ (κ / 2) := by
    rw [mul_rpow (by positivity) (by positivity), ← exp_mul, ← rpow_mul (by positivity),
      show κ / (χ * (1 - ν / K) * level K) = κ / (level K * (1 - ν / K)) * χ⁻¹ by field_simp,
      mul_rpow (by positivity) (by positivity), ← hχ2, ← inv_pow, ← rpow_natCast, ← rpow_mul (by positivity), mul_assoc]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  have e5 : exp (p / 8) ^ (2 : ℝ) = exp (p / 4) := by rw [← exp_mul]; congr 1; ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), e4, e5, ← ENNReal.ofReal_inv_of_pos hq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 1 + η) (by positivity)]
  ring

end Model
end LowerBounds.Reject.Discrete
