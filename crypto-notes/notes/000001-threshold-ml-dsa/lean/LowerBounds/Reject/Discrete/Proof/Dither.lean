import LowerBounds.Reject.Discrete.Proof.OneParty
/-! # Adding noise to the response, and the sum over all responses -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Common Common.Gauss Gauss
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (ρ : Fin T → Fin R → ℝ) (j : Fin T) (d : D)

namespace Model

/-- The width of the added noise. -/
def noise (r : Fin R) : ℝ := √(M.lifted j r - M.piece j r ^ 2)

theorem noise_ge (r : Fin R) : 3 ≤ M.noise j r :=
  le_sqrt_of_sq_le (by have := le_max_left (M.piece j r ^ 2 + 9) (M.width r ^ 2 / (27 / 8 * T)); unfold lifted; linarith)

theorem noise_sq (r : Fin R) : √(M.lifted j r) ^ 2 = M.piece j r ^ 2 + M.noise j r ^ 2 := by
  have := le_max_left (M.piece j r ^ 2 + 9) (M.width r ^ 2 / (27 / 8 * T))
  rw [noise, sq_sqrt (M.lifted_pos j r).le, sq_sqrt (by unfold lifted; linarith)]; ring

/-- The density of the noisy response `z'` given the response `z`. -/
def kernel (z : Vec R n) (z' : Gauss.Vec R n) : ℝ≥0∞ := ∏ i, .ofReal (phi1 (M.noise j i.1) (z' i - z i))

theorem measurable_kernel (z : Vec R n) : Measurable (M.kernel j z) :=
  Finset.measurable_prod _ fun i _ =>
    ((continuous_phi1 _).measurable.comp ((measurable_pi_apply i).sub_const _)).ennreal_ofReal

theorem lintegral_kernel (z : Vec R n) : ∫⁻ z', M.kernel j z z' = 1 := by
  have hs : ∀ i : Fin R × Fin n, 0 < M.noise j i.1 := fun i => by linarith [M.noise_ge j i.1]
  have h := Gd_eq_withDensity (cast z) hs
  have h1 : Gd (cast z) (fun i => M.noise j i.1) univ = 1 := measure_univ
  rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [← h1]
  refine lintegral_congr fun z' => ?_
  rw [kernel, Common.Gauss.phi, ENNReal.ofReal_prod_of_nonneg fun i _ => (phi1_pos (hs i) _).le]; rfl

theorem smear (P : Measure (Vec R n)) [SFinite P] (H : Vec R n → Vec R n → ℝ≥0∞) :
    ∫⁻ z', ∫⁻ u, ∑' z, H z u * M.kernel j z z' ∂P = ∫⁻ u, ∑' z, H z u ∂P := by
  have hm : ∀ u, Measurable fun z' => ∑' z, H z u * M.kernel j z z' := fun u =>
    Measurable.tsum fun z => (M.measurable_kernel j z).const_mul _
  rw [lintegral_lintegral_swap (f := fun z' u => ∑' z, H z u * M.kernel j z z')
    (measurable_from_prod_countable_left hm).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [lintegral_tsum fun z => ((M.measurable_kernel j z).const_mul _).aemeasurable]
  exact tsum_congr fun z => by rw [lintegral_const_mul _ (M.measurable_kernel j z), lintegral_kernel, mul_one]

theorem noisy_le (h : M.PiecesOk) (σ : ℝ) (u : Vec R n) (z' : Gauss.Vec R n) :
    ∑' z, gaussVec n (M.piece j) {z - M.mul d u} * M.kernel j z z' ≤
      .ofReal (exp (R * n / 2 ^ 112)) * .ofReal ((M.smooth ρ σ).pieceDensity j (z' - (M.smooth ρ σ).mul d (cast u))) := by
  rw [← (Equiv.addRight (M.mul d u)).tsum_eq, ← cast_mul]
  have e : ∀ y : Vec R n, M.kernel j (y + M.mul d u) z' =
      ∏ i, .ofReal (phi1 (M.noise j i.1) ((z' - cast (M.mul d u)) i - y i)) := fun y =>
    Finset.prod_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply, cast]; congr 2; push_cast; ring
  simp only [Equiv.coe_addRight, add_sub_cancel_right, e, mul_comm (gaussVec n (M.piece j) _)]
  rw [← lintegral_countable', gaussVec_eq,
    lintegral_gvec_prod _ _ fun i y => .ofReal (phi1 (M.noise j i.1) ((z' - cast (M.mul d u)) i - y))]
  have hc : ∀ r, 0 < √(M.lifted j r) := fun r => sqrt_pos.2 (M.lifted_pos j r)
  refine (Finset.prod_le_prod' fun i _ =>
    dither_one (h.2.1 j i.1) (M.noise_ge j i.1) (hc i.1) (M.noise_sq j i.1) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (exp_pos _).le (phi1_pos (hc i.1) _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le, Finset.prod_mul_distrib, Finset.prod_const, ← exp_nat_mul,
    Gauss.Model.pieceDensity]
  congr 2
  · simp; ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : (M.smooth ρ σ).pieceVar j i.1 = sq0 √(M.lifted j i.1) :=
      NNReal.eq (by rw [smooth_var]; exact (sq_sqrt (M.lifted_pos j i.1).le).symm)
    rw [this, gaussianPDFReal_eq_phi1 (hc i.1), sub_zero]

theorem smooth_chal {τ : ℝ} (hc : M.ChallengesOk τ) (σ : ℝ) : (M.smooth ρ σ).ChallengesOk τ :=
  fun d => ⟨(hc d).1.ge, (hc d).2⟩

theorem div_lifted_le (h : M.PiecesOk) {a : ℝ} (ha : 0 ≤ a) (r : Fin R) :
    a / M.lifted j r ≤ 27 / 8 * T * a * (1 / M.width r ^ 2) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast j.pos
  have h0 := h.1 r
  have h1 : M.width r ^ 2 / (27 / 8 * T) ≤ M.lifted j r := le_max_right _ _
  calc _ ≤ a / (M.width r ^ 2 / (27 / 8 * T)) := by gcongr
    _ = _ := by field_simp

/-- A bound at each noisy response gives a bound for one party over all responses. -/
theorem dithered (h : M.PiecesOk) (σ : ℝ) (P : Measure (Vec R n)) [SFinite P] {a k : ℝ} {lam : ℝ≥0∞} (ha : 0 ≤ a)
    (hk : 0 ≤ k) (hlam : lam ≠ ∞) {Ψ : Gauss.Vec R n → ℝ≥0∞} (hΨ : Measurable Ψ)
    (hmean : ∫⁻ z, Ψ z ∂(M.smooth ρ σ).pieceDist j ≤ .ofReal k)
    (hpt : ∀ (z : Gauss.Vec R n) (F e : Vec R n → ℝ≥0∞) (G m : ℝ≥0∞),
      (∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ)) →
      (∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ)) →
      (∀ u, P {u} ≠ 0 → F u ≤ m * .ofReal ((M.smooth ρ σ).pieceDensity j (z - (M.smooth ρ σ).mul d (cast u)))) →
      ∫⁻ u, F u ∂P ≤ .ofReal a * m * (.ofReal ((M.smooth ρ σ).pieceDensity j z) * Ψ z) + lam * ∫⁻ u, e u ∂P)
    {F e : Vec R n → Vec R n → ℝ≥0∞} (G : Vec R n → ℝ≥0∞) (m : ℝ≥0∞)
    (h1 : ∀ z u, F z u ^ (1 / 2 : ℝ) ≤ G z ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ))
    (h2 : ∀ z u, G z ^ (1 / 2 : ℝ) ≤ F z u ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ))
    (hm : ∀ z u, P {u} ≠ 0 → F z u ≤ m * gaussVec n (M.piece j) {z - M.mul d u}) :
    ∫⁻ u, ∑' z, F z u ∂P ≤ .ofReal (a * k * exp (R * n / 2 ^ 112)) * m + lam * ∫⁻ u, ∑' z, e z u ∂P := by
  have hd : Measurable fun z => ENNReal.ofReal ((M.smooth ρ σ).pieceDensity j z) * Ψ z :=
    ((M.smooth ρ σ).measurable_pieceDensity j).ennreal_ofReal.mul hΨ
  rw [← M.smear j, ← M.smear j (H := e)]
  refine (lintegral_mono fun z' => hpt z' _ _ (∑' z, G z * M.kernel j z z') (m * .ofReal (exp (R * n / 2 ^ 112)))
    (fun u => root_tsum _ fun z => h1 z u) (fun u => root_tsum _ fun z => h2 z u) fun u hu => ?_).trans ?_
  · refine (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (hm z u hu) _).trans ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (M.noisy_le ρ j d h σ u z') _
  rw [lintegral_add_left (hd.const_mul _), lintegral_const_mul _ hd, lintegral_const_mul' _ _ hlam,
    ← (M.smooth ρ σ).lintegral_pieceDist j (M.smooth_ok ρ σ) hΨ]
  refine add_le_add_left ((mul_le_mul_right hmean _).trans (le_of_eq ?_)) _
  rw [ENNReal.ofReal_mul (mul_nonneg ha hk), ENNReal.ofReal_mul ha]; ring

/-- The bound for one party, as the chain needs it: it keeps the share `a`, plus `lam` times the error. -/
def OneParty (a lam : ℝ) : Prop :=
  ∀ (d : D) (F e : Vec R n → Vec R n → ℝ≥0∞) (G : Vec R n → ℝ≥0∞) (m : ℝ≥0∞),
    (∀ z u, F z u ^ (1 / 2 : ℝ) ≤ G z ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ)) →
    (∀ z u, G z ^ (1 / 2 : ℝ) ≤ F z u ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ)) →
    (∀ z u, M.keyDist j {u} ≠ 0 → F z u ≤ m * gaussVec n (M.piece j) {z - M.mul d u}) →
    ∫⁻ u, ∑' z, F z u ∂M.keyDist j ≤ .ofReal a * m + .ofReal lam * ∫⁻ u, ∑' z, e z u ∂M.keyDist j

theorem gaussVec_ne {s : Fin R → ℝ} (hs : ∀ r, s r ≠ 0) (u : Vec R n) : gaussVec n s {u} ≠ 0 := by
  rw [gaussVec_eq, gvec_singleton]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (Common.Gauss.gauss_pos (hs i.1) _ _).ne'

/-- The share of its mass that party `j` keeps, with a discrete Gaussian key part. -/
def kept (τ σ lo K κ : ℝ) (w : Fin R → ℝ) : ℝ :=
  exp (-κ) * (κ / (level K * (1 - drift (R * n) σ lo / K))) ^ κ * (M.smooth ρ σ).inverse j τ w ^ (κ / 2) *
    exp (T * (1.7 * n * τ * σ ^ 2) * ∑ r, 1 / M.width r ^ 2 + R * n / 2 ^ 112)

/-- The bound for one party with a discrete Gaussian key part. -/
theorem one_party (h : M.PiecesOk) {τ σ lo K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ)
    (hw : Weights n τ w) (hσ : 1 / 2 ≤ σ) (hσ2 : 2 * σ ^ 2 ≤ lo ^ 2) (hlo : 0 < lo)
    (hkey : ∀ r, M.key j r = gauss (ρ j r)) (hρ : ∀ r, lo ≤ ρ j r)
    (hW : ∀ r, 14 * T * σ ^ 2 * τ ^ 2 ≤ M.width r ^ 2) (hK : drift (R * n) σ lo < K) (hκ : 0 < κ) (hκ2 : κ ≤ 3 / 2)
    (hη : 0 < η) :
    M.OneParty j ((1 + η) * M.kept ρ j τ σ lo K κ w) ((1 + 1 / η) * (1 + √(rarity K * blur (R * n) σ)) ^ 2) := by
  intro d F e G m h1 h2 hm
  have ek : M.keyDist j = gaussVec n (ρ j) := by simp only [keyDist, hkey]; rfl
  rw [ek] at hm ⊢
  set S := M.smooth ρ σ with hSd
  have hν := drift_nonneg (R * n) σ lo
  have hK0 : 0 < K := hν.trans_lt hK
  have hβ : 0 < 1 - drift (R * n) σ lo / K := by rw [sub_pos, div_lt_one hK0]; exact hK
  have hL := level_pos hK0
  have hq : Measurable fun z => (ENNReal.ofReal (form (S.chal d) (S.factor j) z))⁻¹ :=
    (measurable_form _ _).ennreal_ofReal.inv
  have hp := measurable_form (S.chal d) (M.stepFactor σ j)
  have hg : Measurable fun z => (ENNReal.ofReal (form (S.chal d) (S.factor j) z))⁻¹ ^ (κ / 2) *
      .ofReal (exp (form (S.chal d) (M.stepFactor σ j) z / 4)) := (hq.pow_const _).mul (by fun_prop)
  have h4 : 0 < 4 - 2 * κ := by linarith
  let c : Fin R → ℝ := fun r => M.stepFactor σ j r / (4 - 2 * κ)
  have hcv : ∀ r, c r * S.pieceVar j r = σ ^ 2 / M.lifted j r / (4 - 2 * κ) := fun r => by
    have := M.lifted_pos j r
    simp only [c, stepFactor, hSd, smooth_var]; field_simp
  have hlift := M.div_lifted_le j h (sq_nonneg σ)
  have gro := growth_form (S.chal d) (τ := τ) (fun r => S.pieceVar j r) (c := c)
    (fun r => by simp only [c, stepFactor]; positivity) (fun r => by
      have h0 := h.1 r
      have h1 : σ ^ 2 / M.lifted j r / (4 - 2 * κ) ≤ 27 / 8 * T * σ ^ 2 * (1 / M.width r ^ 2) :=
        (div_le_self (by have := M.lifted_pos j r; positivity) (by linarith)).trans (hlift r)
      rw [hcv]
      calc _ ≤ 4 * (27 / 8 * T * σ ^ 2 * (1 / M.width r ^ 2)) * τ ^ 2 := by gcongr
        _ = 27 / 2 * T * σ ^ 2 * τ ^ 2 / M.width r ^ 2 := by ring
        _ ≤ 14 * T * σ ^ 2 * τ ^ 2 / M.width r ^ 2 := by gcongr; norm_num
        _ ≤ 1 := (div_le_one (by positivity)).2 (hW r)) (hc d).1.le (hc d).2
  have hol := ENNReal.lintegral_mul_norm_pow_le (μ := S.pieceDist j) hq.aemeasurable
    (g := fun z => .ofReal (exp (form (S.chal d) c z))) (Measurable.aemeasurable (by
      have := measurable_form (S.chal d) c; fun_prop)) (p := κ / 2) (q := 1 - κ / 2) (by positivity) (by linarith)
    (by ring)
  have e1 : ∀ z, ENNReal.ofReal (exp (form (S.chal d) c z)) ^ (1 - κ / 2) =
      .ofReal (exp (form (S.chal d) (M.stepFactor σ j) z / 4)) := fun z => by
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]; congr 2
    simp only [form, c, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by field_simp; ring
  simp only [e1] at hol
  have inv := inverse_form (S.chal d) (fun r => S.pieceVar j r) (S.factor_nonneg j) hτ (hc d).1.ge (hc d).2 hw
    fun r _ => by
      have h0 : (0 : ℝ) < S.pieceVar j r := by rw [hSd, smooth_var]; exact M.lifted_pos j r
      have h1 : 0 < S.spread j r := sqrt_pos.2 (by nlinarith [pow_le_pow_left₀ hlo.le (hρ r) 2])
      unfold Gauss.Model.factor; positivity
  have hi := S.inverse_nonneg j hτ hw
  have e2 : exp (∑ r, 2 * (c r * S.pieceVar j r) * (n * τ)) ^ (1 - κ / 2) ≤
      exp (T * (1.7 * n * τ * σ ^ 2) * ∑ r, 1 / M.width r ^ 2) := by
    rw [← exp_mul, exp_le_exp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    calc _ = σ ^ 2 / M.lifted j r * (n * τ / 2) := by rw [hcv]; field_simp; ring
      _ ≤ 27 / 8 * T * σ ^ 2 * (1 / M.width r ^ 2) * (n * τ / 2) := by gcongr; exact hlift r
      _ = T * (27 / 16 * n * τ * σ ^ 2) * (1 / M.width r ^ 2) := by ring
      _ ≤ _ := by gcongr; norm_num
  have tot := hol.trans (mul_le_mul' (ENNReal.rpow_le_rpow inv (by positivity))
    ((ENNReal.rpow_le_rpow gro (by linarith)).trans
      ((ENNReal.ofReal_rpow_of_pos (exp_pos _)).trans_le (ENNReal.ofReal_le_ofReal e2))))
  change _ ≤ ENNReal.ofReal (S.inverse j τ w) ^ (κ / 2) * _ at tot
  rw [ENNReal.ofReal_rpow_of_nonneg hi (by positivity), ← ENNReal.ofReal_mul (rpow_nonneg hi _)] at tot
  refine (M.dithered ρ j d h σ _ (by positivity) (by positivity) ENNReal.ofReal_ne_top hg tot
    (fun z F e G m h1 h2 hm => M.one_point ρ j d hσ hσ2 hlo hρ hK hκ (by linarith) hη z G m h1 h2
      fun u => hm u (gaussVec_ne (fun r => (hlo.trans_le (hρ r)).ne') u)) G m h1 h2 hm).trans (le_of_eq ?_)
  rw [kept, exp_add (_ * _), ← hSd]; congr 3; ring

end Model
end LowerBounds.Reject.Discrete
