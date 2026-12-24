import Common.Hops.Proof.RenyiBase
/-! # Probability preservation for programs under two hosts -/
noncomputable section
namespace Common.Hop.Moment
open Classical Function
open scoped ENNReal
variable {Q α σ β : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)}

theorem val_ret (fin : α → σ → ℝ≥0∞) (a : α) (s : σ) : val h fin (.ret a) s = fin a s := avg_pure _ _
theorem val_draw {γ : Type} (fin : α → σ → ℝ≥0∞) (d : PMF γ) (k : γ → Prog Q R α) (s : σ) :
    val h fin (.draw d k) s = avg d fun b => val h fin (k b) s := avg_bind ..
theorem val_ask (fin : α → σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h fin (.ask x k) s = avg (h x s) fun r => val h fin (k r.1) r.2 := avg_bind ..
theorem avg_mono_on {P : PMF β} {f g : β → ℝ≥0∞} (l : ∀ b ∈ P.support, f b ≤ g b) : avg P f ≤ avg P g :=
  ENNReal.tsum_le_tsum fun b => by
    by_cases z : P b = 0
    · simp [z]
    · exact mul_le_mul_right (l b z) _
theorem val_mul (c : ℝ≥0∞) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a t => c * fin a t) p s = c * val h fin p s := by
  simp only [val, avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem keeps_inv {Inv : σ → Prop} (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) :
    ∀ s, Inv s → ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p with
  | ret a => intro s i r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact i
  | draw d k ih => intro s i r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s i r hb
  | ask x k ih =>
    intro s i r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ _ (keep x s i y hy) r hb
/-- exp as an extended number. -/
abbrev ex (x : ℝ) : ℝ≥0∞ := .ofReal (Real.exp x)
theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem ex_rpow (x y : ℝ) : ex x ^ y = ex (x * y) := by
  rw [ex, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_ne_zero (x : ℝ) : ex x ≠ 0 := by simp [ex, Real.exp_pos]
/-- One step: a mean under P against a mean under P', from the moment with the weight exp (-f). -/
theorem step_le {a : ℝ} (ha : 1 < a) (P P' : PMF β) (f : β → ℝ) (hm : moment a P P' (fun r => ex (-f r)) ≤ 1)
    (φ Y : β → ℝ≥0∞) (l : ∀ r ∈ P'.support, φ r ≤ Y r ^ (1 - a⁻¹)) :
    avg P φ ≤ (avg P' fun r => ex (f r / (a - 1)) * Y r) ^ (1 - a⁻¹) := by
  have a0 : 0 < a := by linarith
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have H := holder (fun r => P r ^ a * P' r ^ (1 - a) * ex (-f r)) (fun r => P' r * (ex (f r / (a - 1)) * Y r))
    (inv_pos.2 a0) i1
  refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) (H.trans ?_)
  · rcases root_term ha (P r) (P'.apply_ne_top r) with e | ⟨-, e⟩
    · by_cases z : P' r = 0
      · rw [z, ENNReal.zero_rpow_of_pos (y := 1 - a⁻¹) (by linarith), mul_zero, nonpos_iff_eq_zero] at e
        simp [e]
      refine (mul_le_mul' e (l r z)).trans (le_of_eq ?_)
      have : ex (-f r) ^ a⁻¹ * ex (f r / (a - 1)) ^ (1 - a⁻¹) = 1 := by
        have : a - 1 ≠ 0 := by linarith
        rw [ex_rpow, ex_rpow, ← ex_add, show -f r * a⁻¹ + f r / (a - 1) * (1 - a⁻¹) = 0 by field_simp; ring, ex_zero]
      rw [ENNReal.mul_rpow_of_nonneg _ (ex _) (by positivity), ENNReal.mul_rpow_of_nonneg (P' r) _ (by linarith),
        ENNReal.mul_rpow_of_nonneg (ex _) _ (by linarith)]
      calc _ = _ * (ex (-f r) ^ a⁻¹ * ex (f r / (a - 1)) ^ (1 - a⁻¹)) := by rw [this, mul_one]
        _ = _ := by ring
    · have := (ENNReal.le_tsum (f := fun r => P r ^ a * P' r ^ (1 - a) * ex (-f r)) r).trans hm
      rw [e, ENNReal.top_mul (ex_ne_zero _)] at this
      exact absurd this (by simp)
  · exact mul_le_of_le_one_left' (ENNReal.rpow_le_one hm (by positivity))
variable {F : σ → ℝ} {Inv : σ → Prop} {a : ℝ}
theorem path_le (ha : 1 < a) (keep : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2)
    (hm : ∀ x s, Inv s → moment a (h x s) (h' x s) (fun r => ex (F s - F r.2)) ≤ 1) (φ ψ : α → σ → ℝ≥0∞)
    (l : ∀ b t, φ b t ≤ ψ b t ^ (1 - a⁻¹)) (p : Prog Q R α) :
    ∀ s, Inv s → val h φ p s ≤ val h' (fun b t => ex ((F t - F s) / (a - 1)) * ψ b t) p s ^ (1 - a⁻¹) := by
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have i0 : 0 < a⁻¹ := inv_pos.2 (by linarith)
  induction p with
  | ret b => intro s _; simpa [val_ret, ex_zero] using l b s
  | draw d k ih =>
    intro s i
    rw [val_draw, val_draw]
    exact (avg_mono_on fun b _ => ih b s i).trans (jensen d _ (by linarith) (by linarith))
  | ask x k ih =>
    intro s i
    rw [val_ask, val_ask]
    refine (step_le ha _ _ (fun r => F r.2 - F s) (by simpa using hm x s i) _ _
      fun r hr => ih r.1 r.2 (keep x s i r hr)).trans (le_of_eq ?_)
    congr 2; funext r
    rw [← val_mul]; congr 1; funext b t
    rw [← mul_assoc, ← ex_add]; congr 2; ring
theorem renyi : Renyi := fun a ha => by
  refine ⟨fun _ _ => moment_bind ha, fun _ => moment_self ha, fun n _ => moment_each ha n,
    fun _ P y θ => jensen P y, fun Q α σ R h h' F Inv keep hm fin p s le i => ?_⟩
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  have i0 : 0 < a⁻¹ := inv_pos.2 a0
  refine ⟨fun p' p0 pa => ?_, fun Λ hΛ => ?_⟩
  · set θ := 1 / (p' * (a - 1)) with hθ
    have t0 : 0 < θ := by positivity
    have t1 : θ < 1 := by
      rw [hθ, div_lt_one (by positivity)]
      have : 1 / p' * p' = 1 := by field_simp
      nlinarith
    have A := path_le ha keep hm fin (fun b t => fin b t ^ (1 - θ)) (fun b t => by
      rw [← ENNReal.rpow_mul]
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge (le b t) (show (1 - θ) * (1 - a⁻¹) ≤ 1 by nlinarith)) p s i
    have B := holder_avg (lawWith h' p s) (fun r => ex (p' * (F r.2 - F s))) (fun r => fin r.1 r.2) t0 t1
    have e (t : σ) : ex (p' * (F t - F s)) ^ θ = ex ((F t - F s) / (a - 1)) := by
      rw [ex_rpow, hθ]; congr 1; field_simp
    simp only [e] at B
    refine A.trans ((ENNReal.rpow_le_rpow B (by linarith)).trans (le_of_eq ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show θ * (1 - a⁻¹) = 1 / (p' * a) by rw [hθ]; field_simp,
      show (1 - θ) * (1 - a⁻¹) = 1 - (1 + 1 / p') / a by rw [hθ]; field_simp; ring]
    rfl
  · have A := path_le ha keep hm fin fin (fun b t => by
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge (le b t) (show 1 - a⁻¹ ≤ 1 by linarith)) p s i
    have B : val h' (fun b t => ex ((F t - F s) / (a - 1)) * fin b t) p s ≤ ex (Λ / (a - 1)) * val h' fin p s := by
      rw [← val_mul]
      exact avg_mono_on fun r hr => mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (div_le_div_of_nonneg_right (hΛ _ (keeps_inv keep p s i r hr)) a1.le))) _
    refine A.trans ((ENNReal.rpow_le_rpow B (by linarith)).trans (le_of_eq ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ex_rpow, one_div, show Λ / (a - 1) * (1 - a⁻¹) = Λ / a by field_simp]
end Common.Hop.Moment
