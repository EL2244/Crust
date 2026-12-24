import Common.Tools.GaussShift
import Common.Tools.GaussTail
/-! # Rejection sampling

A value drawn from `g` is kept with probability `min(1, f(z)/(M g(z)))`. The result is near a value drawn from `f` and kept
with probability `1/M`, whatever `g` is (Lyubashevsky, Eurocrypt 2012). For Gaussians, `g` is `f` shifted by `v = c s`. -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common
variable {m : ℕ} {β : Type}

/-- A coin that shows true with probability `min a 1`. -/
def biased (a : ℝ≥0∞) : PMF Bool :=
  .ofFintype (fun b => if b then min a 1 else 1 - min a 1) (by simp)
/-- Draws from `g` and keeps the value `z` with probability `min (acc z) 1`. -/
def keepWith (g : PMF β) (acc : β → ℝ≥0∞) : PMF (Option β) :=
  g.bind fun z => (biased (acc z)).map fun b => if b then some z else none

theorem mean_biased (a : ℝ≥0∞) (φ : Bool → ℝ≥0∞) : mean (biased a) φ = min a 1 * φ true + (1 - min a 1) * φ false := by
  simp [mean, biased, tsum_fintype]

theorem keepWith_some (g : PMF β) (acc : β → ℝ≥0∞) (z : β) : keepWith g acc (some z) = g z * min (acc z) 1 := by
  rw [← mean_ind_eq, keepWith, mean_bind, mean, tsum_eq_single z]
  · simp [mean_biased]
  · intro y hy
    simp [hy]

theorem tsum_option (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' z, f (some z) := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none, ← (Option.some_injective β).tsum_eq]
  · simp
  · rintro (_ | z) h
    · simp at h
    · exact ⟨z, rfl⟩

/-- If `p` never passes `p'` on kept values, their distance is the missing mass. -/
theorem excess_option {p p' : PMF (Option β)} (h : ∀ z, p (some z) ≤ p' (some z)) :
    excess p' p = ∑' z, (p' (some z) - p (some z)) := by
  have h1 := (tsum_option p).symm.trans p.tsum_coe
  have h2 := (tsum_option p').symm.trans p'.tsum_coe
  have fin : ∑' z, p' (some z) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h2 ▸ le_add_self)
  have : p' none ≤ p none := (ENNReal.add_le_add_iff_right fin).1
    (h2.le.trans (h1.ge.trans (add_le_add_right (ENNReal.tsum_le_tsum h) _)))
  rw [excess, tsum_option, tsub_eq_zero_of_le this, zero_add]

/-- The kept mass of the real sampler is `min(g(z), f(z)/M)`. -/
theorem rejection_some (f g : PMF β) (M : ℝ≥0∞) (z : β) :
    keepWith g (fun z => f z / (M * g z)) (some z) = min (f z / M) (g z) := by
  rw [keepWith_some]
  by_cases h : g z = 0
  · simp [h]
  · rw [mul_min, mul_one, div_eq_mul_inv, ENNReal.mul_inv (.inr (g.apply_ne_top z)) (.inr h), mul_comm (g z), mul_assoc,
      mul_assoc, ENNReal.inv_mul_cancel h (g.apply_ne_top z), mul_one, div_eq_mul_inv]

/-- **Rejection sampling.** The real and the ideal sampler lie within `ε/M`, where `ε` bounds the probability under `f`
that `f(z) > M g(z)`. On kept values the real mass never passes the ideal one. -/
theorem rejection (f g : PMF β) {M ε : ℝ≥0∞} (hM : 1 ≤ M) (h : mean f (fun z => ind (M * g z < f z)) ≤ ε) :
    (∀ z, keepWith g (fun z => f z / (M * g z)) (some z) ≤ keepWith f (fun _ => M⁻¹) (some z)) ∧
    excess (keepWith g fun z => f z / (M * g z)) (keepWith f fun _ => M⁻¹) ≤ ε / M := by
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  have e : ∀ z, keepWith f (fun _ => M⁻¹) (some z) = f z / M := fun z => by
    rw [keepWith_some, min_eq_left (ENNReal.inv_le_one.2 hM), div_eq_mul_inv]
  have le : ∀ z, keepWith g (fun z => f z / (M * g z)) (some z) ≤ keepWith f (fun _ => M⁻¹) (some z) := fun z => by
    rw [rejection_some, e]; exact min_le_left _ _
  refine ⟨le, ?_⟩
  rw [excess_comm, excess_option le]
  refine le_trans ?_ (ENNReal.div_le_div_right h M)
  rw [mean, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [rejection_some, e]
  by_cases hz : M * g z < f z
  · rw [ind_pos hz, mul_one]; exact tsub_le_self
  · rw [min_eq_left (ENNReal.div_le_of_le_mul' (not_lt.1 hz)), tsub_self]; exact zero_le

/-- The ideal sampler keeps a value with probability `1/M`. -/
theorem keepWith_const_none (f : PMF β) {M : ℝ≥0∞} (hM : 1 ≤ M) : keepWith f (fun _ => M⁻¹) none = 1 - M⁻¹ := by
  rw [← mean_ind_eq, keepWith, mean_bind]
  simp [mean_biased, min_eq_left (ENNReal.inv_le_one.2 hM)]

namespace Gauss
/-- The acceptance probability for Gaussians is `exp((-2⟨z, v⟩ + ‖v‖²)/(2s²))/M`. -/
theorem accept_eq {s : ℝ} (hs : s ≠ 0) (M : ℝ≥0∞) (v z : Fin m → ℤ) :
    (each m fun _ => gauss s) z / (M * (each m fun i => gauss s (v i)) z) =
      .ofReal (exp ((-2 * ∑ i, (z i : ℝ) * v i + ∑ i, (v i : ℝ) ^ 2) / (2 * s ^ 2))) / M := by
  rw [each_gauss_ratio' hs v z]
  exact ENNReal.mul_div_mul_right _ _ (each_gauss_pos (s := fun _ => s) (fun _ => hs) _ z).ne' (PMF.apply_ne_top _ _)

/-- The ratio passes `M = exp(r T/s + T²/(2s²))` with probability at most `exp(-r²/2)`, for `‖v‖₂ ≤ T`. -/
theorem ratio_tail {s T r : ℝ} (hs : 0 < s) (hT : 0 < T) (hr : 0 ≤ r) (v : Fin m → ℤ) (hv : ∑ i, (v i : ℝ) ^ 2 ≤ T ^ 2) :
    mean (each m fun _ => gauss s) (fun z => ind (ENNReal.ofReal (exp (r * T / s + T ^ 2 / (2 * s ^ 2))) *
      (each m fun i => gauss s (v i)) z < (each m fun _ => gauss s) z)) ≤ .ofReal (exp (-r ^ 2 / 2)) := by
  have tail := linear_tail (s := fun _ : Fin m => s) (fun _ => hs.ne') (fun i => -(v i : ℝ)) (V := T ^ 2 * s ^ 2)
    (T := r * T * s) (by positivity) (by simp only [neg_sq, ← sum_mul]; gcongr) (by positivity)
  refine (mean_ind_mono _ fun z _ hz => ?_).trans (tail.trans_eq (by congr 2; field_simp))
  rw [each_gauss_ratio' hs.ne' v z] at hz
  have h1 := exp_lt_exp.1 ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).1 (lt_of_mul_lt_mul_right' hz))
  rw [show r * T / s + T ^ 2 / (2 * s ^ 2) = (2 * (r * T * s) + T ^ 2) / (2 * s ^ 2) by field_simp,
    div_lt_div_iff_of_pos_right (by positivity)] at h1
  simp only [neg_mul, sum_neg_distrib, mul_comm (v _ : ℝ)] at h1 ⊢
  linarith

/-- **Gaussian rejection sampling.** The response `z = y + v`, kept with probability
`min(1, exp((-2⟨z, v⟩ + ‖v‖²)/(2s²))/M)`, is within `exp(-r²/2)/M` of a centred value kept with probability `1/M`. -/
theorem rejection_gauss {s T r : ℝ} (hs : 0 < s) (hT : 0 < T) (hr : 0 ≤ r) (v : Fin m → ℤ)
    (hv : ∑ i, (v i : ℝ) ^ 2 ≤ T ^ 2) :
    let M := exp (r * T / s + T ^ 2 / (2 * s ^ 2))
    statDist (keepWith ((each m fun _ => gauss s).map (· + v)) fun z =>
        .ofReal (exp ((-2 * ∑ i, (z i : ℝ) * v i + ∑ i, (v i : ℝ) ^ 2) / (2 * s ^ 2))) / .ofReal M)
      (keepWith (each m fun _ => gauss s) fun _ => (ENNReal.ofReal M)⁻¹) ≤ exp (-r ^ 2 / 2) / M := by
  intro M
  have e := each_gauss_map_add (s := fun _ : Fin m => s) (fun _ => hs.ne') (fun _ => 0) v
  simp only [zero_add] at e
  have h := (rejection _ _ (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity)))
    (ratio_tail hs hT hr v hv)).2
  simp only [accept_eq hs.ne'] at h
  rw [e, statDist_le_iff (by positivity), ENNReal.ofReal_div_of_pos (exp_pos _)]
  exact h
end Gauss
end Common
