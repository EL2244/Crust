import LowerBounds.Bytes.Spectral.Proof.Core
/-! # The mean over views -/
noncomputable section
namespace LowerBounds.Bytes.Spectral
open Common Classical Finset
open scoped ENNReal
variable {V M G : Type} [AddCommGroup M] [AddCommGroup G] (X : Attempt V M G)

theorem shown_le (v u z) : X.shown v u z ≤ X.nonce v (z - X.base v - X.act v u) :=
  mul_le_of_le_one_right' (X.keep_le ..)
theorem rate_le_one : X.rate ≤ 1 :=
  mean_le_one _ fun v => mean_le_one _ fun u => mean_le_one _ fun y => (X.pass_le v u y).trans (X.keep_le v u y)
theorem pass_le_shown (v u) : mean (X.nonce v) (X.pass v u) ≤ ∑ z ∈ X.outs v, X.shown v u z := by
  rw [mean, ← tsum_shift _ (-(X.base v + X.act v u)), tsum_eq_sum (s := X.outs v) fun z hz => ?_]
  · refine sum_le_sum fun z _ => ?_
    rw [← sub_eq_add_neg, ← sub_sub]; exact mul_le_mul_right (X.pass_le ..) _
  · refine mul_eq_zero_of_right _ (by_contra fun h => hz ?_)
    simpa [add_assoc] using X.lands v u _ h
theorem le_min_add (a s : ℝ≥0∞) : a ≤ min a s + (a - s) := by
  rcases le_total a s with h | h
  · rw [min_eq_left h]; exact le_self_add
  · rw [min_eq_right h]; exact le_add_tsub

theorem squeeze {ϱ a m ξ C : ℝ≥0∞} (ham : a ≤ m) (fin : m + ξ ≠ ⊤) (h : (ϱ * m) ^ 2 ≤ C * (m + ξ)) :
    (ϱ * a) ^ 2 ≤ C * (a + ξ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h0 : m + ξ ≠ 0 := fun e => ha (le_zero_iff.1 (ham.trans (le_self_add.trans e.le)))
  refine (ENNReal.mul_le_mul_iff_right h0 fin).1 ?_
  calc _ = ϱ ^ 2 * (a * m * a + a * a * ξ) := by ring
    _ ≤ ϱ ^ 2 * (a * m * m + m * m * ξ) := by gcongr
    _ = (ϱ * m) ^ 2 * (a + ξ) := by ring
    _ ≤ C * (m + ξ) * (a + ξ) := mul_le_mul_left h _
    _ = _ := by ring

omit X in
theorem keyFree : KeyFree := fun V M G _ _ X χ sim ϱ ξ Ω ν hc hϱ hΩ hξ hp hν => by
  let A : V → ℝ≥0∞ := fun v => mean (X.key v) fun u => ∑ z ∈ X.outs v, min (X.shown v u z) (min (sim v z) 1)
  let g : V → ℝ≥0∞ := fun v => ∑ z ∈ X.outs v, min (sim v z) 1
  let C : ℝ≥0∞ := (Ω * returns χ ν) ^ (ν : ℝ)⁻¹
  have hC : C ^ ν = Ω * returns χ ν := ENNReal.rpow_inv_natCast_pow (by omega) _
  have s1 : ∀ v u z, X.shown v u z ≤ 1 := fun v u z => (shown_le X v u z).trans (PMF.coe_le_one _ _)
  have one : ∀ v, (ϱ * A v) ^ 2 ≤ C * g v := fun v => by
    have hμ : ∀ w, (X.nonce v).map (· + X.base v) w = X.nonce v (w - X.base v) := fun w => by
      rw [← mean_ind_eq, mean_map, ← mean_ind_eq]; exact mean_congr _ fun y _ => ind_congr eq_sub_iff_add_eq.symm
    have h := core M G χ (X.act v) ((X.nonce v).map (· + X.base v)) (X.shown v) (fun z => min (sim v z) 1) (X.outs v) ν (hc v)
      (fun u z => by rw [hμ, sub_right_comm]; exact shown_le X v u z)
      (fun z => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) hν
    refine (ENNReal.pow_le_pow_left_iff (n := ν) (by omega)).1 ?_
    rw [← pow_mul, mul_pow C, hC]
    refine le_trans (ENNReal.pow_le_pow_left ?_) (h.trans (by gcongr; exact hΩ v))
    simp only [A, mean, ← ENNReal.tsum_mul_left, ← mul_assoc]
    exact ENNReal.tsum_le_tsum fun u => mul_le_mul_left (hϱ v u) _
  have err : ∀ f : V → M → ℝ≥0∞, (∀ v u, f v u ≤ ∑ z ∈ X.outs v, (min (X.shown v u z) (min (sim v z) 1) +
      ((X.shown v u z - sim v z) + (sim v z - X.shown v u z)))) →
      (mean X.view fun v => mean (X.key v) (f v)) ≤ mean X.view A + ξ := fun f hf => by
    refine le_trans ?_ (add_le_add_right hξ _)
    simp only [Attempt.error, A, ← mean_add]
    refine mean_mono _ fun v _ => mean_mono _ fun u _ => (hf v u).trans ?_
    rw [sum_add_distrib]; exact add_le_add_right (ENNReal.sum_le_tsum _) _
  have h1 : X.rate ≤ mean X.view A + ξ := err _ fun v u => (pass_le_shown X v u).trans (sum_le_sum fun z _ => by
    rw [min_comm (sim v z), ← min_assoc, min_eq_left (s1 v u z)]
    exact (le_min_add _ (sim v z)).trans (add_le_add_right le_self_add _))
  have h2 : mean X.view g ≤ mean X.view A + ξ := by
    refine le_trans (le_of_eq (mean_congr _ fun v _ => (mean_const (X.key v) _).symm)) (err _ fun v u => sum_le_sum fun z _ => ?_)
    refine (le_min_add _ (X.shown v u z)).trans (add_le_add (min_comm _ _).le (le_add_left ?_))
    exact tsub_le_tsub_right (min_le_left _ _) _
  have fin : mean X.view A + ξ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (ENNReal.natCast_ne_top Ω)
    (mean_le _ fun v _ => mean_le _ fun u _ => (sum_le_card_nsmul _ _ 1 fun z _ => (min_le_left _ _).trans (s1 v u z)).trans
      (by simpa using hΩ v)), ne_top_of_le_ne_top ENNReal.one_ne_top (hp.trans (rate_le_one X))⟩
  have j : (ϱ * mean X.view A) ^ 2 ≤ C * (mean X.view A + ξ) := by
    have := cauchy X.view (fun v => ϱ * A v) fun _ => 1
    simp only [mul_one, one_pow, PMF.tsum_coe] at this
    rw [← mean_mul]
    exact this.trans ((mean_mono X.view fun v _ => one v).trans ((mean_mul ..).trans_le (mul_le_mul_right h2 _)))
  have := squeeze (tsub_le_iff_right.2 h1) fin j
  rw [tsub_add_cancel_of_le hp] at this
  rw [pow_mul, ← hC, ← mul_pow]
  exact ENNReal.pow_le_pow_left this

end LowerBounds.Bytes.Spectral
