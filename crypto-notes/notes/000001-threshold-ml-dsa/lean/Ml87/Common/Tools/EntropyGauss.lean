import Ml87.Common.Tools.GaussMass
import Ml87.Common.Tools.Mean
-- A copy of `Common.Tools.EntropyGauss` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The discrete Gaussian puts little mass on each residue modulo q -/
noncomputable section
namespace Common.Entropy
open Classical Finset Function
open scoped ENNReal

theorem near {σ : ℝ} (hσ : 64 ≤ σ) (x y : ℤ) (h : y ^ 2 ≤ x ^ 2 + 4096) : gauss σ 0 x ≤ 2 * gauss σ 0 y := by
  have h0 : σ ≠ 0 := by linarith
  have ht := Gauss.theta_pos (s := σ) (by linarith) 0
  rw [Gauss.gauss_apply h0, Gauss.gauss_apply h0, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have hs : (4096 : ℝ) ≤ σ ^ 2 := by nlinarith
  have hr : (y : ℝ) ^ 2 ≤ x ^ 2 + 4096 := by exact_mod_cast h
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
  unfold Gauss.rho
  simp only [sub_zero]
  calc Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (1 / 2 + -(y : ℝ) ^ 2 / (2 * σ ^ 2)) := by
        refine Real.exp_le_exp.2 ?_
        rw [div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ _ := by rw [Real.exp_add]; gcongr

/-- A set whose points lie 64 or more apart, on one side of zero, has mass at most 1/32. -/
theorem side {σ : ℝ} (hσ : 64 ≤ σ) (S : Set ℤ) (s : ℤ) (hs : s * s = 1) (h0 : ∀ x ∈ S, 0 ≤ s * x)
    (hS : ∀ x ∈ S, ∀ y ∈ S, |x - y| < 64 → x = y) : mean (gauss σ) (fun x => ind (x ∈ S)) ≤ 1 / 32 := by
  have e : mean (gauss σ) (fun x => ind (x ∈ S)) = ∑' x : S, gauss σ 0 x := by
    rw [tsum_subtype S fun x => gauss σ 0 x]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [ind, hx]
  let φ : Fin 64 × S → ℤ := fun z => z.2.1 - s * z.1.val
  have hs' : s = 1 ∨ s = -1 := mul_self_eq_one_iff.1 hs
  have inj : Injective φ := by
    rintro ⟨k, x, hx⟩ ⟨k', y, hy⟩ h
    simp only [φ] at h
    have hk := k.isLt
    have hk' := k'.isLt
    have hxy : x = y := hS x hx y hy (by rw [abs_lt]; rcases hs' with rfl | rfl <;> omega)
    subst hxy
    have : k = k' := Fin.ext (by rcases hs' with rfl | rfl <;> omega)
    rw [this]
  have h1 : ∑' z, gauss σ 0 (φ z) ≤ 1 :=
    (ENNReal.tsum_comp_le_tsum_of_injective inj _).trans (gauss σ 0).tsum_coe.le
  have h2 : 64 * ∑' x : S, gauss σ 0 x ≤ 2 := by
    calc 64 * ∑' x : S, gauss σ 0 x = ∑' _ : Fin 64, ∑' x : S, gauss σ 0 x := by simp
      _ ≤ ∑' k : Fin 64, ∑' x : S, 2 * gauss σ 0 (φ (k, x)) := by
        refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun x => near hσ _ _ ?_
        have hk := k.isLt
        have hx := h0 x.1 x.2
        have hk0 : (0 : ℤ) ≤ k.val := by positivity
        have hk1 : (k.val : ℤ) ≤ 64 := by omega
        have : φ (k, x) ^ 2 = x.1 ^ 2 - 2 * (s * x.1) * k.val + (s * s) * (k.val : ℤ) ^ 2 := by simp only [φ]; ring
        rw [this, hs]
        nlinarith [mul_nonneg hx hk0]
      _ = 2 * ∑' z, gauss σ 0 (φ z) := by rw [ENNReal.tsum_prod']; simp only [ENNReal.tsum_mul_left]
      _ ≤ 2 := by simpa using mul_le_mul_right h1 2
  rw [e, ENNReal.le_div_iff_mul_le (by simp) (by simp), ← ENNReal.mul_le_mul_iff_left (c := 2) (by simp) (by simp)]
  calc _ = 64 * ∑' x : S, gauss σ 0 x := by rw [mul_assoc, mul_comm]; norm_num
    _ ≤ _ := by simpa using h2

theorem residue {σ : ℝ} (hσ : 64 ≤ σ) (c : Fq) : mean (gauss σ) (fun x => ind ((x : Fq) = c)) ≤ 1 / 16 := by
  have apart : ∀ x y : ℤ, (x : Fq) = c → (y : Fq) = c → |x - y| < 64 → x = y := by
    intro x y hx hy h
    have hd : ((q : ℕ) : ℤ) ∣ x - y := (ZMod.intCast_eq_intCast_iff_dvd_sub y x q).1 (hy.trans hx.symm)
    have := Int.eq_zero_of_abs_lt_dvd hd (h.trans (by norm_num [q]))
    omega
  have h1 := side hσ {x | (x : Fq) = c ∧ 0 ≤ x} 1 (by norm_num) (fun x hx => by simpa using hx.2)
    fun x hx y hy => apart x y hx.1 hy.1
  have h2 := side hσ {x | (x : Fq) = c ∧ x ≤ 0} (-1) (by norm_num) (fun x hx => by simpa using hx.2)
    fun x hx y hy => apart x y hx.1 hy.1
  calc _ ≤ mean (gauss σ) fun x => ind (x ∈ {x : ℤ | (x : Fq) = c ∧ 0 ≤ x}) +
        ind (x ∈ {x : ℤ | (x : Fq) = c ∧ x ≤ 0}) :=
        mean_mono _ fun x _ => le_trans (ind_mono fun h => (le_total 0 x).imp (⟨h, ·⟩) (⟨h, ·⟩)) (ind_or_le _ _)
    _ ≤ 1 / 32 + 1 / 32 := by rw [mean_add]; gcongr
    _ = 1 / 16 := by
      rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num

end Common.Entropy
