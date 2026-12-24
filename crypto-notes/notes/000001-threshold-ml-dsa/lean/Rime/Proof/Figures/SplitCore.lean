import Rime.Proof.Lemmas.Gaussian.HintSplitAsm
import Rime.Proof.Lemmas.Gaussian.HintSplitCos
import Rime.Proof.Lemmas.Gaussian.HintSplitMaj
import Rime.Proof.Lemmas.Gaussian.HintSplitPt
import Rime.Proof.Lemmas.Gaussian.HintSplitR2
import Rime.Proof.Lemmas.Gaussian.HintTheta
open scoped ENNReal BigOperators Classical
namespace Rime.Constants
open Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (wP SR nsq rho coin)
open Rime.Lemmas.Renyi.Resp (e1 kappa dF psiF Psi one_le_e1 one_sub_inv_e1_le etaPlus_nonneg gPlus_nonneg dF_nonneg psiF_nonneg)

theorem psi_step {a u u0 : ℝ} (ha : 2 ≤ a) (h0 : 0 ≤ u) (h : u ≤ u0) (h1 : u0 ≤ 1) :
    Psi a u ≤ Psi a u0 + a ^ 2 * ((u0 - u) * (1 - u)) := by
  unfold Psi
  rcases h0.eq_or_lt with rfl | h0
  · rw [Real.zero_rpow (by linarith)]
    have := Real.rpow_nonneg h a
    nlinarith [mul_nonneg (show 0 ≤ a * (a - 1) by nlinarith) h]
  · have t1 := one_add_mul_self_le_rpow_one_add (s := u0 / u - 1) (by have := div_nonneg (h0.le.trans h) h0.le; linarith)
      (show 1 ≤ a by linarith)
    have t2 := one_add_mul_self_le_rpow_one_add (s := u - 1) (by linarith) (show 1 ≤ a - 1 by linarith)
    rw [add_sub_cancel] at t1 t2
    rw [Real.div_rpow (h0.le.trans h) h0.le, le_div_iff₀ (Real.rpow_pos_of_pos h0 a)] at t1
    have e : u ^ a = u ^ (a - 1) * u := by rw [Real.rpow_sub_one h0.ne']; field_simp
    have t3 : u ^ a + a * u ^ (a - 1) * (u0 - u) ≤ u0 ^ a := by
      refine le_of_eq_of_le ?_ t1; rw [e]; field_simp
    have t4 : a * (u0 - u) * (1 + (a - 1) * (u - 1)) ≤ a * (u0 - u) * u ^ (a - 1) :=
      mul_le_mul_of_nonneg_left t2 (by nlinarith)
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 1 - u by linarith))]

theorem point {ι : Type} [Fintype ι] (σ v : ι → ℝ) (M α d0 : ℝ) (ac : (ι → ℤ) → ℝ) (hσ : ∀ i, 0 < σ i)
    (hM : 1 < M) (hα : 2 ≤ α) (hd0 : 0 ≤ d0)
    (hac : ∀ x, 0 ≤ ac x ∧ min 1 (aT σ v M x) - d0 ≤ ac x ∧ ac x ≤ min 1 (aT σ v M x)) (x : ι → ℤ) :
    let b := √(nsq σ v)
    let u := ac x * M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i)
    let T := M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i)
    let y := xiS σ v (fun i => x i + v i) - kappa M b
    0 ≤ u ∧ u ≤ 1 ∧ 1 - u ≤ dF b y + d0 * T ∧
      Psi α u ≤ (psiF α b y + α ^ 2 * d0 * dF b y + α ^ 2 * d0 * d0) + α ^ 2 * d0 ^ 2 / 2 * T ^ 2 := by
  intro b u T y
  have hρ : ∀ z : ι → ℝ, 0 < rho σ z := fun z => Real.exp_pos _
  have hM0 : 0 < M := by linarith
  have haT : ∀ x, 0 < aT σ v M x := fun x => div_pos (hρ _) (mul_pos hM0 (hρ _))
  obtain ⟨p0, p1, p2, p3⟩ := splitPt σ v M α 0 (fun x => min 1 (aT σ v M x)) hσ hM hα le_rfl
    (fun x => ⟨le_min zero_le_one (haT x).le, by linarith, le_rfl, fun h => min_eq_left h⟩) x
  obtain ⟨h0, hlo, hhi⟩ := hac x
  have hT0 : 0 < T := div_pos (mul_pos hM0 (hρ _)) (hρ _)
  have hTa : T * aT σ v M x = 1 := by
    have := (hρ fun i => (x i : ℝ)).ne'; have := (hρ fun i => x i + v i).ne'
    simp only [T, aT]; field_simp
  have hu : u = ac x * T := by simp only [u, T]; ring
  have hu' : min 1 (aT σ v M x) * M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i) = min 1 (aT σ v M x) * T := by
    simp only [T]; ring
  rw [hu'] at p0 p1 p2 p3
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at p2 p3
  have hF1 : 0 ≤ dF b y := dF_nonneg (Real.sqrt_nonneg _) y
  have hF2 : 0 ≤ psiF α b y := psiF_nonneg (by linarith) b y
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have uu : u ≤ min 1 (aT σ v M x) * T := by rw [hu]; exact mul_le_mul_of_nonneg_right hhi hT0.le
  have ul : min 1 (aT σ v M x) * T - u ≤ d0 * T := by rw [hu]; nlinarith
  refine ⟨u0, uu.trans p1, by linarith, ?_⟩
  have k1 : 0 ≤ α ^ 2 * d0 * dF b y := by positivity
  have k2 : 0 ≤ α ^ 2 * d0 ^ 2 := by positivity
  rcases le_total 1 (aT σ v M x) with hA | hA
  · have hT1 : T ≤ 1 := by nlinarith
    have s := psi_step hα u0 uu p1
    have m : (min 1 (aT σ v M x) * T - u) * (1 - u) ≤ d0 * (dF b y + d0) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by linarith) hd0
    have := mul_le_mul_of_nonneg_left m (sq_nonneg α)
    have : 0 ≤ α ^ 2 * d0 ^ 2 / 2 * T ^ 2 := by positivity
    nlinarith
  · rw [min_eq_right hA, mul_comm, hTa] at ul
    have hP := Lemmas.Renyi.Resp.Psi_le_sqD hα u0 (uu.trans p1)
    have hsq : (1 - u) ^ 2 ≤ (d0 * T) ^ 2 := pow_le_pow_left₀ (by linarith) ul 2
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg α)
    nlinarith

theorem splitCore {ι G : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] (Ab : (ι → ℤ) →+ G)
    (σ v : ι → ℝ) {ω ε M α d0 b' bmax θ : ℝ} (ac : (ι → ℤ) → ℝ) (w : G) (hAb : Function.Surjective Ab) (hσ : ∀ i, 0 < σ i)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hε0 : 0 ≤ ε) (hε3 : ε ≤ 1 / 3) (hM : 1 < M) (hα : 2 ≤ α) (hd0 : 0 ≤ d0) (hb0 : 0 < b')
    (hb : √(nsq σ v) ≤ b') (hbb : b' ≤ bmax) (hg : Good Ab (fun i => ω * σ i) ε) (hδ : dBar ε ω M d0 bmax ≤ 1 / 2)
    (hθ : 0 ≤ θ) (pt : ∀ x : ι → ℤ, let b := √(nsq σ v)
      let u := ac x * M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i)
      let T := M * rho σ (fun i => (x i : ℝ)) / rho σ (fun i => x i + v i)
      let y := xiS σ v (fun i => x i + v i) - kappa M b
      0 ≤ u ∧ u ≤ 1 ∧ 1 - u ≤ dF b y + d0 * T ∧
        Psi α u ≤ (psiF α b y + θ * dF b y + θ * d0) + α ^ 2 * d0 ^ 2 / 2 * T ^ 2) :
    let W : ((ι → ℤ) → ℝ) → (ι → ℤ) → ℝ≥0∞ := fun f z => if Ab z = w then ENNReal.ofReal (f z) else 0
    let t := ((∑' z, W (fun z => rho σ (fun i => z i) * ac z) z) * (∑' z, W (fun z => rho σ fun i => z i) z)⁻¹).toReal
    (|M * t - 1| ≤ yOf ε ω M d0 bmax ∧ M * t ≤ e1 ε) ∧ ∑' z, W (fun z => rho σ (fun i => z i) * ac z) z ≠ 0 ∧
    SR α (wP (W fun z => rho σ (fun i => z i) * ac z)) (wP (W fun z => rho σ fun i => z i + v i)) ≤
      1 + ENNReal.ofReal (Real.exp (2 * α * dBar ε ω M d0 bmax) * (e1 ε * M * gP ω α M b' + θ * (e1 ε * M * mP ω M bmax)
        + θ * d0 + α ^ 2 * d0 ^ 2 / 2 * (M ^ 2 * (Real.exp (bmax ^ 2) * e1 ε)))) := by
  intro W t
  have hε1 : ε < 1 := by linarith
  have hM0 : 0 < M := by linarith
  have he1 : 1 ≤ e1 ε := one_le_e1 hε0 hε1
  have he0 : 0 ≤ e1 ε := by linarith
  set b := √(nsq σ v) with hbd
  have hρ : ∀ z : ι → ℝ, 0 < rho σ z := fun z => Real.exp_pos _
  obtain ⟨c1, c2, c3, c4, c5, -, c7⟩ := splitCos smoothA_holds (major_of smoothA_holds) Ab σ v ω ε M α bmax hAb hσ hω0 hω1
    hε0 hε1 hM (by linarith) (by linarith) (hb.trans hbb) hg w
  obtain ⟨-, -, -, -, -, c6, -⟩ := splitCos smoothA_holds (major_of smoothA_holds) Ab σ v ω ε M α b' hAb hσ hω0 hω1
    hε0 hε1 hM (by linarith) hb0 hb hg w
  set I : (ι → ℤ) → ℝ := fun z => if Ab z = w then 1 else 0 with hI
  have hI0 : ∀ z, 0 ≤ I z := fun z => by simp only [hI]; split_ifs <;> norm_num
  have hW : ∀ f z, W f z = ENNReal.ofReal (I z * f z) := fun f z => by simp only [W, hI]; split_ifs <;> simp
  set q : (ι → ℤ) → ℝ := fun z => I z * rho σ (fun i => z i + v i) with hqd
  set r : (ι → ℤ) → ℝ := fun z => I z * rho σ (fun i => z i) with hrd
  set u : (ι → ℤ) → ℝ := fun z => ac z * M * (rho σ fun i => (z i : ℝ)) / rho σ (fun i => z i + v i) with hud
  set T : (ι → ℤ) → ℝ := fun z => M * (rho σ fun i => (z i : ℝ)) / rho σ (fun i => z i + v i) with hTd
  set F1 : (ι → ℤ) → ℝ := fun z => dF b (xiS σ v (fun i => z i + v i) - kappa M b) with hF1d
  set F2 : (ι → ℤ) → ℝ := fun z => psiF α b (xiS σ v (fun i => z i + v i) - kappa M b) with hF2d
  have hW' : ∀ z (t : ℝ), (if Ab z = w then ENNReal.ofReal t else 0) = ENNReal.ofReal (I z * t) := fun z t => hW (fun _ => t) z
  simp only [hW'] at c1 c2 c3 c4 c5 c6 c7
  simp only [t, hW]
  have hq : ∀ z, 0 ≤ q z := fun z => mul_nonneg (hI0 z) (hρ _).le
  have hr : ∀ z, 0 ≤ r z := fun z => mul_nonneg (hI0 z) (hρ _).le
  have hT : ∀ z, 0 ≤ T z := fun z => div_nonneg (mul_nonneg hM0.le (hρ _).le) (hρ _).le
  have hF1 : ∀ z, 0 ≤ F1 z := fun z => dF_nonneg (Real.sqrt_nonneg _) _
  have hF2 : ∀ z, 0 ≤ F2 z := fun z => psiF_nonneg (by linarith) _ _
  have hmP : 0 ≤ mP ω M bmax := etaPlus_nonneg (by linarith) hM0.le _
  have hgP : 0 ≤ gP ω α M b' := gPlus_nonneg (by nlinarith) hM0.le _ _ _
  have pull : ∀ {k : ℝ} (f : (ι → ℤ) → ℝ), 0 ≤ k →
      ∑' z, ENNReal.ofReal (k * f z) = ENNReal.ofReal k * ∑' z, ENNReal.ofReal (f z) := fun f hk => by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun z => ENNReal.ofReal_mul hk
  have hm1 : ∑' z, ENNReal.ofReal (q z * F1 z) ≤ ENNReal.ofReal (e1 ε * M * mP ω M bmax) * ∑' z, ENNReal.ofReal (q z) := by
    simpa only [hqd, hF1d, mul_assoc] using c5
  have hm2 : ∑' z, ENNReal.ofReal (q z * T z) ≤ ENNReal.ofReal (e1 ε * M) * ∑' z, ENNReal.ofReal (q z) := by
    have e : ∀ z, q z * T z = M * r z := fun z => by
      have := (hρ fun i => z i + v i).ne'; simp only [hqd, hTd, hrd]; field_simp
    simp only [e]; rw [pull _ hM0.le, mul_comm (e1 ε), ENNReal.ofReal_mul hM0.le, mul_assoc]; gcongr
  have hm3 : ∑' z, ENNReal.ofReal (q z * (F2 z + θ * F1 z + θ * d0)) ≤ ENNReal.ofReal
      (e1 ε * M * gP ω α M b' + θ * (e1 ε * M * mP ω M bmax) + θ * d0) * ∑' z, ENNReal.ofReal (q z) := by
    have k1 := hθ
    have k2 : 0 ≤ θ * d0 := by positivity
    have e : ∀ z, ENNReal.ofReal (q z * (F2 z + θ * F1 z + θ * d0)) = ENNReal.ofReal (q z * F2 z) +
        ENNReal.ofReal (θ * (q z * F1 z)) + ENNReal.ofReal (θ * d0 * q z) := fun z => by
      have := mul_nonneg (hq z) (hF2 z); have := mul_nonneg k1 (mul_nonneg (hq z) (hF1 z))
      rw [← ENNReal.ofReal_add (by assumption) (by assumption),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg k2 (hq z))]
      congr 1; ring
    have h3 : ∑' z, ENNReal.ofReal (q z * F2 z) ≤ ENNReal.ofReal (e1 ε * M * gP ω α M b') * ∑' z, ENNReal.ofReal (q z) := by
      simpa only [hqd, hF2d, mul_assoc] using c6
    simp only [e]
    rw [ENNReal.tsum_add, ENNReal.tsum_add, pull _ k1, pull _ k2, ENNReal.ofReal_add (by positivity) k2,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (q := e1 ε * M * mP ω M bmax) k1, add_mul, add_mul,
      mul_assoc (ENNReal.ofReal θ)]
    gcongr
  have hm4 : ∑' z, ENNReal.ofReal (q z * T z ^ 2) ≤
      ENNReal.ofReal (M ^ 2 * (Real.exp (bmax ^ 2) * e1 ε)) * ∑' z, ENNReal.ofReal (q z) := by
    have e : ∀ z, q z * T z ^ 2 = M ^ 2 * (I z * ((rho σ fun i => (z i : ℝ)) ^ 2 / rho σ fun i => z i + v i)) := fun z => by
      have := (hρ fun i => z i + v i).ne'; simp only [hqd, hTd]; field_simp
    simp only [e]; rw [pull _ (sq_nonneg M), ENNReal.ofReal_mul (sq_nonneg M), mul_assoc]; gcongr
  have hδeq : e1 ε * M * mP ω M bmax + d0 * (e1 ε * M) = dBar ε ω M d0 bmax := by unfold dBar; ring
  have hδ0 : 0 ≤ dBar ε ω M d0 bmax := by rw [← hδeq]; positivity
  have R := split_R q u F1 (fun z => F2 z + θ * F1 z + θ * d0) T (a := α) (c := 1 / M) hq
    (fun z => (pt z).1) (fun z => (pt z).2.1) hF1 (fun z => by have := hF1 z; have := hF2 z; positivity) hT
    (by positivity) hd0 hα (by positivity) (by positivity) (by positivity) (by positivity)
    (fun z => (pt z).2.2.1) (fun z => (pt z).2.2.2) c1 c2 hm1 hm2 hm3 hm4 hδeq.le hδ
  have hP : ∀ z, I z * (rho σ (fun i => (z i : ℝ)) * ac z) = 1 / M * q z * u z := fun z => by
    have := (hρ fun i => z i + v i).ne'; simp only [hqd, hud]; field_simp
  have hWP : (W fun z => rho σ (fun i => z i) * ac z) = fun z => ENNReal.ofReal (1 / M * q z * u z) :=
    funext fun z => (hW' z _).trans (congrArg _ (hP z))
  have hWQ : (W fun z => rho σ fun i => z i + v i) = fun z => ENNReal.ofReal (q z) := funext fun z => hW' z _
  obtain ⟨hsq, hsqu, hlo, hhi, hZe⟩ := split_delta q u F1 T hq (fun z => (pt z).1) (fun z => (pt z).2.1) hF1 hT
    hd0 (by positivity) (by positivity) (fun z => (pt z).2.2.1) c2 hm1 hm2
  rw [hδeq] at hlo
  have hRt : ∑' z, ENNReal.ofReal (r z) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top c2) c3
  have hR0 : ∑' z, ENNReal.ofReal (r z) ≠ 0 := fun h => c1 (le_antisymm (c4.trans_eq (by rw [h, mul_zero])) bot_le)
  obtain ⟨hsr, h1r⟩ := split_real hr he0 c2 c3
  obtain ⟨-, h2r⟩ := split_real hq he0 hRt c4
  have hRe : ∑' z, ENNReal.ofReal (r z) = ENNReal.ofReal (∑' z, r z) := (ENNReal.ofReal_tsum_of_nonneg hr hsr).symm
  rw [hZe, ENNReal.toReal_ofReal (tsum_nonneg hq)] at h1r
  rw [hRe, ENNReal.toReal_ofReal (tsum_nonneg hr)] at h2r
  have hZr : 0 < ∑' z, r z := (tsum_nonneg hr).lt_of_ne fun h => hR0 (by rw [hRe, ← h, ENNReal.ofReal_zero])
  have hrate := split_rate hZr hε0 he1 (split_e1_le hε0 hε3) (one_sub_inv_e1_le hε0 hε1) hδ0 hδ hlo hhi h2r h1r
  simp only [hP]
  refine ⟨?_, R.2, ?_⟩
  · have hqu : ∀ z, 0 ≤ q z * u z := fun z => mul_nonneg (hq z) (pt z).1
    simp only [mul_assoc (1 / M)]
    rw [pull _ (by positivity), ← ENNReal.ofReal_tsum_of_nonneg hqu hsqu, hRe, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (tsum_nonneg hqu),
      ENNReal.toReal_ofReal hZr.le, show M * (1 / M * (∑' z, q z * u z) * (∑' z, r z)⁻¹) = (∑' z, q z * u z) / ∑' z, r z by
        field_simp]
    exact ⟨hrate.2.2, hrate.2.1⟩
  · rw [hWP, hWQ]
    exact R.1
end Rime.Constants
