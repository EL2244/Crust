import MoulinMajority.Live.Hints.Proof.TransferBase
import Moulin.Proof.Rejection.Gate
import Moulin.Proof.Renyi.AdIdealA
import Common.Tools.Mean
/-! # The nonce of a block plus the noise is nearly normal -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset MeasureTheory ProbabilityTheory
open Moulin.Rejection Moulin.Rejection.Bridge Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Nonce
open scoped ENNReal

theorem scaled_slice (c : ℝ) (j : Fin 4) :
    (γ (Fin 11264)).map (fun z => c • Moulin.slice z j) = (normal 5 c).prod (normal 6 c) := by
  have h1 : iIndepFun (fun (i : Fin 11264) (ω : Fin 11264 → ℝ) => c * ω i) (γ (Fin 11264)) :=
    iIndepFun_pi (X := fun _ x => c * x) fun _ => by fun_prop
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun k => Measurable.aemeasurable (by fun_prop)).1 (h1.precomp (spot_inj j))
  have h3 (i : Fin 11264) : (γ (Fin 11264)).map (fun ω => c * ω i) = gaussianReal 0 (c ^ 2).toNNReal := by
    rw [show (fun ω : Fin 11264 → ℝ => c * ω i) = (c * ·) ∘ fun ω => ω i from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
      show (γ (Fin 11264)).map (fun ω => ω i) = γ1 from (measurePreserving_eval _ i).map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal _ (sq_nonneg c)]
  simp only [h3] at h2
  have h4 := (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin (5 * 256) ⊕ Fin (6 * 256) => ℝ)
    fun _ => gaussianReal 0 (c ^ 2).toNNReal).map_eq
  rw [← h2, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)] at h4
  exact h4
theorem κ_inv : κ⁻¹ = √((Moulin.variance : ℝ) * (161 / 160)) := by
  have := κ_pos; have := var_pos
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have h := κ_sq
  rw [Real.sq_sqrt (by positivity), rho_sq] at *
  field_simp
  linarith

/-- The density of the nonce plus the noise over the normal density is within 2^-32 of 1 in the mean square. -/
theorem ratio_sq : ∫ y, (src.F rho y - 1) ^ 2 ∂γ (Fin 11264) ≤ (17 / 10 ^ 11) ^ 2 := by
  obtain ⟨-, h2, h3⟩ := normOK_src law rho_nonneg rho_lt ⟨Fintype.card_fin _, flat_mixer, dbh⟩ specRem
  have tF : Ad.Tame (src.F rho) := PrimP.tame_srcF src rho_nonneg rho_lt
  have tK (k) : Ad.Tame (FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k) := PrimP.tame_FrK _ _ _ _
  set R : (Fin 11264 → ℝ) → ℝ := fun y => src.F rho y - 1 - ∑ k ∈ K1, FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k y with hR
  have tS : Ad.Tame fun y => ∑ k ∈ K1, FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k y := Ad.Tame.sum _ fun k _ => tK k
  have tR : Ad.Tame R := (tF.sub (Ad.Tame.const 1)).sub tS
  have a1 := Num.n2_sum_le (ι := Fin 11264) (univ : Finset (Fin 2))
    ![R, fun y => ∑ k ∈ K1, FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k y] (fun i _ => by
      fin_cases i
      exacts [tR.memLp_two, tS.memLp_two])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at a1
  have a2 := Num.n2_sum_le (ι := Fin 11264) K1 (fun k => FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k) fun k _ => (tK k).memLp_two
  have a3 : Num.n2 R ≤ 1 / 2 ^ 58 := Real.sqrt_le_iff.2 ⟨by positivity, h3⟩
  have pos (k) : (0 : ℝ) ≤ n1q k := by
    have : (0 : ℚ) ≤ n1q k := by
      unfold n1q; split
      · positivity
      · exact le_refl 0
    exact_mod_cast this
  have a4 : ∑ k ∈ K1, Num.n2 (FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k) ≤ ∑ k ∈ K1, (n1q k : ℝ) :=
    sum_le_sum fun k hk => Real.sqrt_le_iff.2 ⟨pos k, h2 k hk⟩
  have a5 : ∑ k ∈ K1, (n1q k : ℝ) + 1 / 2 ^ 58 ≤ 17 / 10 ^ 11 := by
    have : ∑ k ∈ K1, n1q k + 1 / 2 ^ 58 ≤ 17 / 10 ^ 11 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this ⊢
    exact this
  have e : (fun y => R y + ∑ k ∈ K1, FrK (law.d rho) Moulin.Proof.Nonce.mixer 1 k y) = fun y => src.F rho y - 1 :=
    funext fun y => by simp only [hR]; ring
  rw [e] at a1
  rw [← Hnorm.n2_sq]
  exact pow_le_pow_left₀ (Num.n2_nonneg _) (by linarith) 2

theorem src_weight (b : Moulin.Block) : unif Moulin.Block b = .ofReal (src.w b) := by
  have h1 := src.sum_w
  rw [sum_congr rfl fun b' _ => (show src.w b' = src.w b from rfl), sum_const, card_univ, nsmul_eq_mul] at h1
  rw [eq_inv_of_mul_eq_one_right h1, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
    PMF.uniformOfFintype_apply]
theorem shown_eq_ratio (j : Fin 4) {H : Reals → ℝ≥0∞} (hH : Measurable H) (b : Moulin.Block) :
    shown b j 0 H = ∫⁻ y, ENNReal.ofReal (∏ a, k1 (1 - rho ^ 2) (src.x b a) (y a)) * H (κ⁻¹ • Moulin.slice y j) ∂γ (Fin 11264) := by
  have φ : 0 < 1 - rho ^ 2 := by rw [rho_sq]; norm_num
  have m3 (c : ℝ) : Measurable fun z : Fin 11264 → ℝ => c • Moulin.slice z j := (measurable_slice j).const_smul c
  have m4 : Measurable fun g : Fin 11264 → ℝ => fun a => src.x b a + √(1 - rho ^ 2) * g a := by fun_prop
  have m5 : Measurable fun ε : Reals => H (real (b.nonce j) + 0 + ε) := hH.comp (by fun_prop)
  have m6 := (measurable_prod_k1 (1 - rho ^ 2) (src.x b) univ).ennreal_ofReal
  have step := lintegral_withDensity_eq_lintegral_mul (γ (Fin 11264)) m6 (hH.comp (m3 κ⁻¹))
  rw [← IdealP.map_gaussV (φ := fun _ => 1 - rho ^ 2) (fun _ => φ) (src.x b), lintegral_map (hH.comp (m3 κ⁻¹)) m4] at step
  refine Eq.trans ?_ step
  rw [shown, ← noise_eq j, lintegral_map m5 (m3 _)]
  refine lintegral_congr fun z => congrArg H ?_
  change _ = κ⁻¹ • Moulin.slice (src.x b + √(1 - rho ^ 2) • z) j
  rw [slice_add, slice_smul, slice_whole (whole_src b).1, (whole_src b).2, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ κ_pos.ne', one_smul, noise_scale, add_zero]
theorem mean_shown (j : Fin 4) {H : Reals → ℝ≥0∞} (hH : Measurable H) : mean (unif Moulin.Block) (fun b => shown b j 0 H) =
    ∫⁻ y, ENNReal.ofReal (src.F rho y) * H (κ⁻¹ • Moulin.slice y j) ∂γ (Fin 11264) := by
  have φ : 0 < 1 - rho ^ 2 := by rw [rho_sq]; norm_num
  have m3 : Measurable fun z : Fin 11264 → ℝ => H (κ⁻¹ • Moulin.slice z j) := hH.comp ((measurable_slice j).const_smul κ⁻¹)
  have m6 (b : Moulin.Block) := (measurable_prod_k1 (1 - rho ^ 2) (src.x b) univ).ennreal_ofReal
  have e (y : Fin 11264 → ℝ) : ENNReal.ofReal (src.F rho y) =
      ∑ b, ENNReal.ofReal (src.w b) * ENNReal.ofReal (∏ a, k1 (1 - rho ^ 2) (src.x b a) (y a)) := by
    rw [IdealP.F_k1 src (by linarith), Src.Ex, ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (src.w_nonneg b) (prod_nonneg fun a _ => (k1_pos φ _ _).le)]
    exact sum_congr rfl fun b _ => ENNReal.ofReal_mul (src.w_nonneg b)
  have m7 (b : Moulin.Block) : Measurable fun y : Fin 11264 → ℝ =>
      ENNReal.ofReal (∏ a, k1 (1 - rho ^ 2) (src.x b a) (y a)) * H (κ⁻¹ • Moulin.slice y j) := (m6 b).mul m3
  simp only [e, sum_mul, mul_assoc]
  rw [lintegral_finsetSum _ fun b _ => (m7 b).const_mul (ENNReal.ofReal (src.w b)), mean, tsum_fintype]
  refine sum_congr rfl fun b _ => ?_
  rw [lintegral_const_mul _ (m7 b), src_weight, shown_eq_ratio j hH]

theorem split_point {F : ℝ} (hF : 0 ≤ F) {h : ℝ≥0∞} (h1 : h ≤ 1) :
    .ofReal 0.999 * h ≤ .ofReal F * h + .ofReal (250 * (F - 1) ^ 2) := by
  lift h to NNReal using ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have a : (h : ℝ) ≤ 1 := by exact_mod_cast h1
  have b : (0 : ℝ) ≤ h := h.2
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hF,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (h + 500 * (F - 1)), mul_nonneg b (sub_nonneg.2 a)]
theorem normalNonce : NormalNonce := fun j H hH h1 => by
  have φ : 0 < 1 - rho ^ 2 := by rw [rho_sq]; norm_num
  have m3 : Measurable fun z : Fin 11264 → ℝ => κ⁻¹ • Moulin.slice z j := (measurable_slice j).const_smul κ⁻¹
  have tF : Ad.Tame (src.F rho) := PrimP.tame_srcF src rho_nonneg rho_lt
  have pos (y) : 0 ≤ src.F rho y := by
    rw [IdealP.F_k1 src (by linarith)]
    exact (IdealP.Ex_pos src fun x => prod_pos fun a _ => k1_pos φ _ _).le
  have rest : ∫⁻ y, ENNReal.ofReal (250 * (src.F rho y - 1) ^ 2) ∂γ (Fin 11264) ≤ .ofReal (1 / 2 ^ 56) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (((tF.sub (Ad.Tame.const 1)).pow 2).const_mul 250).integrable
      (Filter.Eventually.of_forall fun y => by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ratio_sq (by norm_num)).trans (by norm_num))
  rw [mean_shown j hH, full, ← κ_inv, ← scaled_slice κ⁻¹ j, lintegral_map hH m3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono fun y => split_point (pos y) (h1 _)).trans ?_
  exact (lintegral_add_left (tF.meas.ennreal_ofReal.mul (hH.comp m3)) _).trans_le (add_le_add le_rfl rest)
end MoulinMajority.Live.Hints
