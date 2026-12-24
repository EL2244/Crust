import MomentMatching.Proof.Nonces
/-! # The continuous weight -/

set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix NNReal
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nsq_sub (σ x d : ι → ℝ) : nsq σ (x - d) = nsq σ x - 2 * ipS σ x d + nsq σ d := by
  unfold nsq ipS
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  by_cases h : σ k = 0
  · simp [h]
  · field_simp; ring

theorem ipS_sum {n : ℕ} (σ d : ι → ℝ) (y : Fin n → ι → ℝ) : ∑ i, ipS σ (y i) d = ipS σ (∑ i, y i) d := by
  unfold ipS
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_div]

theorem Nd_sub (σ w d : ι → ℝ) : Discrete.Nd σ (w - d) = Discrete.Nd σ w * Real.exp (ipS σ w d - nsq σ d / 2) := by
  rw [Nd_exp, Nd_exp, nsq_sub, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem prod_Nd_sub {n : ℕ} (σ d : ι → ℝ) (y : Fin n → ι → ℝ) :
    ∏ i, Discrete.Nd σ (y i - d) = (∏ i, Discrete.Nd σ (y i)) * Real.exp (ipS σ (∑ i, y i) d - n * nsq σ d / 2) := by
  rw [Finset.prod_congr rfl fun i _ => Nd_sub σ (y i) d]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← ipS_sum, Finset.sum_sub_distrib]
  congr 2
  simp [Finset.sum_const]
  ring

theorem det_diag_inv {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) :
    √((diagonal fun i => 1 / σ i ^ 2)⁻¹).det = ∏ i, σ i := by
  have h : (diagonal fun i => 1 / σ i ^ 2)⁻¹ = diagonal fun i => σ i ^ 2 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; have := hσ i; field_simp
  rw [h, det_diagonal, Finset.prod_pow, Real.sqrt_sq (Finset.prod_nonneg fun i _ => (hσ i).le)]

theorem lintegral_Nd {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : ∫⁻ x : ι → ℝ, ENNReal.ofReal (Discrete.Nd σ x) = 1 := by
  set P : Matrix ι ι ℝ := diagonal fun i => 1 / σ i ^ 2
  have hP : P.PosDef := PosDef.diagonal fun i => by have := hσ i; positivity
  have hg : ∀ x : ι → ℝ, Discrete.Nd σ x = (∏ i, (σ i * √(2 * Real.pi))⁻¹) * gshape P 0 x := by
    intro x
    have hq : ∀ i, ∑ j, (x i - (0 : ι → ℝ) i) * P i j * (x j - (0 : ι → ℝ) j) = (x i / σ i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [P, diagonal_apply_ne _ (Ne.symm hj)]) (by simp)]
      have := hσ i
      simp only [P, diagonal_apply_eq, Pi.zero_apply, sub_zero]
      field_simp
    rw [Nd_exp]
    unfold gshape
    rw [Finset.sum_congr rfl fun i _ => hq i]
    rfl
  have hC : 0 ≤ ∏ i, (σ i * √(2 * Real.pi))⁻¹ :=
    Finset.prod_nonneg fun i _ => by have := hσ i; positivity
  simp_rw [hg, ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [gshape_eq hP]
  have hK : 0 ≤ √(2 * Real.pi) ^ Fintype.card ι * √(P⁻¹).det := by positivity
  simp_rw [ENNReal.ofReal_mul hK]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pdfM hP.inv 0, mul_one,
    ← ENNReal.ofReal_mul hC, det_diag_inv hσ, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun i _ => ?_]
  · simp
  · have := hσ i; have := Real.pi_pos; field_simp

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nsq_scale (σ T : ι → ℝ) {h : ℝ} (hh : 0 < h) : nsq (fun k => √h * σ k) T = nsq σ T / h := by
  unfold nsq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hh.le, div_pow]
  by_cases h0 : σ k = 0
  · simp [h0]
  · field_simp

theorem Nd_posS {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (x : ι → ℝ) : 0 < Discrete.Nd σ x := by
  rw [Nd_exp]
  exact mul_pos (Finset.prod_pos fun k _ => by have := hσ k; have := Real.pi_pos; positivity) (Real.exp_pos _)

theorem lintegral_T {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {h : ℝ} (hh : 0 < h) (S : ι → ℝ) :
    ∫⁻ T : ι → ℝ, ENNReal.ofReal (Real.exp (ipS σ S (fun k => (S k - T k) / h) -
      h * nsq σ (fun k => (S k - T k) / h) / 2)) = ENNReal.ofReal (1 / Discrete.Nd (fun k => √h * σ k) S) := by
  have hσh : ∀ k, 0 < √h * σ k := fun k => mul_pos (Real.sqrt_pos.2 hh) (hσ k)
  set C : ℝ := ∏ i, (√h * σ i * √(2 * Real.pi))⁻¹ with hC
  have hC0 : 0 < C := Finset.prod_pos fun k _ => by have := hσh k; have := Real.pi_pos; positivity
  have he : ∀ T : ι → ℝ, Real.exp (ipS σ S (fun k => (S k - T k) / h) - h * nsq σ (fun k => (S k - T k) / h) / 2) =
      Real.exp (nsq σ S / (2 * h)) / C * Discrete.Nd (fun k => √h * σ k) T := by
    intro T
    rw [Nd_exp, nsq_scale σ T hh, ← hC]
    field_simp
    rw [← Real.exp_add]
    congr 1
    unfold ipS nsq
    beta_reduce
    have key : (∑ k, S k * ((S k - T k) / h) / σ k ^ 2) * 2 - h * ∑ i, ((S i - T i) / h / σ i) ^ 2 =
        ∑ k, ((S k / σ k) ^ 2 - (T k / σ k) ^ 2) / h := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hσ k
      field_simp
      ring
    rw [key, ← Finset.sum_div, Finset.sum_sub_distrib]
    field_simp
    ring
  simp_rw [he]
  have h1 : 0 ≤ Real.exp (nsq σ S / (2 * h)) / C := by positivity
  simp_rw [ENNReal.ofReal_mul h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Nd hσh, mul_one]
  congr 1
  rw [Nd_exp, nsq_scale σ S hh, ← hC]
  rw [one_div, mul_inv, ← Real.exp_neg]
  field_simp

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def yhat {n : ℕ} (y : Fin n → ι → ℝ) (S : ι → ℝ) : Fin (n + 1) → ι → ℝ := Fin.snoc y (S - ∑ j, y j)

theorem sum_yhat {n : ℕ} (y : Fin n → ι → ℝ) (S : ι → ℝ) : ∑ i, yhat y S i = S := by
  unfold yhat
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel

theorem prod_yhat {n : ℕ} (g : (ι → ℝ) → ℝ≥0∞) (y : Fin n → ι → ℝ) (S : ι → ℝ) :
    ∏ i, g (yhat y S i) = (∏ j, g (y j)) * g (S - ∑ j, y j) := by
  unfold yhat
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem subst_pt {n : ℕ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (K : (Fin (n + 1) → ι → ℝ) → ℝ≥0∞)
    (S T : ι → ℝ) (y : Fin n → ι → ℝ) :
    (∏ i, ENNReal.ofReal (Discrete.Nd σ ((Fin.snoc (fun j => y j - fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ))
        (T - ∑ j, (y j - fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ))) : Fin (n + 1) → ι → ℝ) i))) *
      K (fun i => (1 / ((n + 1 : ℕ) : ℝ)) • S + (Fin.snoc (fun j => y j - fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ))
        (T - ∑ j, (y j - fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ))) : Fin (n + 1) → ι → ℝ) i -
        (1 / ((n + 1 : ℕ) : ℝ)) • ∑ l, (Fin.snoc (fun j => y j - fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ))
        (T - ∑ j, (y j - fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ))) : Fin (n + 1) → ι → ℝ) l) =
      ENNReal.ofReal (Real.exp (ipS σ S (fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ)) -
          ((n + 1 : ℕ) : ℝ) * nsq σ (fun k => (S k - T k) / ((n + 1 : ℕ) : ℝ)) / 2)) *
        ((∏ j, ENNReal.ofReal (Discrete.Nd σ (y j))) * ENNReal.ofReal (Discrete.Nd σ (S - ∑ j, y j)) * K (yhat y S)) := by
  set h : ℝ := ((n + 1 : ℕ) : ℝ) with hhd
  have hh : (0 : ℝ) < h := by rw [hhd]; positivity
  set d : ι → ℝ := fun k => (S k - T k) / h with hdd
  set x : Fin (n + 1) → ι → ℝ := Fin.snoc (fun j => y j - d) (T - ∑ j, (y j - d)) with hxdef
  have hd : ∀ k, h * d k = S k - T k := by intro k; simp only [hdd]; field_simp
  have hh1 : h = (n : ℝ) + 1 := by rw [hhd]; push_cast; ring
  have hsum : ∑ l, x l = T := by
    rw [hxdef, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    abel
  have hxd : ∀ i, x i = yhat y S i - d := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · funext k
      simp only [hxdef, yhat, Fin.snoc_last, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      have := hd k
      rw [hh1] at this
      linarith
    · simp only [hxdef, yhat, Fin.snoc_castSucc]
  have harg : (fun i => (1 / h) • S + x i - (1 / h) • ∑ l, x l) = yhat y S := by
    rw [hsum]; funext i k
    have := congrFun (hxd i) k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [this]
    have := hd k
    field_simp
    linarith
  rw [harg]
  have hprod : ∏ i, ENNReal.ofReal (Discrete.Nd σ (x i)) = ENNReal.ofReal (Real.exp (ipS σ S d - h * nsq σ d / 2)) *
      ((∏ j, ENNReal.ofReal (Discrete.Nd σ (y j))) * ENNReal.ofReal (Discrete.Nd σ (S - ∑ j, y j))) := by
    rw [← prod_yhat (fun z => ENNReal.ofReal (Discrete.Nd σ z)),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Nd_nonneg hσ _),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Nd_nonneg hσ _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Finset.prod_congr rfl fun i _ => congrArg (Discrete.Nd σ) (hxd i), prod_Nd_sub σ d (yhat y S), sum_yhat]
    rw [mul_comm, hh1]
    push_cast
    ring_nf
  rw [hprod]
  ring

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_Nd (σ : ι → ℝ) : Measurable fun x : ι → ℝ => ENNReal.ofReal (Discrete.Nd σ x) := by
  refine ENNReal.measurable_ofReal.comp ?_
  unfold Discrete.Nd rho nsq
  fun_prop

theorem cond_id {n : ℕ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (K : (Fin (n + 1) → ι → ℝ) → ℝ≥0∞)
    (hK : Measurable K) (S : ι → ℝ) :
    ∫⁻ y : Fin n → ι → ℝ, (∏ j, ENNReal.ofReal (Discrete.Nd σ (y j))) * ENNReal.ofReal (Discrete.Nd σ (S - ∑ j, y j)) *
        K (yhat y S) =
      ENNReal.ofReal (Discrete.Nd (fun k => √((n + 1 : ℕ) : ℝ) * σ k) S) *
        ∫⁻ x : Fin (n + 1) → ι → ℝ, (∏ i, ENNReal.ofReal (Discrete.Nd σ (x i))) *
          K (fun i => (1 / ((n + 1 : ℕ) : ℝ)) • S + x i - (1 / ((n + 1 : ℕ) : ℝ)) • ∑ l, x l) := by
  set h : ℝ := ((n + 1 : ℕ) : ℝ) with hhd
  have hh : (0 : ℝ) < h := by rw [hhd]; positivity
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ι → ℝ) (Fin.last n)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure (ι → ℝ))) (Fin.last n)
  have he : ∀ (a : ι → ℝ) (p : Fin n → ι → ℝ), e.symm (a, p) = Fin.snoc p a := by
    intro a p
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last]
    rfl
  set F : (Fin (n + 1) → ι → ℝ) → ℝ≥0∞ := fun x =>
    (∏ i, ENNReal.ofReal (Discrete.Nd σ (x i))) * K (fun i => (1 / h) • S + x i - (1 / h) • ∑ l, x l) with hFd
  have hF : Measurable F := by
    refine (Finset.measurable_prod _ fun i _ => (measurable_Nd σ).comp (measurable_pi_apply i)).mul
      (hK.comp ?_)
    exact Measurable.of_eval fun i => (measurable_const.add (measurable_pi_apply i)).sub
      ((Finset.measurable_sum _ fun l _ => measurable_pi_apply l).const_smul (1 / h))
  set L : (Fin n → ι → ℝ) → ℝ≥0∞ := fun y =>
    (∏ j, ENNReal.ofReal (Discrete.Nd σ (y j))) * ENNReal.ofReal (Discrete.Nd σ (S - ∑ j, y j)) * K (yhat y S) with hLd
  have hyhat : Measurable fun y : Fin n → ι → ℝ => yhat y S := by
    have : (fun y : Fin n → ι → ℝ => yhat y S) = fun y => e.symm (S - ∑ j, y j, y) := by
      funext y; rw [he]; rfl
    rw [this]
    exact e.symm.measurable.comp ((measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      measurable_pi_apply j)).prodMk measurable_id)
  have hL : Measurable L := by
    refine ((Finset.measurable_prod _ fun j _ => (measurable_Nd σ).comp (measurable_pi_apply j)).mul
      ((measurable_Nd σ).comp (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
        measurable_pi_apply j)))).mul (hK.comp hyhat)
  set G : (Fin n → ι → ℝ) → (ι → ℝ) → ℝ≥0∞ := fun p T => F (e.symm (T - ∑ j, p j, p)) with hGd
  have hG : Measurable (Function.uncurry G) := by
    refine hF.comp (e.symm.measurable.comp ?_)
    exact (measurable_snd.sub (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).comp measurable_fst)).prodMk measurable_fst
  have s12 : ∫⁻ x, F x = ∫⁻ p, ∫⁻ T, G p T := by
    have key : ∫⁻ x, F x = ∫⁻ q, F (e.symm q) ∂(volume.prod volume) := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]; simp
    rw [key, lintegral_prod_symm (fun q => F (e.symm q)) (hF.comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun p => ?_
    exact (lintegral_sub_right_eq_self (fun a => F (e.symm (a, p))) (∑ j, p j)).symm
  have s3 : ∫⁻ p, ∫⁻ T, G p T = ∫⁻ T, ∫⁻ p, G p T :=
    lintegral_lintegral_swap hG.aemeasurable
  have s45 : ∀ T : ι → ℝ, ∫⁻ p, G p T =
      ENNReal.ofReal (Real.exp (ipS σ S (fun k => (S k - T k) / h) - h * nsq σ (fun k => (S k - T k) / h) / 2)) *
        ∫⁻ y, L y := by
    intro T
    rw [← lintegral_sub_right_eq_self (fun p => G p T) (fun _ => fun k => (S k - T k) / h),
      ← lintegral_const_mul _ hL]
    refine lintegral_congr fun y => ?_
    have key := subst_pt hσ K S T y
    simp only [hGd, hFd, hLd, he]
    exact key
  rw [s12, s3]
  simp_rw [s45]
  have hE : Measurable fun T : ι → ℝ => ENNReal.ofReal (Real.exp (ipS σ S (fun k => (S k - T k) / h) -
      h * nsq σ (fun k => (S k - T k) / h) / 2)) :=
    ENNReal.measurable_ofReal.comp (by unfold ipS nsq; fun_prop)
  rw [lintegral_mul_const _ hE, lintegral_T hσ hh S,
    ← mul_assoc, ← ENNReal.ofReal_mul (Nd_posS (fun k => mul_pos (Real.sqrt_pos.2 hh) (hσ k)) S).le,
    mul_one_div_cancel (Nd_posS (fun k => mul_pos (Real.sqrt_pos.2 hh) (hσ k)) S).ne', ENNReal.ofReal_one, one_mul]

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Nd_eq_phi {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) (x : ι → ℝ) : Discrete.Nd σ x = Gauss.phi σ (x - 0) := by
  rw [Nd_exp, sub_zero]
  unfold Gauss.phi Gauss.phi1 Gauss.rho nsq
  rw [show -(∑ i, (x i / σ i) ^ 2) / 2 = ∑ i, -((x i / σ i) ^ 2 / 2) by
    rw [neg_div, Finset.sum_div, Finset.sum_neg_distrib]]
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have := hσ k
  have e : -((x k / σ k) ^ 2 / 2) = -x k ^ 2 / (2 * σ k ^ 2) := by field_simp
  rw [e, div_eq_inv_mul]
  ring

theorem integrable_Nd {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) : Integrable (Discrete.Nd σ) volume := by
  refine ⟨?_, ?_⟩
  · exact (by unfold Discrete.Nd rho nsq; fun_prop : Measurable (Discrete.Nd σ)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (Nd_nonneg hσ)), lintegral_Nd hσ]
    exact ENNReal.one_lt_top

theorem withDensity_Nd {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) :
    volume.withDensity (fun x => ENNReal.ofReal (Discrete.Nd σ x)) = (Hermite.γ ι).map (fun z k => σ k * z k) := by
  have h1 : volume.withDensity (fun x => ENNReal.ofReal (Discrete.Nd σ x)) = Gauss.Gd 0 σ := by
    rw [Gauss.Gd_eq_withDensity 0 hσ]
    simp_rw [Nd_eq_phi hσ]
  rw [h1, Hermite.γ, Measure.pi_map_pi (fun k => by fun_prop)]
  unfold Gauss.Gd
  congr 1; funext k
  rw [show γ1 = gaussianReal 0 1 from rfl, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp [Gauss.sq0]; rfl

theorem lintegral_rescale {m : ℕ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {G : (Fin m → ι → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x : Fin m → ι → ℝ, (∏ i, ENNReal.ofReal (Discrete.Nd σ (x i))) * G x =
      ∫⁻ z, G (fun i k => σ k * z i k) ∂(Measure.pi fun _ : Fin m => Hermite.γ ι) := by
  have hprod : Measurable fun x : Fin m → ι → ℝ => ENNReal.ofReal (∏ i, Discrete.Nd σ (x i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (by unfold Discrete.Nd rho nsq; fun_prop : Measurable (Discrete.Nd σ)).comp (measurable_pi_apply i))
  have e1 : ∫⁻ x : Fin m → ι → ℝ, (∏ i, ENNReal.ofReal (Discrete.Nd σ (x i))) * G x =
      ∫⁻ x, G x ∂((volume : Measure (Fin m → ι → ℝ)).withDensity fun x => ENNReal.ofReal (∏ i, Discrete.Nd σ (x i))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hprod hG]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => Nd_nonneg hσ _]
  have e2 : (volume : Measure (Fin m → ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, Discrete.Nd σ (x i))) =
      (Measure.pi fun _ : Fin m => Hermite.γ ι).map (fun z i k => σ k * z i k) := by
    rw [show (volume : Measure (Fin m → ι → ℝ)) = Measure.pi fun _ => volume from rfl,
      ← Gauss.pi_withDensity_ofReal (fun _ : Fin m => (volume : Measure (ι → ℝ))) (fun _ => Discrete.Nd σ)
        (fun _ => Nd_nonneg hσ) (fun _ => integrable_Nd hσ)]
    have : ∀ _ : Fin m, IsProbabilityMeasure ((Hermite.γ ι).map (fun w k => σ k * w k)) := fun _ =>
      (Measure.isProbabilityMeasure_map_iff
        (by fun_prop : Measurable fun w : ι → ℝ => fun k => σ k * w k).aemeasurable).2 inferInstance
    have e3 : (Measure.pi fun _ : Fin m => Hermite.γ ι).map (fun z i k => σ k * z i k) =
        Measure.pi fun _ : Fin m => (Hermite.γ ι).map (fun w k => σ k * w k) :=
      Measure.pi_map_pi (μ := fun _ : Fin m => Hermite.γ ι) (f := fun _ w k => σ k * w k)
        (fun i => (by fun_prop : Measurable fun w : ι → ℝ => fun k => σ k * w k).aemeasurable)
    rw [e3]
    congr 1; funext i
    exact withDensity_Nd hσ
  rw [e1, e2, lintegral_map hG (by fun_prop)]

theorem lintegral_pi_prodS {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ ξ, ∏ i, f i (ξ i) ∂(Hermite.γ κ) = ∏ i, ∫⁻ t, f i t ∂γ1 := by
  have hX := iIndepFun_pi (μ := fun _ : κ => γ1) (X := fun i => f i) (fun i => (hf i).aemeasurable)
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (ω : κ → ℝ) => f i (ω i)) hX
    (fun i => (hf i).comp (measurable_pi_apply i))
  rw [Hermite.γ, h]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (measurePreserving_eval (fun _ : κ => γ1) i).lintegral_comp (hf i)

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def Hs (σ v : ι → ℝ) (B p : ℝ) (ψ : ℝ → ℝ) (y : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (Rf B p ψ (lin (aOf σ v B) (fun k => y k / σ k) + tS σ v B * ξ)) ∂γ1

theorem measurable_Rf (B p : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) : Measurable (Rf B p ψ) := by
  unfold Rf; fun_prop

theorem measurable_Hs (σ v : ι → ℝ) (B p : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) : Measurable (Hs σ v B p ψ) := by
  unfold Hs
  refine Measurable.lintegral_prod_right' (f := fun q : (ι → ℝ) × ℝ =>
    ENNReal.ofReal (Rf B p ψ (lin (aOf σ v B) (fun k => q.1 k / σ k) + tS σ v B * q.2))) ?_
  exact ENNReal.measurable_ofReal.comp ((measurable_Rf B p hψ).comp (by unfold lin; fun_prop))

theorem fS_Hs {σ v : ι → ℝ} {B p : ℝ} (hσ : ∀ k, 0 < σ k) (hB : 0 < B) (hb : nsq σ v < B ^ 2) (hp : 0 < p)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : ∀ x, 0 ≤ ψ x) (x : ι → ℝ) :
    fS σ v B (fun θ => ENNReal.ofReal (ψ θ)) x =
      ENNReal.ofReal p * ENNReal.ofReal (Discrete.Nd σ (x + v)) * Hs σ v B p ψ (x + v) :=
  fS_shift hσ hB hb hp hψm hψ x

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lin_point {n : ℕ} (σ : ι → ℝ) (hσ : ∀ k, 0 < σ k) (a : ι → ℝ) (S : ι → ℝ) (z : Fin (n + 1) → ι → ℝ)
    (i : Fin (n + 1)) :
    lin a (fun k => ((1 / ((n + 1 : ℕ) : ℝ)) • S + (fun k => σ k * z i k) -
        (1 / ((n + 1 : ℕ) : ℝ)) • ∑ l, fun k => σ k * z l k) k / σ k) =
      (∑ k, a k * (S k / (√((n + 1 : ℕ) : ℝ) * σ k))) / √((Fintype.card (Fin (n + 1)) : ℕ) : ℝ) +
        ∑ k, a k * (z i k - (∑ j, z j k) / (Fintype.card (Fin (n + 1)) : ℕ)) := by
  have hh : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs := Real.mul_self_sqrt hh.le
  have hs0 : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  simp only [Fintype.card_fin]
  unfold lin
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hσ k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [← Finset.mul_sum]
  field_simp
  rw [Real.sq_sqrt hh.le]
  ring

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prod_yhat' {n : ℕ} (g : Fin (n + 1) → (ι → ℝ) → ℝ≥0∞) (y : Fin n → ι → ℝ) (S : ι → ℝ) :
    ∏ i, g i (yhat y S i) = (∏ j, g j.castSucc (y j)) * g (Fin.last n) (S - ∑ j, y j) := by
  unfold yhat
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem measurable_yhat {n : ℕ} (S : ι → ℝ) : Measurable fun y : Fin n → ι → ℝ => yhat y S := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ι → ℝ) (Fin.last n)
  have he : ∀ (a : ι → ℝ) (p : Fin n → ι → ℝ), e.symm (a, p) = Fin.snoc p a := by
    intro a p
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last]
    rfl
  have : (fun y : Fin n → ι → ℝ => yhat y S) = fun y => e.symm (S - ∑ j, y j, y) := by
    funext y; rw [he]; rfl
  rw [this]
  exact e.symm.measurable.comp ((measurable_const.sub (Finset.measurable_sum _ fun j _ =>
    measurable_pi_apply j)).prodMk measurable_id)

theorem con_shift {n : ℕ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {B p : ℝ} (hB : 0 < B) (hp : 0 < p)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : ∀ x, 0 ≤ ψ x) (v : Fin (n + 1) → ι → ℝ)
    (hv : ∀ i, nsq σ (v i) < B ^ 2) (c : ι → ℝ) :
    Con n (fun j => fS σ (v j.castSucc) B (fun θ => ENNReal.ofReal (ψ θ)))
        (fS σ (v (Fin.last n)) B (fun θ => ENNReal.ofReal (ψ θ))) c =
      ENNReal.ofReal p ^ (n + 1) * ∫⁻ y : Fin n → ι → ℝ, (∏ j, ENNReal.ofReal (Discrete.Nd σ (y j))) *
        ENNReal.ofReal (Discrete.Nd σ ((c + ∑ i, v i) - ∑ j, y j)) *
          (fun w => ∏ i, Hs σ (v i) B p ψ (w i)) (yhat y (c + ∑ i, v i)) := by
  unfold Con
  set V : Fin n → ι → ℝ := fun j => v j.castSucc
  rw [← lintegral_sub_right_eq_self _ V]
  have hm : Measurable fun y : Fin n → ι → ℝ => (∏ j, ENNReal.ofReal (Discrete.Nd σ (y j))) *
      ENNReal.ofReal (Discrete.Nd σ ((c + ∑ i, v i) - ∑ j, y j)) *
        (fun w => ∏ i, Hs σ (v i) B p ψ (w i)) (yhat y (c + ∑ i, v i)) := by
    exact ((Finset.measurable_prod _ fun j _ => (measurable_Nd σ).comp (measurable_pi_apply j)).mul
      ((measurable_Nd σ).comp (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
        measurable_pi_apply j)))).mul ((Finset.measurable_prod _ fun i _ =>
          (measurable_Hs σ (v i) B p hψm).comp (measurable_pi_apply i)).comp (measurable_yhat _))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_congr fun y => ?_
  simp only [fS_Hs hσ hB (hv _) hp hψm hψ]
  have e1 : ∀ j, (y - V) j + v j.castSucc = y j := fun j => by simp [V]
  have e2 : c - ∑ j, (y - V) j + v (Fin.last n) = (c + ∑ i, v i) - ∑ j, y j := by
    rw [Fin.sum_univ_castSucc]; simp only [Pi.sub_apply, V, Finset.sum_sub_distrib]; abel
  simp only [e1, e2, prod_yhat' (fun i => Hs σ (v i) B p ψ), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_uOf {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → ι → ℝ) (Y : ι → ℝ) :
    Measurable fun q : (κ → ι → ℝ) × (κ → ℝ) => uOf a Y q.1 q.2 := by
  unfold uOf
  refine Measurable.of_eval fun i => ?_
  fun_prop

theorem measurable_prodE {κ : Type} [Fintype κ] {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (prodE (κ := κ) f) := by
  unfold prodE
  exact Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (hf.comp (measurable_pi_apply i))

theorem K_Fg {n : ℕ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {B p : ℝ} (hB : 0 < B) {ψ : ℝ → ℝ}
    (hψm : Measurable ψ) (v : Fin (n + 1) → ι → ℝ) (hv : ∀ i, nsq σ (v i) < B ^ 2) (S : ι → ℝ) :
    ∫⁻ z, (fun w => ∏ i, Hs σ (v i) B p ψ (w i))
        (fun i => (1 / ((n + 1 : ℕ) : ℝ)) • S + (fun k => σ k * z i k) -
          (1 / ((n + 1 : ℕ) : ℝ)) • ∑ l, fun k => σ k * z l k) ∂(Measure.pi fun _ : Fin (n + 1) => Hermite.γ ι) =
      Fg (fun i => aOf σ (v i) B) (prodE (Rf B p ψ)) (fun k => S k / (√((n + 1 : ℕ) : ℝ) * σ k)) := by
  set a : Fin (n + 1) → ι → ℝ := fun i => aOf σ (v i) B
  set Y : ι → ℝ := fun k => S k / (√((n + 1 : ℕ) : ℝ) * σ k)
  unfold Fg cpl
  rw [lintegral_prod (fun q => prodE (Rf B p ψ) (uOf a Y q.1 q.2))
    ((measurable_prodE (measurable_Rf B p hψm)).comp (measurable_uOf a Y)).aemeasurable]
  refine lintegral_congr fun z => ?_
  have hf : ∀ i : Fin (n + 1), Measurable fun t => ENNReal.ofReal (Rf B p ψ
      ((∑ k, a i k * Y k) / √(Fintype.card (Fin (n + 1)) : ℝ) +
        ∑ k, a i k * (z i k - (∑ j, z j k) / Fintype.card (Fin (n + 1))) + √(1 - ∑ k, a i k ^ 2) * t)) :=
    fun i => ENNReal.measurable_ofReal.comp ((measurable_Rf B p hψm).comp (by fun_prop))
  have e := lintegral_pi_prodS _ hf
  simp only [prodE]
  rw [show (fun ξ : Fin (n + 1) → ℝ => ∏ i, ENNReal.ofReal (Rf B p ψ (uOf a Y z ξ i))) =
    fun ξ => ∏ i, ENNReal.ofReal (Rf B p ψ ((∑ k, a i k * Y k) / √(Fintype.card (Fin (n + 1)) : ℝ) +
        ∑ k, a i k * (z i k - (∑ j, z j k) / Fintype.card (Fin (n + 1))) + √(1 - ∑ k, a i k ^ 2) * ξ i)) from rfl, e]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Hs
  have hl := lin_point σ hσ (a i) S z i
  simp only [Fintype.card_fin] at hl ⊢
  rw [hl, tS_eq_sqrt hB (hv i)]

end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem con_eq {n : ℕ} {σ : ι → ℝ} (hσ : ∀ k, 0 < σ k) {B p : ℝ} (hB : 0 < B) (hp : 0 < p)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ : ∀ x, 0 ≤ ψ x) (v : Fin (n + 1) → ι → ℝ)
    (hv : ∀ i, nsq σ (v i) < B ^ 2) (c : ι → ℝ) :
    Con n (fun j => fS σ (v j.castSucc) B (fun θ => ENNReal.ofReal (ψ θ)))
        (fS σ (v (Fin.last n)) B (fun θ => ENNReal.ofReal (ψ θ))) c =
      ENNReal.ofReal p ^ (n + 1) *
        (ENNReal.ofReal (Discrete.Nd (fun k => √((n + 1 : ℕ) : ℝ) * σ k) (c + ∑ i, v i)) *
          Fg (fun i => aOf σ (v i) B) (prodE (Rf B p ψ))
            (fun k => (c + ∑ i, v i) k / (√((n + 1 : ℕ) : ℝ) * σ k))) := by
  set S := c + ∑ i, v i
  set K : (Fin (n + 1) → ι → ℝ) → ℝ≥0∞ := fun w => ∏ i, Hs σ (v i) B p ψ (w i) with hKd
  have hK : Measurable K :=
    Finset.measurable_prod _ fun i _ => (measurable_Hs σ (v i) B p hψm).comp (measurable_pi_apply i)
  rw [con_shift hσ hB hp hψm hψ v hv c, cond_id hσ K hK S]
  congr 2
  have hG : Measurable fun x : Fin (n + 1) → ι → ℝ =>
      K (fun i => (1 / ((n + 1 : ℕ) : ℝ)) • S + x i - (1 / ((n + 1 : ℕ) : ℝ)) • ∑ l, x l) :=
    hK.comp (by fun_prop)
  rw [lintegral_rescale hσ hG]
  exact K_Fg hσ hB hψm v hv S

end
end MomentMatching.Proof
