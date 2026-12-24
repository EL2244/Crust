import Glaze.Game.Proof.Premises.Masses
import Glaze.Game.Proof.Premises.Extra
import Glaze.Game.Proof.Premises.Weighted
import JointTest.Proof.Steering
/-! # A pass is a rejection step -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal
open Matrix
open scoped RealInnerProductSpace

theorem normal_shift {d m : ℕ} (P : Glaze.Party d m) (h : P.cov.PosDef) (y : Fin d → ℝ) :
    JointTest.normal P.cov (fun i => y i + P.shift i) = JointTest.normal P.cov y * exp (P.trueScore (WithLp.toLp 2 y)) := by
  have sym : (P.cov⁻¹).IsSymm := by rw [IsSymm, transpose_nonsing_inv, symm_of h]
  have a : Lattice.form P.cov⁻¹ (fun i => y i + P.shift i) =
      Lattice.form P.cov⁻¹ y + 2 * (y ⬝ᵥ P.cov⁻¹ *ᵥ P.shift.ofLp) + Lattice.form P.cov⁻¹ P.shift.ofLp := by
    show Lattice.form P.cov⁻¹ (y + P.shift.ofLp) = _
    simp only [Lattice.form, mulVec_add, add_dotProduct, dotProduct_add, Lattice.dot_symm sym P.shift.ofLp y]; ring
  have b : ⟪WithLp.toLp 2 y, Matrix.toEuclideanLin P.cov⁻¹ P.shift⟫ = y ⬝ᵥ P.cov⁻¹ *ᵥ P.shift.ofLp := by
    simp [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]
  have c : P.shiftSq = Lattice.form P.cov⁻¹ P.shift.ofLp := by
    simp [Glaze.Party.shiftSq, PiLp.inner_apply, Lattice.form, dotProduct, Matrix.toLpLin_apply, mul_comm]
  rw [JointTest.normal, JointTest.normal, a, Glaze.Party.trueScore, b, c, div_mul_eq_mul_div, ← exp_add]
  congr 2; ring

variable {ι : Type} [Fintype ι] {A : Mat} {B : ℝ} {σ : ℝ × ℝ} {P : ι → Glaze.Party (11 * 256) 256}
theorem images_image (A : Mat) (y : Coef) : (images A).image y = image A (parts y) := rfl
attribute [local irreducible] images
/-- The number of images that a signer keeps. -/
def kept (A : Mat) : ℝ := #(images A).good
theorem size_pos' (A : Mat) : 0 < kept A := by
  have := (good_nonempty A).card_pos
  unfold kept; generalize (images A).good = G at *; exact_mod_cast this
theorem uniform_mem {α : Type} {G : Finset α} (some : G.Nonempty) {t : α} (h : t ∈ G) :
    PMF.uniformOfFinset G some t = .ofReal (#G : ℝ)⁻¹ := by
  rw [PMF.uniformOfFinset_apply, if_pos h, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 some.card_pos), ENNReal.ofReal_natCast]
theorem inside_good (A : Mat) {t : Common.Vec 6 Fq} (h : Inside t) : inside t = .ofReal (kept A)⁻¹ :=
  (congrArg (fun p : PMF _ => p t) (inside_eq A (good_nonempty A))).trans (uniform_mem _ ((mem_good A t).2 h))
theorem massOf_zero {Q : Glaze.Party (11 * 256) 256} (h : Honest (images A) (2⁻¹ ^ 110) Q) (μ) {y : Coef}
    (hy : ¬ Inside (image A (parts y))) (n : ℤ) : massOf A Q μ y n = 0 := by
  have z (g) := nonceLaw_zero h.2.1 h.2.2 (by norm_num) g (y := y) fun c => hy (images_image A y ▸ (mem_good A _).1 c)
  simp only [massOf, z, zero_mul, lintegral_zero]
theorem measurable_mass {Q : Glaze.Party (11 * 256) 256} (h : Honest (images A) (2⁻¹ ^ 110) Q) (y : Coef) (n : ℤ) :
    Measurable fun g => nonceLaw (images A) Q g y * dithered (Q.padded g) n :=
  (measurable_nonceLaw h.2.1 h.2.2 (by norm_num) y).mul ((measurable_dithered n).comp (Glaze.Proof.measurable_padded Q))
instance : IsFiniteMeasure (chiLaw 257) := haveI := chiLaw_prob (show 0 < 257 by norm_num); inferInstance
instance : IsFiniteMeasure inner := by unfold inner; infer_instance
instance : IsFiniteMeasure extra := ⟨by rw [extra_univ]; exact ENNReal.pow_lt_top (by simp)⟩
theorem massOf_le {Q : Glaze.Party (11 * 256) 256} {ν ν' : Measure ℝ} [SFinite ν] [SFinite ν'] {k : ℝ≥0∞} (l : ν ≤ k • ν')
    (y : Coef) (n : ℤ) : massOf A Q (spherical ν) y n ≤ k * massOf A Q (spherical ν') y n :=
  (lintegral_mono' (spherical_le l) le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul]; rfl)
theorem massOf_shells (Q : Glaze.Party (11 * 256) 256) (y : Coef) (n : ℤ) : massOf A Q (spherical shells) y n ≤
    massOf A Q (spherical (chiLaw 257)) y n + massOf A Q (spherical extra) y n := by
  rw [shells_eq, spherical_add, massOf, lintegral_add_measure]
  exact add_le_add_left ((massOf_le (k := 1) (by rw [one_smul]; exact inner_le) y n).trans_eq (one_mul _)) _

/-- The masses on the cosets of `w` alone. -/
def onImages (A : Mat) (w : ι → Common.Vec 6 Fq) (f : (ι → Coef) → ℝ≥0∞) (y : ι → Coef) : ℝ≥0∞ :=
  if ∀ i, image A (parts (y i)) = w i then f y else 0
theorem tsum_onImages (w : ι → Common.Vec 6 Fq) (f : ι → Coef → ℤ → ℝ≥0∞) {g : ι → ℤ → ℝ≥0∞} {c : ι → ℝ≥0∞}
    (h : ∀ i n, (∑' y, if image A (parts y) = w i then f i y n else 0) ≤ c i * g i n) (I : Set ℤ) (v : ℤ) :
    ∑' y, onImages A w (fun y => terms I (sumMass fun i => f i (y i)) v) y ≤ (∏ i, c i) * terms I (sumMass g) v := by
  have e (y : ι → Coef) : onImages A w (fun y => terms I (sumMass fun i => f i (y i)) v) y =
      terms I (sumMass fun i n => if image A (parts (y i)) = w i then f i (y i) n else 0) v := by
    unfold onImages; split_ifs with a
    · simp only [a, if_true]
    · obtain ⟨i, hi⟩ := not_forall.1 a
      have : (sumMass fun i n => if image A (parts (y i)) = w i then f i (y i) n else 0) = fun n => 0 * 0 := by
        funext v; simp only [sumMass, mul_zero, ENNReal.tsum_eq_zero, ite_eq_right_iff]
        exact fun n _ => prod_eq_zero (mem_univ i) (if_neg hi)
      rw [this, terms_mul, zero_mul]
  simp only [e]
  rw [← terms_tsum]
  refine terms_le (fun n => ?_) v
  rw [tsum_sumMass (fun i y n => if image A (parts y) = w i then f i y n else 0)]
  exact sumMass_le h n

theorem es_le : Numbers.es ≤ 1 + 2⁻¹ ^ 108 := by
  unfold Numbers.es smoothFactor; rw [div_le_iff₀ (by norm_num)]; norm_num
theorem pow_le_small {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 2⁻¹ ^ 60) {n : ℕ} (hn : n ≤ 128) : (1 + a) ^ n ≤ 1 + 1.001 * n * a := by
  have n' : (n : ℝ) ≤ 128 := by exact_mod_cast hn
  have s : n * a ≤ 1 / 10 ^ 4 := (mul_le_mul n' h h0 (by norm_num)).trans (by norm_num)
  have p : 0 ≤ n * a := by positivity
  refine ((pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) n).trans_eq (exp_nat_mul a n).symm).trans ?_
  have := Glaze.Proof.exp_le_quadratic (t := n * a) (by rw [abs_of_nonneg p]; linarith)
  nlinarith

/-- The uncut masses are the weights of `𝒬` times the comb. -/
theorem uncut_near [Nonempty ι] (s : ∀ i, Signer A B σ (P i)) (h : Fintype.card ι ≤ 128) (w : ι → Common.Vec 6 Fq)
    (good : ∀ i, Inside (w i)) (v : ℤ) : ∃ K : ℝ,
    0.9999 * (kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) ≤ K ∧ ∀ y, ∃ e, |e| ≤ 2 ^ (-40.5 : ℝ) ∧
      Within (.ofReal (1 + 2⁻¹ ^ 80)) (onImages A w (fun y => terms Set.univ (sumMass fun i =>
        massOf A (P i) (spherical (chiLaw 257)) (y i)) v) y)
        (.ofReal (K * (1 + e)) * indep (fun i => onCoset (images A) (P i) (w i)) y) := by
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  choose N N1 N2 N3 using fun i => (Proof.cosetMass _ _ _ (images A) _ (P i) η1 (s i).honest).2 (w i)
  have sh : 0 < (images A).share := (s (Classical.arbitrary ι)).honest.2.2.1
  have G := size_pos' A
  have N0 (i) : 0 < N i := lt_of_lt_of_le (by have := sub_pos.2 η1; positivity) (N1 i)
  have u0 : 0 < unit := by unfold unit; have := log_pos one_lt_two; positivity
  have C0 : 0.99999 ≤ level combTable := by linarith [(abs_le.1 combFigures'.2.2.1).1]
  refine ⟨unit * level combTable * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * ∏ i, (N i / ((images A).share * kept A)),
    ?_, fun y => ?_⟩
  · have a : ((1 - 2⁻¹ ^ 110) * (kept A)⁻¹) ^ Fintype.card ι ≤ ∏ i, (N i / ((images A).share * kept A)) := by
      rw [← card_univ, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => by have := sub_pos.2 η1; positivity) fun i _ => ?_
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (N1 i); field_simp
    have b : 0.99999 ≤ (1 - 2⁻¹ ^ 110 : ℝ) ^ Fintype.card ι := by
      have := one_add_mul_le_pow (a := -(2⁻¹ ^ 110 : ℝ)) (by norm_num) (Fintype.card ι)
      have n' : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
      rw [← sub_eq_add_neg] at this
      refine le_trans ?_ this
      have : (Fintype.card ι : ℝ) * 2⁻¹ ^ 110 ≤ 128 * 2⁻¹ ^ 110 := by gcongr
      norm_num at this ⊢; linarith
    have c : exp (-(v * unit)) ≤ exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) :=
      exp_le_exp.2 (by have : 0 ≤ Fintype.card ι * unit ^ 2 / 24 := by positivity
                       linarith)
    rw [mul_pow] at a
    calc 0.9999 * (kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit)))
        ≤ unit * 0.99999 * exp (-(v * unit)) * (0.99999 * (kept A)⁻¹ ^ Fintype.card ι) := by
          have : 0 ≤ (kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) := by positivity
          nlinarith
      _ ≤ _ := by gcongr; exact le_trans (by gcongr) a
  unfold onImages
  rw [indep_apply]
  split_ifs with on
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 on
    refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
    rw [prod_eq_zero (f := fun i => onCoset (images A) (P i) (w i) (y i)) (mem_univ i) ((N3 i _).trans (if_neg (by rwa [images_image]))), mul_zero]
    exact ⟨zero_le, zero_le⟩
  let θ (i : ι) : ℝ := (P i).trueScore (WithLp.toLp 2 fun j => y i j)
  let a (i : ι) : ℝ := JointTest.normal (P i).cov (fun j => y i j) / ((images A).share * kept A)
  have a0 (i) : 0 ≤ a i := div_nonneg (normal_nonneg _ _) (by positivity)
  let f (i : ι) (n : ℤ) := ∫⁻ t, dithered (θ i + t) n ∂gaussianReal (-(P i).gap / 2) (P i).gap.toNNReal
  obtain ⟨e, he, c⟩ := comb_sum (f := f) θ (fun i => (P i).gap) (fun i => (s i).gap) (fun i n => Within.refl _) v
  refine ⟨e, he, ?_⟩
  have m (i n) : Within (.ofReal (1 + 2⁻¹ ^ 108)) (massOf A (P i) (spherical (chiLaw 257)) (y i) n) (.ofReal (a i) * f i n) := by
    obtain ⟨l, u⟩ := (Proof.paddedNonce _ _ _ (images A) _ (P i) η1 (s i).honest).2.2 (fun t => dithered t n) (measurable_dithered n) (y i)
      ((mem_good A _).2 (by rw [images_image, on]; exact good i))
    rw [massOf, spherical_chi]
    refine ⟨u.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _), le_trans ?_ (mul_le_mul_right l _)⟩
    · rw [inv_le_comm₀ (by norm_num) (by norm_num)]; norm_num
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by norm_num))
  have t1 : Within (.ofReal (1 + 2⁻¹ ^ 108) ^ Fintype.card ι)
      (terms Set.univ (sumMass fun i => massOf A (P i) (spherical (chiLaw 257)) (y i)) v)
      ((∏ i, .ofReal (a i)) * terms Set.univ (sumMass f) v) := by
    rw [← terms_mul]
    simp only [← sumMass_mul]
    exact ⟨terms_le (fun n => (Within.sumMass m n).1) v, terms_le (fun n => (Within.sumMass m n).2) v⟩
  have e1 : 0 ≤ 1 + e := by
    have := eps_le; have := (abs_le.1 he).1; norm_num at *; linarith
  have same : (∏ i, ENNReal.ofReal (a i)) * .ofReal (unit * level combTable *
      exp (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e)) = .ofReal (unit * level combTable *
        exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (∏ i, (N i / ((images A).share * kept A))) * (1 + e)) *
        ∏ i, onCoset (images A) (P i) (w i) (y i) := by
    have q (i) : onCoset (images A) (P i) (w i) (y i) = .ofReal (JointTest.normal (P i).cov (fun j => y i j) * exp (θ i) / N i) := by
      rw [N3, if_pos (by rw [images_image, on]), normal_shift _ (s i).honest.1.1]
    have p1 : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => a0 i
    have p2 : 0 ≤ ∏ i, (N i / ((images A).share * kept A)) := prod_nonneg fun i _ => by have := N0 i; positivity
    simp only [q]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => a0 i, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by
      have := N0 i; have := normal_nonneg (P i).cov fun j => y i j; positivity, ← ENNReal.ofReal_mul p1,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (∏ i, (N i / ((images A).share * kept A))) * ∏ i, (JointTest.normal (P i).cov (fun j => y i j) * exp (θ i) / N i) =
        (∏ i, a i) * exp (∑ i, θ i) := by
      rw [exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by have := N0 i; simp only [a]; field_simp
    rw [add_sub_assoc, exp_add]
    linear_combination (-(unit * level combTable * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e))) * this
  rw [← same]
  refine (t1.trans ((Within.refl _).mul c)).mono ?_
  have k : (1 + 2⁻¹ ^ 200 : ℝ≥0∞) = .ofReal (1 + 2⁻¹ ^ 200) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [one_mul, one_mul, ← mul_pow, k, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) (show _ ≤ 1 + (2⁻¹ : ℝ) ^ 100 by norm_num) _).trans
    ((pow_le_small (by positivity) (by norm_num) h).trans ?_))
  have n' : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
  have : 1.001 * (Fintype.card ι : ℝ) * 2⁻¹ ^ 100 ≤ 1.001 * 128 * 2⁻¹ ^ 100 := by gcongr
  norm_num at this ⊢; linarith

theorem tau_le : (2 : ℝ) ^ (-67.9 : ℝ) ≤ 2⁻¹ ^ 60 := Glaze.Proof.two_rpow_le 60 (by norm_num)
theorem tau_step : 1.001 * (2 : ℝ) ^ (-67.9 : ℝ) ≤ 2 ^ (-67.8 : ℝ) := by
  rw [show (-67.8 : ℝ) = 0.1 + -67.9 by norm_num, rpow_add two_pos]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [rpow_def_of_pos two_pos]
  have := add_one_le_exp (log 2 * 0.1); have := log_two_gt_d9; linarith

/-- **Lemma 5 (c)**, on coefficients. -/
theorem release_mass [Nonempty ι] (s : ∀ i, Signer A B σ (P i)) (hB : 0.088 ≤ B ∧ B ≤ 0.158) {m : ℕ} (hm : Fintype.card ι ≤ m)
    (m7 : m ≤ 128) {α : ℝ} (hα : 2 ≤ α ∧ α ≤ 2 ^ 28) : ∃ Ξ : (ι → Coef) → ℤ → ℝ≥0∞,
    (∀ (w : ι → Common.Vec 6 Fq) v, mean (indep fun i => onCoset (images A) (P i) (w i)) (Ξ · v ^ α) ≤
      .ofReal (exp (α * releasePrice α (2 ^ (-40.5 : ℝ)) m))) ∧
    ∀ y v, terms Set.univ (sumMass fun i => massOf A (P i) (spherical shells) (y i)) v ≤
      .ofReal Numbers.es ^ Fintype.card ι * (∏ i, inside (image A (parts (y i)))) *
        terms Set.univ (sumMass fun _ : ι => freeMass B (chiLaw 257)) v *
        (∏ i, onCoset (images A) (P i) (image A (parts (y i))) (y i)) * Ξ y v := by
  have h128 := hm.trans m7
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  set τ : ℝ := 2 ^ (-67.9 : ℝ) with hτ
  have τ0 : 0 ≤ τ := by positivity
  let u (y : ι → Coef) (i : ι) := massOf A (P i) (spherical (chiLaw 257)) (y i)
  let x (y : ι → Coef) (i : ι) := massOf A (P i) (spherical extra) (y i)
  have xu (y i n) : x y i n ≤ .ofReal τ * u y i n := massOf_le extra_le _ _
  have coset (ν : Measure ℝ) [SFinite ν] (i t n) : (∑' y, if image A (parts y) = t then massOf A (P i) (spherical ν) y n else 0) ≤
      (.ofReal Numbers.es * inside t) * freeMass B ν n := by
    rw [mul_assoc, ← (s i).len]; exact (massOf_coset (s i).honest ν t n).1
  have key (w : ι → Common.Vec 6 Fq) (v : ℤ) (good : ∀ i, Inside (w i)) : ∃ Ξ : (ι → Coef) → ℝ≥0∞,
      mean (indep fun i => onCoset (images A) (P i) (w i)) (Ξ · ^ α) ≤ .ofReal (exp (α * releasePrice α (2 ^ (-40.5 : ℝ)) m)) ∧
      ∀ y, onImages A w (fun y => terms Set.univ (sumMass fun i n => u y i n + x y i n) v) y ≤
        (∑' z, onImages A w (fun y => terms Set.univ (sumMass (u y)) v) z) * indep (fun i => onCoset (images A) (P i) (w i)) y * Ξ y := by
    obtain ⟨K, K1, K2⟩ := uncut_near s h128 w good v
    have G := size_pos' A
    have u0 : 0 < unit := by unfold unit; have := log_pos one_lt_two; positivity
    have pw : (1 + ENNReal.ofReal τ) ^ Fintype.card ι = .ofReal ((1 + τ) ^ Fintype.card ι) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one τ0, ENNReal.ofReal_one]
    have n' : (Fintype.card ι : ℝ) ≤ m := by exact_mod_cast hm
    have m' : (m : ℝ) ≤ 128 := by exact_mod_cast m7
    have small := pow_le_small τ0 tau_le h128
    refine weighted _ (X := fun y => (1 + .ofReal τ) ^ Fintype.card ι * ∑ i, onImages A w
      (fun y => terms Set.univ (sumMass (Function.update (u y) i (x y i))) v) y) (lt_of_lt_of_le (by positivity) K1) hα m7 K2
      (fun y => ?_) (fun y => ?_) ?_
    · unfold onImages; split_ifs
      · refine (terms_le (fun n => sumMass_le (c := fun _ => 1 + .ofReal τ) (g := u y) (fun i n => ?_) n) v).trans (mul_le_mul_left ?_ _)
        · rw [add_mul, one_mul]; exact add_le_add_right (xu y i n) _
        · rw [prod_const, card_univ, pw]
          refine ENNReal.ofReal_le_ofReal (small.trans ?_)
          have := tau_step
          calc 1 + 1.001 * Fintype.card ι * τ = 1 + Fintype.card ι * (1.001 * τ) := by ring
            _ ≤ _ := by gcongr
      · exact zero_le
    · unfold onImages; split_ifs
      · refine (terms_le (k := 1) (fun n => (sumMass_add_le (xu y) n).trans_eq (one_mul _).symm) v).trans_eq ?_
        rw [one_mul, terms_add, terms_mul]
        congr 2
        simp only [← tsum_fintype (L := .unconditional ι)]
        exact terms_tsum ..
      · exact zero_le
    · rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      have one (i : ι) : ∑' y, onImages A w (fun y => terms Set.univ (sumMass (Function.update (u y) i (x y i))) v) y ≤
          .ofReal ((Numbers.es * (kept A)⁻¹) ^ Fintype.card ι * (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit))))) := by
        have := tsum_onImages (A := A) w (fun j y => massOf A (P j) (spherical (if j = i then extra else chiLaw 257)) y)
          (g := Function.update (fun _ : ι => freeMass B (chiLaw 257)) i (freeMass B extra))
          (c := fun j => .ofReal Numbers.es * inside (w j)) (fun j n => by
            by_cases e : j = i
            · subst e; simp only [if_true, Function.update_self]; exact coset extra j _ n
            · simp only [if_neg e, Function.update_of_ne e]; exact coset _ j _ n) Set.univ v
        refine le_trans (le_of_eq (tsum_congr fun y => ?_)) (this.trans ?_)
        · congr 1; funext y; congr 2; funext j
          by_cases e : j = i
          · subst e; simp only [if_true, Function.update_self, x]
          · simp only [if_neg e, Function.update_of_ne e, u]
        · have e0 : 0 ≤ Numbers.es := by unfold Numbers.es smoothFactor; have := sub_pos.2 η1; positivity
          simp only [inside_good A (good _), ← ENNReal.ofReal_mul e0]
          rw [prod_const, card_univ, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (extra_terms h128 hB i v) _
      refine (mul_le_mul_right (sum_le_sum fun i _ => one i) _).trans ?_
      have e0 : 0 ≤ Numbers.es := by unfold Numbers.es smoothFactor; have := sub_pos.2 η1; positivity
      rw [sum_const, card_univ, nsmul_eq_mul, pw, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right K1 (by positivity)))
      have b1 : (1 + τ) ^ Fintype.card ι ≤ 1.001 := small.trans (by
        have : 1.001 * (Fintype.card ι : ℝ) * τ ≤ 1.001 * 128 * 2⁻¹ ^ 60 := by have := tau_le; gcongr; linarith
        norm_num at this ⊢; linarith)
      have b2 : Numbers.es ^ Fintype.card ι ≤ 1.001 := (pow_le_pow_left₀ e0 es_le _).trans
        ((pow_le_small (by positivity) (by norm_num) h128).trans (by
          have : 1.001 * (Fintype.card ι : ℝ) * 2⁻¹ ^ 108 ≤ 1.001 * 128 * 2⁻¹ ^ 108 := by gcongr; linarith
          norm_num at this ⊢; linarith))
      rw [mul_pow]
      calc _ ≤ 1.001 * (m * (1.001 * (kept A)⁻¹ ^ Fintype.card ι * (2.45 * 2⁻¹ ^ 77 * (unit * exp (-(v * unit)))))) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ (kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) * (m * 2⁻¹ ^ 77) := by positivity
          nlinarith
  choose Ξ Ξ1 Ξ2 using key
  refine ⟨fun y v => if g : ∀ i, Inside (image A (parts (y i))) then Ξ _ v g y else 0, fun w v => ?_, fun y v => ?_⟩
  · have on (y) (hy : y ∈ (indep fun i => onCoset (images A) (P i) (w i)).support) : (fun i => image A (parts (y i))) = w := by
      funext i
      obtain ⟨N, -, -, N3⟩ := (Proof.cosetMass _ _ _ (images A) _ (P i) η1 (s i).honest).2 (w i)
      by_contra c
      exact hy (by rw [indep_apply]; exact prod_eq_zero (mem_univ i) ((N3 _).trans (if_neg (by rwa [images_image]))))
    by_cases g : ∀ i, Inside (w i)
    · refine le_trans (le_of_eq (mean_congr _ fun y hy => ?_)) (Ξ1 w v g)
      obtain rfl := on y hy
      simp only [dif_pos g]
    · refine mean_le _ fun y hy => ?_
      obtain rfl := on y hy
      simp only [dif_neg g]
      rw [ENNReal.zero_rpow_of_pos (by linarith [hα.1])]; exact zero_le
  · by_cases g : ∀ i, Inside (image A (parts (y i)))
    · have := Ξ2 _ v g y
      rw [onImages, if_pos fun _ => rfl, indep_apply] at this
      simp only [dif_pos g]
      refine ((terms_le (k := 1) (fun n => (sumMass_le (c := fun _ => 1) (fun i n => (massOf_shells (P i) (y i) n).trans_eq
        (one_mul _).symm) n).trans_eq (by rw [prod_const_one])) v).trans_eq (one_mul _)).trans (this.trans ?_)
      gcongr
      refine (tsum_onImages _ (fun i y => massOf A (P i) (spherical (chiLaw 257)) y) (fun i n => coset _ i _ n) _ v).trans_eq ?_
      rw [prod_mul_distrib, prod_const, card_univ]
    · obtain ⟨i, hi⟩ := not_forall.1 g
      have : (sumMass fun i => massOf A (P i) (spherical shells) (y i)) = fun n => 0 * 0 := by
        funext v; simp only [sumMass, mul_zero, ENNReal.tsum_eq_zero, ite_eq_right_iff]
        exact fun n _ => prod_eq_zero (mem_univ i) (massOf_zero (s i).honest _ hi _)
      rw [this, terms_mul, zero_mul]; exact zero_le

end Glaze.Game.Prem
