import Pingo.Scores.Statement.Attempt
import Pingo.Scores.Proof.Signer
import Pingo.Coin.Proof.Lack
import Glaze.Proof.Ratio
import Glaze.Proof.Moment

/-! # One attempt -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze JointTest JointTest.Proof
open Pingo.Coin Pingo.Coin.Proof
open Common hiding Vec
open scoped ENNReal Matrix
attribute [local instance 2000] Classical.propDecidable
variable {d m : ℕ} {H W : Type} [Fintype H] [Finite W] {I : Images d W} {η B e : ℝ} {P : H → Party d m}
  {c : (H → W) → H → Vec m} {μ : H → Measure (Vec (m + 1))}

theorem attempt_apply [∀ i, IsProbabilityMeasure (μ i)] (h1 : η < 1) (h : AllHonest I η B P c) (y : H → Fin d → ℤ) (n : H → ℤ) :
    attempt I P c μ (y, n) = ∏ i, signer I (atChallenge (P i) (c (imagesOf I y) i)) (μ i) (y i, n i) := by
  have e : ∀ (g : H → Vec (m + 1)) (x : (H → Fin d → ℤ) × (H → ℤ)), (do
      let y ← indep fun i => nonceLaw I (P i) (g i)
      let n ← indep fun i => scoreLaw ((atChallenge (P i) (c (imagesOf I y) i)).padded (g i))
      pure (y, n) : PMF _) x = ∏ i, nonceLaw I (atChallenge (P i) (c (imagesOf I x.1) i)) (g i) (x.1 i) *
        scoreLaw ((atChallenge (P i) (c (imagesOf I x.1) i)).padded (g i)) (x.2 i) := fun g x =>
    (pair_apply _ _ _ _).trans (by rw [indep_apply, indep_apply, ← prod_mul_distrib]; rfl)
  have mb := fun w i => measurable_both (h w i).2.2.1 (h w i).2.2.2 h1
  rw [attempt, mix_apply _ fun x => by
    simp only [e]; exact Finset.measurable_prod _ fun i _ => (mb _ i _ _).comp (measurable_pi_apply i)]
  simp only [e]
  rw [lintegral_pi_prod μ fun i => mb _ i _ _]
  exact prod_congr rfl fun i _ => (signer_apply (h _ i).2.2.1 (h _ i).2.2.2 h1 _ _).symm

theorem factors : Factors := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h => attempt_apply h1 h

theorem images_scores_le (h1 : η < 1) (h : AllHonest I η B P c) (b : ∀ i, Bounded e (μ i)) (w : H → W) (n : H → ℤ) :
    (∑' y, if imagesOf I y = w then attempt I P c μ (y, n) else 0) ≤
      .ofReal (e * smoothFactor η) ^ Fintype.card H * (∏ i, evenMass I (w i)) * ∏ i, pi1 B (n i) := by
  haveI := fun i => (b i).1
  have k : ∀ y, (if imagesOf I y = w then attempt I P c μ (y, n) else 0) =
      ∏ i, if I.image (y i) = w i then signer I (atChallenge (P i) (c w i)) (μ i) (y i, n i) else 0 := fun y => by
    split_ifs with c'
    · rw [attempt_apply h1 h, c']
      exact prod_congr rfl fun i _ => (if_pos (congrFun c' i)).symm
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 c'
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  simp only [k]
  rw [tsum_pi_prod fun i y => if I.image y = w i then signer I (atChallenge (P i) (c w i)) (μ i) (y, n i) else 0,
    ← card_univ, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ => (image_signer_le h1 (h w i).2 (b i) _ _).trans_eq (by rw [← (h w i).1]; rfl)

/-! ## The coin -/
theorem mean_flagged (r : Row) (s : ℤ) (v : ℤ × Bool) :
    mean r.flagged (fun E => ind ((E.1 + s, E.2) = v)) = r.flagged (v.1 - s, v.2) := by
  rw [← mean_ind_eq]
  exact mean_congr _ fun E _ => ind_congr (by simp only [Prod.ext_iff, eq_sub_iff_add_eq])

theorem withCoin_apply {Y : Type} (r : Row) (a : PMF (Y × (H → ℤ))) (y : Y) (v : ℤ × Bool) :
    withCoin r a (y, v) = ∑' n, a (y, n) * r.flagged (v.1 - ∑ i, n i, v.2) := by
  rw [← mean_ind_eq, withCoin]
  simp only [mean_bind', mean_pure']
  rw [mean, ENNReal.tsum_prod', tsum_eq_single y fun y' hy => by simp [hy, ind]]
  simp only [Prod.mk.injEq, true_and, ← mean_flagged]

theorem withCoin_map {Y Z : Type} (r : Row) (a : PMF (Y × (H → ℤ))) (f : Y → Z) :
    (withCoin r a).map (fun x => (f x.1, x.2)) = withCoin r (a.map fun x => (f x.1, x.2)) :=
  ext_mean fun g => by simp only [withCoin, mean_map, mean_bind', mean_pure']

theorem flaggedTotal_apply (r : Row) (p : PMF ℤ) (v : ℤ × Bool) :
    flaggedTotal r p v = mean p fun n => r.flagged (v.1 - n, v.2) := by
  rw [← mean_ind_eq, flaggedTotal]
  simp only [mean_bind', mean_pure', mean_flagged]

theorem mean_honestTotal (g : ℤ → ℝ≥0∞) : mean (honestTotal H B) g = ∑' n : H → ℤ, (∏ i, pi1 B (n i)) * g (∑ i, n i) := by
  rw [honestTotal, mean_map, mean]; simp only [indep_apply]

theorem map_fst_flaggedTotal (r : Row) (p : PMF ℤ) : (flaggedTotal r p).map Prod.fst = r.upsilon p := ext_mean fun g => by
  simp only [flaggedTotal, Row.upsilon, conv, Row.flagged, Row.coinLaw, flagged, coinLaw, mean_map, mean_bind', mean_pure']
  exact mean_comm _ _ _

theorem shown : Shown := by
  intro d m H W _ _ I η B e P c μ r h1 h b k
  have s1 : ∀ w n, (attempt I P c μ).map (fun x => (imagesOf I x.1, x.2)) (w, n) ≤ k w * ∏ i, pi1 B (n i) := fun w n =>
    (map_left_apply _ _ w n).trans_le (images_scores_le h1 h b w n)
  have s2 : ∀ w v, (withCoin r (attempt I P c μ)).map (fun x => (imagesOf I x.1, x.2)) (w, v) ≤
      k w * flaggedTotal r (honestTotal H B) v := fun w v => by
    rw [withCoin_map, withCoin_apply, flaggedTotal_apply, mean_honestTotal, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => (mul_le_mul_left (s1 w n) _).trans_eq (mul_assoc ..)
  refine ⟨s1, s2, fun w v => ?_, map_fst_flaggedTotal r⟩
  have e1 : (withCoin r (attempt I P c μ)).map (fun x => (imagesOf I x.1, x.2.1)) =
      (((withCoin r (attempt I P c μ)).map fun x => (imagesOf I x.1, x.2)).map (Equiv.prodAssoc _ _ _).symm).map Prod.fst := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [e1, map_fst_apply, ← map_fst_flaggedTotal, map_fst_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => le_trans (le_of_eq ?_) (s2 w (v, f))
  exact map_equiv_apply _ _ _

/-! ## The weights -/
theorem geometric_sub (v : ℤ) (n : H → ℤ) : geometric (v - ∑ i, n i) = geometric v * ∏ i, exp (delta * n i) := by
  rw [geometric, geometric, zpow_sub₀ rho_pos.ne', ← exp_sum, ← mul_sum, rho_eq_exp, ← rpow_intCast _ (∑ i, n i),
    ← exp_mul, div_eq_mul_inv, ← exp_neg, mul_assoc]
  congr 3; push_cast; ring

theorem tilted_pos {P : Party d m} (h : Honest I η P) (y : Fin d → ℤ) : 0 < tilted I P y :=
  div_pos (normal_pos h.1.1 _) (size_pos h.2.2 h.2.2.2.1)

theorem weights : Weights := by
  intro d m H W _ _ I η B P c h1 h y v hy x
  set t : H → ℝ≥0∞ := fun i => ∑' n : ℤ, signer I (atChallenge (P i) (c (imagesOf I y) i)) (stdGaussian _) (y i, n) *
    .ofReal (exp (delta * n))
  have key : ∀ a : ℝ, 0 ≤ a → ∑' n : H → ℤ, attempt I P c (fun _ => stdGaussian _) (y, n) *
      .ofReal (a * geometric (v - ∑ i, n i)) = .ofReal (a * geometric v) * ∏ i, t i := fun a ha => by
    rw [← tsum_pi_prod, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [attempt_apply h1 h, geometric_sub, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (geometric_pos v).le),
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, prod_mul_distrib]
    ring
  have out : ∀ a b : ℝ, 0 ≤ a → (H → 0 < b) → ENNReal.ofReal (a / b ^ Fintype.card H * x) = .ofReal (a * geometric v) *
      ∏ i, .ofReal (tilted I (atChallenge (P i) (c (imagesOf I y) i)) (y i) / b) := fun a b ha hb => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos (tilted_pos (h _ i).2 _) (hb i)).le,
      ← ENNReal.ofReal_mul (mul_nonneg ha (geometric_pos v).le), prod_div_distrib, prod_const, card_univ]
    congr 1; simp only [x]; ring
  have lo : 0 ≤ 1 - eps := by linarith [eps_lt_one]
  have hi : 0 ≤ 1 + eps := by linarith [eps_pos]
  constructor
  · rw [out _ _ lo fun i => by linarith [smooth_nonneg (h (imagesOf I y) i).2.2.2 h1]]
    refine le_trans ?_ (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (within_coinInf _).1 _)
    rw [key _ lo]
    exact mul_le_mul_right (prod_le_prod' fun i _ => (tilted_mem h1 (h _ i).2 (hy i)).1) _
  · rw [out _ _ hi fun i => by linarith]
    refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (within_coinInf _).2 _).trans ?_
    rw [key _ hi]
    exact mul_le_mul_right (prod_le_prod' fun i _ => (tilted_mem h1 (h _ i).2 (hy i)).2) _

/-! ## The ratio -/
theorem eps_mem : 2⁻¹ ^ 43 ≤ eps ∧ eps ≤ 2⁻¹ ^ 42 := by
  constructor
  · rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  · exact Glaze.Proof.two_rpow_le 42 (by norm_num)

theorem mean_ofReal {Y : Type} [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] (Q : PMF Y) {f : Y → ℝ} {b : ℝ}
    (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ b) : mean Q (fun y => .ofReal (f y)) = .ofReal (∫ y, f y ∂Q.toMeasure) := by
  rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable b
    (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]; exact h1 y)) (.of_forall h0), lintegral_countable', mean]
  exact tsum_congr fun y => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), mul_comm]

/-- Weights within `1.0002 ε` of one, divided by their mean. -/
theorem ratio_facts {Y : Type} [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] (Q : PMF Y) {u : Y → ℝ}
    (hu : ∀ y, |u y - 1| ≤ 1.0002 * eps) : let M := ∫ y, u y ∂Q.toMeasure
    0 < M ∧ mean Q (fun y => .ofReal (u y)) = .ofReal M ∧ SmallRatio Q fun y => u y / M := by
  intro M
  obtain ⟨e0, e1⟩ := eps_mem
  have e2 : eps ≤ 1 / 10 ^ 4 := e1.trans (by norm_num)
  have ep := eps_pos
  obtain ⟨k0, k1, k2, k3⟩ := Glaze.Proof.near_of_bound Q.toMeasure (w := u) Measurable.of_discrete (by linarith) hu
  have M0 : 0 < M := by linarith [(abs_le.1 k0).1]
  have u0 : ∀ y, 0 ≤ u y := fun y => by linarith [(abs_le.1 (hu y)).1]
  have u1 : ∀ y, u y ≤ 2 := fun y => by linarith [(abs_le.1 (hu y)).2]
  have hb : 0 < 1 - 1.0002 * eps := by linarith
  have near : ∀ y, |u y / M - 1| ≤ 2.01 * eps := fun y => (k2 y).trans (by rw [div_le_iff₀ hb]; nlinarith)
  have m1 : mean Q (fun y => .ofReal (u y / M)) = 1 := by
    rw [mean_ofReal Q (fun y => div_nonneg (u0 y) M0.le) fun y => div_le_div_of_nonneg_right (u1 y) M0.le, k1,
      ENNReal.ofReal_one]
  have m2 : mean Q (fun y => .ofReal ((u y / M - 1) ^ 2)) ≤ .ofReal (1.001 * eps ^ 2) := by
    rw [mean_ofReal Q (b := (2.01 * eps) ^ 2) (fun y => sq_nonneg _) fun y => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (near y) 2]
    refine ENNReal.ofReal_le_ofReal (k3.trans ?_)
    rw [div_le_iff₀ (by positivity)]
    have : 0.9997 ≤ (1 - 1.0002 * eps) ^ 2 := by nlinarith
    nlinarith [sq_nonneg eps]
  refine ⟨M0, mean_ofReal Q u0 u1, m1, near, m2, fun α a2 a28 => ?_⟩
  have := Glaze.Proof.moment_mean (h := 0) a2 a28 ep.le (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) (by norm_num)
    Q (fun y => u y / M) (fun _ => 0) m1 near m2 (by simp) (by simp)
  simp only [add_zero, mul_one, releasePrice] at this
  refine this.trans_eq ?_
  congr 2; push_cast; ring

theorem band {h : ℕ} (h0 : h = 0 ∨ 0 ≤ η) (h1 : η ≤ 2⁻¹ ^ 110) (hh : h ≤ 2 ^ 32) :
    1 - 1.0002 * eps ≤ (1 - eps) / (1 + η) ^ h ∧ (1 + eps) / (1 - η) ^ h ≤ 1 + 1.0002 * eps := by
  obtain ⟨e0, e1⟩ := eps_mem
  have ep := eps_pos
  rcases h0 with rfl | h0
  · simp only [pow_zero, div_one]; constructor <;> linarith
  have η1 : η ≤ 1 / 2 := h1.trans (by norm_num)
  have s : h * η ≤ eps / 10 ^ 5 := by
    have : (h : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hh
    calc h * η ≤ 2 ^ 32 * 2⁻¹ ^ 110 := by gcongr
      _ ≤ 2⁻¹ ^ 43 / 10 ^ 5 := by norm_num
      _ ≤ _ := by gcongr
  have s0 : 0 ≤ h * η := by positivity
  have e2 : eps ≤ 1 / 10 ^ 4 := e1.trans (by norm_num)
  have b : 1 - h * η ≤ (1 - η) ^ h := by simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -η) (by linarith) h
  have p : (1 + η) ^ h * (1 - η) ^ h ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have q0 : 0 < (1 + η) ^ h := by positivity
  constructor
  · rw [le_div_iff₀ q0]
    have : (1 + η) ^ h * (1 - h * η) ≤ 1 := (mul_le_mul_of_nonneg_left b q0.le).trans p
    have : (1 + η) ^ h ≤ 1 + 2 * (h * η) := by nlinarith
    nlinarith
  · rw [div_le_iff₀ (pow_pos (by linarith) h)]
    nlinarith

theorem release : Release := by
  intro d m H W _ _ I η B P c hη hH h
  have h1 : η < 1 := hη.trans_lt (by norm_num)
  set x : (H → Fin d → ℤ) → ℤ → ℝ := fun y v => geometric v * ∏ i, tilted I (atChallenge (P i) (c (imagesOf I y) i)) (y i)
  have x0 : ∀ y v, 0 < x y v := fun y v => mul_pos (geometric_pos v) (prod_pos fun i _ => tilted_pos (h _ i).2 _)
  set u : ℤ → (H → Fin d → ℤ) → ℝ := fun v y => if ∀ i, imagesOf I y i ∈ I.good then (uncutMass I P c y v).toReal / x y v else 1
  have fin : ∀ y v, (∀ i, imagesOf I y i ∈ I.good) → uncutMass I P c y v ≠ ⊤ := fun y v hy =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (weights _ _ _ _ I η B P c h1 h y v hy).2
  have hu : ∀ v y, |u v y - 1| ≤ 1.0002 * eps := fun v y => by
    have ep := eps_pos
    simp only [u]
    split_ifs with hy
    · obtain ⟨lo, hi⟩ := weights _ _ _ _ I η B P c h1 h y v hy
      obtain ⟨b0, b1⟩ := band (h := Fintype.card H) ((isEmpty_or_nonempty H).imp (fun e => @Fintype.card_eq_zero H _ e)
        fun ⟨i⟩ => smooth_nonneg (h (imagesOf I y) i).2.2.2 h1) hη hH
      have lo' := (ENNReal.ofReal_le_iff_le_toReal (fin y v hy)).1 lo
      have hi' := ENNReal.toReal_le_of_le_ofReal (mul_pos (div_pos (by linarith) (pow_pos (by linarith) _)) (x0 y v)).le hi
      have := (le_div_iff₀ (x0 y v)).2 lo'
      have := (div_le_iff₀ (x0 y v)).2 hi'
      rw [abs_le]; constructor <;> linarith
    · simp; positivity
  choose N N0 N1 hN using fun w i => (cosetMass _ _ _ I η _ h1 (h w i).2).2 (w i)
  have Q : ∀ w y, released I P c w y = if imagesOf I y = w then
      ∏ i, .ofReal (normal (P i).cov (fun j => y i j + (atChallenge (P i) (c w i)).shift j) / N w i) else 0 := fun w y => by
    rw [released, indep_apply]
    simp only [hN]
    split_ifs with e
    · exact prod_congr rfl fun i _ => if_pos (congrFun e i)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 e
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  have supp : ∀ w, ∀ y ∈ (released I P c w).support, imagesOf I y = w := fun w y hy => by
    by_contra e; exact hy (by rw [Q, if_neg e])
  have R := fun w v => ratio_facts (released I P c w) (hu v)
  refine ⟨fun y v => u v y / ∫ z, u v z ∂(released I P c (imagesOf I y)).toMeasure, fun w v => ?_, fun e μ r b y v => ?_⟩
  · obtain ⟨-, -, m1, -, m2, m3⟩ := R w v
    exact ⟨(mean_congr _ fun y hy => by simp only [supp w y hy]).trans m1, fun y => (R _ v).2.2.2.1 y,
      (mean_congr _ fun y hy => by simp only [supp w y hy]).trans_le m2,
      fun α a2 a28 => (mean_congr _ fun y hy => by simp only [supp w y hy]).trans_le (m3 α a2 a28)⟩
  haveI := fun i => (b i).1
  rw [withCoin_apply]
  by_cases hy : ∀ i, imagesOf I y i ∈ I.good
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hy
    refine (ENNReal.tsum_eq_zero.2 fun n => ?_).trans_le zero_le
    rw [attempt_apply h1 h, prod_eq_zero (mem_univ i) (signer_zero (h _ i).2.2.1 (h _ i).2.2.2 h1 hi _), zero_mul]
  set w := imagesOf I y with hw
  have step1 : ∑' n, attempt I P c μ (y, n) * r.flagged (v - ∑ i, n i, true) ≤
      .ofReal e ^ Fintype.card H * uncutMass I P c y v := by
    rw [uncutMass, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← mul_assoc, attempt_apply h1 h, attempt_apply h1 h, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine mul_le_mul' (prod_le_prod' fun i _ => signer_le (h _ i).2.2.1 (h _ i).2.2.2 h1 (b i) _) ?_
    rw [Row.flagged, flagged_true]
    split_ifs
    exacts [le_rfl, zero_le]
  have Np : ∀ i, 0 < N w i := fun i => (mul_pos (by linarith) (h w i).2.2.2.1).trans_le (N0 w i)
  set κ : ℝ≥0∞ := .ofReal (geometric v * ∏ i, N w i / (I.share * #I.good))
  have form : ∀ z, (if imagesOf I z = w then uncutMass I P c z v else 0) = κ * (released I P c w z * .ofReal (u v z)) := fun z => by
    rw [Q]
    split_ifs with hz
    · have gz : ∀ i, imagesOf I z i ∈ I.good := hz ▸ hy
      have sp := fun i => size_pos (h w i).2.2.2 (h w i).2.2.2.2.1
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (normal_nonneg _ _) (Np i).le, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_pos (geometric_pos v) (prod_pos fun i _ => div_pos (Np i) (sp i))).le, mul_assoc,
        ← prod_mul_distrib, prod_congr rfl fun i _ => show N w i / (I.share * #I.good) * (normal (P i).cov
          (fun j => z i j + (atChallenge (P i) (c w i)).shift j) / N w i) = tilted I (atChallenge (P i) (c w i)) (z i) by
            rw [tilted, div_mul_div_comm, mul_comm (I.share * _), mul_div_mul_left _ _ (Np i).ne']; rfl]
      have : geometric v * ∏ i, tilted I (atChallenge (P i) (c w i)) (z i) = x z v := by rw [← hz]
      rw [this, ← ENNReal.ofReal_mul (x0 z v).le]
      simp only [u, if_pos gz]
      rw [mul_div_cancel₀ _ (x0 z v).ne', ENNReal.ofReal_toReal (fin z v gz)]
    · simp
  obtain ⟨M0, mM, -⟩ := R w v
  set M := ∫ z, u v z ∂(released I P c w).toMeasure
  have total : κ * .ofReal M ≤ .ofReal (1 * smoothFactor η) ^ Fintype.card H * (∏ i, evenMass I (w i)) *
      upsilonInf (honestTotal H B) v := by
    rw [← mM, mean, ← ENNReal.tsum_mul_left, ← tsum_congr form, upsilonInf, mean_honestTotal, ← ENNReal.tsum_mul_left]
    have : ∀ z, (if imagesOf I z = w then uncutMass I P c z v else 0) = ∑' n, (if imagesOf I z = w then
        attempt I P c (fun _ => stdGaussian _) (z, n) else 0) * coinInf (v - ∑ i, n i) := fun z => by
      split_ifs
      exacts [rfl, by simp]
    simp only [this]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [ENNReal.tsum_mul_right, ← mul_assoc]
    exact mul_le_mul_left (images_scores_le h1 h (fun _ => ⟨inferInstance, by simp⟩) w n) _
  have last : uncutMass I P c y v = κ * .ofReal M * released I P c w y * .ofReal (u v y / M) := by
    have := form y
    rw [if_pos hw.symm] at this
    rw [this, ENNReal.ofReal_div_of_pos M0, div_eq_mul_inv]
    calc _ = κ * (released I P c w y * .ofReal (u v y)) * (.ofReal M * (ENNReal.ofReal M)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by simpa using M0) ENNReal.ofReal_ne_top, mul_one]
      _ = _ := by ring
  refine step1.trans ?_
  rw [last]
  calc _ ≤ .ofReal e ^ Fintype.card H * (.ofReal (1 * smoothFactor η) ^ Fintype.card H * (∏ i, evenMass I (w i)) *
        upsilonInf (honestTotal H B) v * released I P c w y * .ofReal (u v y / M)) := by gcongr
    _ = _ := by
      rcases isEmpty_or_nonempty H with _ | ⟨⟨i⟩⟩
      · simp only [Fintype.card_eq_zero, pow_zero, one_mul]; rfl
      · rw [one_mul, ENNReal.ofReal_mul (zero_le_one.trans (bounded_nonneg (b i))), mul_pow]; ring

end Pingo.Scores.Proof
