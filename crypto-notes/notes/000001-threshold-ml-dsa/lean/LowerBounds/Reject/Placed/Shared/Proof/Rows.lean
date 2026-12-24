import LowerBounds.Reject.Placed.Shared.Statement
import LowerBounds.Reject.Placed.Shared.Proof.Cut
import LowerBounds.Reject.Placed.Shared.Proof.Moment
import LowerBounds.Reject.Placed.Proof.Bound
/-! # The two rows at 3 of 5 -/
noncomputable section
namespace LowerBounds.Reject.Placed.Shared
open MeasureTheory ProbabilityTheory Real Finset Function Common Common.Gauss LowerBounds.Reject.Discrete
open Gauss (row_sq error_le level)
open scoped ENNReal

variable {C : Type}

theorem weight_pos (s : Fin 11 → ℝ) (x : Fin 11 × Fin 256 → ℝ) : 0 < weight s x := exp_pos _

theorem weight_ratio {s : Fin 11 → ℝ} (hs : ∀ r, s r ≠ 0) (v : Fin 11 × Fin 256 → ℝ) (y : Vec 11 256) :
    weight s (fun i => y i + v i) / weight s (fun i => y i) = rat (fun i => s i.1) v y := by
  rw [weight, weight, rat, ← exp_sub, neg_sub_neg, ← sum_sub_distrib]
  exact congrArg exp (sum_congr rfl fun i _ => by have := hs i.1; field_simp; ring)

theorem mass_weight {D : Type} {M : Model 3 11 256 D} (h : M.PiecesOk) (j : Fin 3) (y : Vec 11 256) :
    M.mass j y = (∏ i : Fin 11 × Fin 256, (theta (M.piece j i.1) 0)⁻¹) * weight (M.piece j) fun i => y i := by
  rw [weight, ← sum_neg_distrib, exp_sum, ← prod_mul_distrib, Model.mass, measureReal_def, gaussVec_eq, gvec_singleton,
    ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [gauss_apply_real (Model.piece_ne j h i.1), rho, Pi.zero_apply, sub_zero, div_eq_inv_mul, neg_div]

instance (keys : Fin 11 → PMF ℤ) : IsProbabilityMeasure (piecesDist keys) := by unfold piecesDist; infer_instance

theorem mean_dealt {keys : Fin 11 → PMF ℤ} {M : Model 3 11 256 (C × Pieces)} (h : Dealt keys M)
    {F : C × Pieces → ℝ≥0∞} {a : ℝ≥0∞} (hF : ∀ c, ∫⁻ p, F (c, p) ∂piecesDist keys ≤ a) : mean M.data F ≤ a := by
  obtain ⟨χ, hχ⟩ := h.1
  rw [mean, ENNReal.tsum_prod', ← mean_const χ a]
  refine ENNReal.tsum_le_tsum fun c => le_trans (le_of_eq ?_) (mul_le_mul_right (hF c) _)
  rw [lintegral_countable', ← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => by rw [hχ, mul_assoc, mul_comm (F _)]

theorem part_sq (j : Fin 3) : ∑ k, part j k ^ 2 = 10 / 9 := by
  fin_cases j <;> simp [part, Fin.sum_univ_succ] <;> norm_num

/-- The share has tails no heavier than a Gaussian of 19/9 times the variance of a piece. -/
theorem share_mgf {keys : Fin 11 → PMF ℤ} {v : Fin 11 → ℝ} (hl : ∀ r, Light (keys r) (v r)) (j : Fin 3)
    (t : Fin 11 × Fin 256 → ℝ) :
    ∫⁻ x : Pieces × Vec 11 256, .ofReal (exp (∑ i, t i * share j x.1 x.2 i))
      ∂(piecesDist keys).prod (Measure.pi fun rk : Fin 11 × Fin 256 => (keys rk.1).toMeasure) ≤
      .ofReal (exp ((∑ i, t i ^ 2 * (19 / 9 * v i.1)) / 2)) := by
  have e : ∀ x : Pieces × Vec 11 256, ENNReal.ofReal (exp (∑ i, t i * share j x.1 x.2 i)) =
      (∏ k, ENNReal.ofReal (exp (∑ i, part j k * t i * x.1 k i))) * ENNReal.ofReal (exp (∑ i, t i * x.2 i)) := fun x => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add, sum_comm, ← sum_add_distrib]
    refine congrArg (fun a => ENNReal.ofReal (exp a)) (sum_congr rfl fun i _ => ?_)
    rw [share, mul_add, mul_sum, add_comm]
    exact congrArg (· + _) (sum_congr rfl fun k _ => by ring)
  simp_rw [e]
  rw [lintegral_prod_mul (f := fun p : Pieces => ∏ k, ENNReal.ofReal (exp (∑ i, part j k * t i * p k i)))
    (g := fun u : Vec 11 256 => ENNReal.ofReal (exp (∑ i, t i * u i))) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable, piecesDist,
    Discrete.lintegral_pi_prod _ (f := fun k (u : Vec 11 256) => ENNReal.ofReal (exp (∑ i, part j k * t i * u i)))
      fun k => measurable_of_countable _]
  refine (mul_le_mul' (prod_le_prod' fun k _ => vec_mgf hl fun i => part j k * t i) (vec_mgf hl t)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add]
  have e2 : ∀ k, (∑ i, (part j k * t i) ^ 2 * v i.1) / 2 = part j k ^ 2 * ((∑ i, t i ^ 2 * v i.1) / 2) := fun k => by
    rw [← mul_div_assoc, mul_sum]
    exact congrArg (· / 2) (sum_congr rfl fun i _ => by ring)
  have e3 : ∑ i, t i ^ 2 * (19 / 9 * v i.1) = 19 / 9 * ∑ i, t i ^ 2 * v i.1 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [e2]
  rw [← sum_mul, part_sq, e3]
  exact congrArg (fun a => ENNReal.ofReal (exp a)) (by ring)

/-- The ratio that the test cuts. -/
def ratio (M : Model 3 11 256 (C × Pieces)) (j : Fin 3) (d : C × Pieces) (x : State 11 256) : ℝ :=
  rat (fun i => M.piece j i.1) (fun i => ∑ b, M.chal d i.2 b * share j d.2 x.1 (i.1, b)) x.2

variable {M : Model 3 11 256 (C × Pieces)}

theorem ratio_eq (h : M.PiecesOk) (j : Fin 3) (d : C × Pieces) (x : State 11 256) : ratio M j d x =
    weight (M.piece j) (fun i => x.2 i + ∑ b, M.chal d i.2 b * share j d.2 x.1 (i.1, b)) /
      weight (M.piece j) fun i => x.2 i := (weight_ratio (Model.piece_ne j h) _ _).symm

theorem ratio_mean (h : M.PiecesOk) (j : Fin 3) (d : C × Pieces) :
    ENNReal.ofReal (1 - 1 / 2 ^ 180) ≤ ∫⁻ x, ENNReal.ofReal (ratio M j d x) ∂M.stateDist j := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (state_mean j h fun u i => ∑ b, M.chal d i.2 b * share j d.2 u (i.1, b))
  have := one_add_mul_le_pow (a := -(1 / 2 ^ 200 : ℝ)) (by norm_num) (11 * 256)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sub_eq_add_neg 1 (1 / 2 ^ 200)]
  exact le_trans (by norm_num) this

theorem mass_ratio (h : M.PiecesOk) (j : Fin 3) (d : C × Pieces) (g : ℝ) (z u : Vec 11 256) :
    M.mass j (z - M.mul d u) * (g * ratio M j d (u, z - M.mul d u)) =
      (∏ i : Fin 11 × Fin 256, (theta (M.piece j i.1) 0)⁻¹) * (g *
        weight (M.piece j) fun i => z i + ∑ b, M.chal d i.2 b * ∑ k, part j k * d.2 k (i.1, b)) := by
  have e : (fun i => ((z - M.mul d u) i : ℝ) + ∑ b, M.chal d i.2 b * share j d.2 u (i.1, b)) =
      fun i => z i + ∑ b, M.chal d i.2 b * ∑ k, part j k * d.2 k (i.1, b) := by
    funext i
    simp only [share, mul_add, sum_add_distrib, Pi.sub_apply, Model.mul]
    push_cast; ring
  rw [mass_weight h, ratio_eq h]
  simp only [e]
  rw [mul_assoc, mul_left_comm _ g, mul_div_cancel₀ _ (weight_pos _ _).ne']

theorem ratio_moment {V : ℝ} {keys : Fin 11 → PMF ℤ} {v : Fin 11 → ℝ} (hl : ∀ r, Light (keys r) (v r))
    (hv : ∀ r, 0 ≤ v r) (hP : M.PiecesOk) (hrow : Row V keys M) (hfil : Filtered M) (hdeal : Dealt keys M) (j : Fin 3)
    (c : C) (s : ℕ) (hs : ∀ r, (s ^ 2 + s) * (19 / 9 * v r / M.piece j r ^ 2) * 1073 < 1) :
    ∫⁻ p, ∫⁻ x, ENNReal.ofReal (ratio M j (c, p) x ^ (s + 1)) ∂M.stateDist j ∂piecesDist keys ≤
      .ofReal (∏ r, (1 - (s ^ 2 + s) * (19 / 9 * v r / M.piece j r ^ 2) * 1073) ^ (-(47 / 8 : ℝ))) := by
  have hq : ∀ r, √(19 / 9 * v r) ^ 2 = 19 / 9 * v r := fun r => sq_sqrt (by have := hv r; positivity)
  obtain ⟨c', hc, e⟩ := hrow.2.2 (c, 0)
  have hr : ∀ a, ∑ b, (M.chal (c, 0) a b : ℝ) ^ 2 = 49 := fun a => by simp only [e]; exact row_sq hc a
  have hk : M.keyDist j = Measure.pi fun rk : Fin 11 × Fin 256 => (keys rk.1).toMeasure := by
    rw [Model.keyDist, hrow.2.1 j]
  have main := share_moment (fun _ r => √(19 / 9 * v r)) j (c, 0) hP ((piecesDist keys).prod (M.keyDist j))
    (fun x => share j x.1 x.2) (fun t => by simp only [hq, hk]; exact share_mgf hl j t) (top := 1073) (k := 47 / 8)
    (by norm_num) (by simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num) (fun w => by
      have hf : ∑ k ∈ univ.erase 0, (∑ b, (M.chal (c, 0) k b : ℝ) * M.chal (c, 0) 0 b) ^ 2 ≤ 2 * 2048 := by
        exact_mod_cast hfil (c, 0)
      have := seen_le (fun a b => (M.chal (c, 0) a b : ℝ)) (τ := 49) (F := 1024) (by norm_num) hr (by
        simp only [e] at hf ⊢
        rw [gram_sum]; linarith) w
      rwa [show (49 : ℝ) + 1024 = 1073 by norm_num] at this) s (by simpa only [hq] using hs)
  rw [lintegral_prod _ (measurable_of_countable _).aemeasurable] at main
  simp only [hq] at main
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) main
  rw [Model.stateDist, lintegral_prod _ (measurable_of_countable _).aemeasurable]
  simp only [ratio, hdeal.2 c p 0]
  rfl

theorem inClass {V m N v₁ v₂ : ℝ} {keys : Fin 11 → PMF ℤ} (hl : ∀ r, Light (keys r) (if r.val < 5 then v₁ else v₂))
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hV : 9 ≤ V) (hm : 1 ≤ m) (s : ℕ) (hs : 0 < s) {y₁ y₂ X₁ X₂ : ℝ}
    (h₁ : 0 < y₁) (h₂ : 0 < y₂) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂)
    (a₁ : y₁ ≤ 1 - (s ^ 2 + s) * (19 / 9 * v₁ / (32 * V)) * 1073) (a₂ : y₂ ≤ 1 - (s ^ 2 + s) * (19 / 9 * v₂ / V) * 1073)
    (b₁ : 1 ≤ y₁ ^ 47 * X₁ ^ 8) (b₂ : 1 ≤ y₂ ^ 47 * X₂ ^ 8)
    (he : (1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6) / (2.7182818283 * s) ^ 2 ≤
      1 / 2 ^ 64 * ((1 / m * (1 - 1 / 2 ^ 180)) ^ 3 - (3 : ℕ) * ((1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6))))
    (hp : 1 / N ≤ (1 / m * (1 - 1 / 2 ^ 180)) ^ 3 - (3 : ℕ) * ((1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6))) :
    InClass V keys m N := by
  intro C M hrow hfil hdeal htest
  have hV0 : 0 < V := by linarith
  have hm0 : 0 < m := by linarith
  have hsq : ∀ j r, M.piece j r ^ 2 = if r.val < 5 then 32 * V else V := fun j r => by
    rw [htest.1 j]; beta_reduce; split_ifs <;> exact sq_sqrt (by positivity)
  have hP : M.PiecesOk := by
    refine ⟨fun r => ?_, fun j r => ?_, fun r => ?_⟩
    · rw [hrow.1]; beta_reduce; split_ifs <;> positivity
    · rw [htest.1 j]; beta_reduce; split_ifs <;> exact le_sqrt_of_sq_le (by linarith)
    · simp only [hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrow.1]; beta_reduce
      split_ifs <;> rw [sq_sqrt (by positivity)] <;> exact le_of_eq (mul_comm _ _)
  have hμ : ∀ j c, ∫⁻ p, ∫⁻ x, ENNReal.ofReal (ratio M j (c, p) x ^ (s + 1)) ∂M.stateDist j ∂piecesDist keys ≤
      ENNReal.ofReal (X₁ ^ 5 * X₂ ^ 6) := fun j c => by
    have hy0 : ∀ r : Fin 11, 0 < if r.val < 5 then y₁ else y₂ := fun r => by split_ifs; exacts [h₁, h₂]
    have hy : ∀ r : Fin 11, (if r.val < 5 then y₁ else y₂) ≤
        1 - (s ^ 2 + s) * (19 / 9 * (if r.val < 5 then v₁ else v₂) / M.piece j r ^ 2) * 1073 := fun r => by
      rw [hsq]; split_ifs; exacts [a₁, a₂]
    refine (ratio_moment hl (fun r => by split_ifs; exacts [hv₁, hv₂]) hP hrow hfil hdeal j c s
      fun r => by linarith [hy r, hy0 r]).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (prod_le_prod₀ (g := fun r => if r.val < 5 then X₁ else X₂)
      (fun r _ => rpow_nonneg ((hy0 r).le.trans (hy r)) _) fun r _ => rpow_le_eighth (hy0 r) (hy r) ?_ ?_).trans ?_
    · split_ifs; exacts [hX₁, hX₂]
    · split_ifs; exacts [b₁, b₂]
    · rw [prod_ite, prod_const, prod_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
        show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]
  have hg : (0 : ℝ) ≤ 1 / m := by positivity
  have k1 : ∀ j d, ENNReal.ofReal (1 / m * (1 - 1 / 2 ^ 180)) ≤
      ∫⁻ x, ENNReal.ofReal (1 / m * ratio M j d x) ∂M.stateDist j := fun j d => by
    simp_rw [ENNReal.ofReal_mul hg]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (ratio_mean hP j d) _
  have k2 : ∀ j, mean M.data (fun d => ∫⁻ x, ENNReal.ofReal ((1 / m * ratio M j d x) ^ (s + 1)) ∂M.stateDist j) ≤
      ENNReal.ofReal ((1 / m) ^ (s + 1) * (X₁ ^ 5 * X₂ ^ 6)) := fun j => mean_dealt hdeal fun c => by
    simp_rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hμ j c) _
  obtain ⟨t1, t2, t3⟩ := meanCut (M := M) hP (fun j d x => 1 / m * ratio M j d x) _ (ε := 1 / 2 ^ 64)
    (fun j d x => mul_nonneg hg (exp_pos _).le) hs (by norm_num) (mul_nonneg hg (by norm_num))
    (mul_le_one₀ ((div_le_one hm0).2 hm) (by norm_num) (by norm_num)) (by positivity)
    (fun d x => by rw [htest.2]; simp only [ratio_eq hP]) (fun j d z u => mass_ratio hP j d (1 / m) z u) k1 k2
    (error_le hs (by positivity) he)
  exact ⟨t1, hP, t2, (ENNReal.ofReal_le_ofReal hp).trans t3⟩

theorem testInClass_holds : TestInClass := by
  refine ⟨inClass light_stock' ?_ ?_ ?_ ?_ 72 ?_ (y₁ := 0.9854) (y₂ := 0.535) (X₁ := 1.0903) (X₂ := 39.45)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ 105 ?_ (y₁ := 0.6884) (y₂ := 0.6354) (X₁ := 8.97) (X₂ := 14.36)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num

theorem noTestBelow_holds : NoTestBelow := by
  refine ⟨atLeast ?_ ?_ (ν := 0.054576) (κ := 0.29653) (k := 0.2909) (a₁ := 0.2274) (a₂ := 0.09986) (q := 0.002624)
      (E := 1.002628) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    atLeast_gaussian ?_ ?_ ?_ ?_ (ν := 0.040112) (κ := 0.31536) (k := 0.31496) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num [sum_range_succ, Nat.factorial, level]

theorem keyPartAlone_holds : KeyPartAlone := by
  refine ⟨Placed.inClass light_stock' ?_ ?_ ?_ ?_ ?_ 102 ?_ (y₁ := 0.9862) (y₂ := 0.5597) (X₁ := 1.0851) (X₂ := 30.26)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    Placed.inClass (light_gaussian ?_ ?_) ?_ ?_ ?_ ?_ ?_ 143 ?_ (y₁ := 0.7269) (y₂ := 0.6804) (X₁ := 6.515) (X₂ := 9.61)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num

end LowerBounds.Reject.Placed.Shared
