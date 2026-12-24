import EarnedNearer.Proof.Defs
import Common.Tools.Ratio
/-! # The Rényi moment of a sum, from the norms of conditional means -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
variable {Ω L : Type} {μ : PMF Ω} {S : Ω → L} {F G : Ω → ℝ≥0∞}

theorem map_eq_mean (μ : PMF Ω) (S : Ω → L) (Z : L) : (S <$> μ) Z = mean μ fun ω => ind (S ω = Z) := by
  rw [← mean_ind_eq, mean_map']
theorem part_mono (h : ∀ ω, F ω ≤ G ω) (Z : L) : part μ S F Z ≤ part μ S G Z :=
  mean_mono _ fun ω _ => mul_le_mul_right (h ω) _
theorem part_add (Z : L) : part μ S (fun ω => F ω + G ω) Z = part μ S F Z + part μ S G Z := by
  simp only [part, mul_add, mean_add]
theorem part_sum {T : Type} (s : Finset T) (f : T → Ω → ℝ≥0∞) (Z : L) :
    part μ S (fun ω => ∑ i ∈ s, f i ω) Z = ∑ i ∈ s, part μ S (f i) Z := by
  simp only [part, mul_sum, mean_sum]
theorem part_mul (c : ℝ≥0∞) (Z : L) : part μ S (fun ω => c * F ω) Z = c * part μ S F Z := by
  simp only [part, mul_left_comm _ c, mean_mul]
theorem part_one (Z : L) : part μ S (fun _ => 1) Z = (S <$> μ) Z := by simp only [part, mul_one, map_eq_mean]
theorem tsum_part : ∑' Z, part μ S F Z = mean μ F := by
  simp only [part, mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (S ω) fun Z h => by rw [ind_neg (Ne.symm h), zero_mul], ind_pos rfl, one_mul]
theorem half_half (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 - 1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
theorem sq_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem condSq_mono (h : ∀ ω, F ω ≤ G ω) : condSq μ S F ≤ condSq μ S G :=
  ENNReal.tsum_le_tsum fun Z => ENNReal.div_le_div_right (pow_le_pow_left' (part_mono h Z) 2) _
/-- A conditional mean does not raise the norm. -/
theorem condSq_le_mean : condSq μ S F ≤ mean μ fun ω => F ω ^ 2 := by
  rw [← tsum_part (S := S)]
  refine ENNReal.tsum_le_tsum fun Z => ENNReal.div_le_of_le_mul ?_
  have h := holder_mean μ (fun ω => ind (S ω = Z) * F ω ^ 2) (fun ω => ind (S ω = Z)) (θ := 1 / 2) (by norm_num) (by norm_num)
  have e (ω : Ω) : (ind (S ω = Z) * F ω ^ 2) ^ (1 / 2 : ℝ) * ind (S ω = Z) ^ (1 - 1 / 2 : ℝ) = ind (S ω = Z) * F ω := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_right_comm, half_half, sq_half]
  simp only [e] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [mul_pow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, half_sq, half_sq, map_eq_mean, part]
/-- Minkowski's inequality. -/
theorem condSq_add_le {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hF : condSq μ S F ≤ .ofReal (x ^ 2)) (hG : condSq μ S G ≤ .ofReal (y ^ 2)) :
    condSq μ S (fun ω => F ω + G ω) ≤ .ofReal ((x + y) ^ 2) := by
  have h := holder (fun Z => part μ S F Z ^ 2 / (S <$> μ) Z) (fun Z => part μ S G Z ^ 2 / (S <$> μ) Z) (θ := 1 / 2)
    (by norm_num) (by norm_num)
  have e (a b c : ℝ≥0∞) : (a ^ 2 / c) ^ (1 / 2 : ℝ) * (b ^ 2 / c) ^ (1 - 1 / 2 : ℝ) = a * b / c := by
    rw [div_eq_mul_inv (a ^ 2), div_eq_mul_inv (b ^ 2), div_eq_mul_inv (a * b), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_mul_mul_comm, half_half, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sq_half, sq_half]
  simp only [e] at h
  rw [ENNReal.ofReal_pow x0] at hF
  rw [ENNReal.ofReal_pow y0] at hG
  have k : ∑' Z, part μ S F Z * part μ S G Z / (S <$> μ) Z ≤ .ofReal x * .ofReal y := by
    refine h.trans ?_
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← sq_half (.ofReal x), ← sq_half (.ofReal y)]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hF (by norm_num)) (ENNReal.rpow_le_rpow hG (by norm_num))
  have s (a b c : ℝ≥0∞) : (a + b) ^ 2 / c = a ^ 2 / c + 2 * (a * b / c) + b ^ 2 / c := by
    simp only [div_eq_mul_inv]; ring
  rw [ENNReal.ofReal_pow (add_nonneg x0 y0), ENNReal.ofReal_add x0 y0, add_sq, mul_assoc, condSq]
  simp only [part_add, s, ENNReal.tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add (add_le_add hF (mul_le_mul_right k 2)) hG
/-- The inequality of Cauchy and Schwarz for a sum of terms. -/
theorem condSq_sum_le {T : Type} (s : Finset T) (f : T → Ω → ℝ≥0∞) :
    condSq μ S (fun ω => ∑ i ∈ s, f i ω) ≤ #s * ∑ i ∈ s, condSq μ S (f i) := by
  simp only [condSq, part_sum]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun Z => ?_
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have := ENNReal.rpow_sum_le_const_mul_sum_rpow s (fun i => part μ S (f i) Z) (p := 2) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
  simpa only [ENNReal.rpow_two] using this

/-- Taylor's theorem for the power a on [0, c]. -/
theorem taylor {a c x : ℝ} (ha : 2 ≤ a) (hc : 1 ≤ c) (h0 : 0 ≤ x) (h1 : x ≤ c) :
    x ^ a ≤ 1 + a * (x - 1) + a * (a - 1) / 2 * c ^ (a - 2) * (x - 1) ^ 2 := by
  set K := c ^ (a - 2) with hK
  have hK1 : ∀ y ∈ Set.Icc (0 : ℝ) c, y ^ (a - 1 - 1) ≤ K := fun y hy =>
    (rpow_le_rpow hy.1 hy.2 (by linarith)).trans_eq (by rw [hK]; congr 1; ring)
  have step : ∀ y ∈ Set.Icc (0 : ℝ) c, |y ^ (a - 1) - 1| ≤ (a - 1) * K * |y - 1| := fun y hy => by
    have := (convex_Icc (0 : ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => y ^ (a - 1)) (f' := fun y => (a - 1) * y ^ (a - 1 - 1)) (C := (a - 1) * K)
      (fun x _ => (hasDerivAt_rpow_const (Or.inr (by linarith))).hasDerivWithinAt)
      (fun x hx => by
        rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (rpow_nonneg hx.1 _))]
        exact mul_le_mul_of_nonneg_left (hK1 x hx) (by linarith))
      (x := 1) (y := y) ⟨zero_le_one, hc⟩ hy
    simpa [norm_eq_abs] using this
  set h : ℝ → ℝ := fun y => 1 + a * (y - 1) + a * (a - 1) / 2 * K * (y - 1) ^ 2 - y ^ a with hh
  set h' : ℝ → ℝ := fun y => a + a * (a - 1) * K * (y - 1) - a * y ^ (a - 1) with hh'
  have hd (y) : HasDerivAt h (h' y) y := by
    have d1 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have d2 := ((d1.const_mul a).const_add 1).add ((d1.pow 2).const_mul (a * (a - 1) / 2 * K))
    refine (d2.sub (hasDerivAt_rpow_const (x := y) (p := a) (Or.inr (by linarith)))).congr_deriv ?_
    simp only [hh']
    push_cast
    ring
  have co : Continuous h := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have one : h 1 = 0 := by simp [hh]
  have a0 : 0 ≤ a := by linarith
  suffices 0 ≤ h x by simp only [hh] at this; linarith
  rcases lt_trichotomy x 1 with l | l | l
  · obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope h h' l co.continuousOn fun x _ => hd x
    have hs := step y ⟨h0.trans hy.1.le, by linarith [hy.2]⟩
    rw [abs_of_nonpos (by linarith [hy.2] : y - 1 ≤ 0)] at hs
    have neg : h' y ≤ 0 := by
      have := (abs_le.1 hs).1
      simp only [hh']
      nlinarith
    rw [he, one, div_nonpos_iff] at neg
    rcases neg with h | h <;> linarith [h.1, h.2]
  · rw [l, one]
  · obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope h h' l co.continuousOn fun x _ => hd x
    have hs := step y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y - 1)] at hs
    have pos : 0 ≤ h' y := by
      have := (abs_le.1 hs).2
      simp only [hh']
      nlinarith
    rw [he, one, div_nonneg_iff] at pos
    rcases pos with h | h <;> linarith [h.1, h.2]

/-- One term of the sum, for the masses p = c (r - d) and r. -/
theorem term_le {a c p r d : ℝ} (ha : 2 ≤ a) (hc : 1 ≤ c) (p0 : 0 ≤ p) (r0 : 0 < r) (d0 : 0 ≤ d) (h : p + c * d = c * r) :
    p ^ a / r ^ (a - 1) + (a + a * (a - 1) * c ^ (a - 2) * (c - 1)) * r ≤
      r + (a + a * (a - 1) * c ^ (a - 2) * (c - 1)) * p + a ^ 2 / 2 * c ^ a * (d ^ 2 / r) := by
  have c0 : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨x, rfl⟩ : ∃ x, p = x * r := ⟨p / r, by field_simp⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e * r := ⟨d / r, by field_simp⟩
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left p0 r0
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left d0 r0
  have hx : x + c * e = c := mul_right_cancel₀ r0.ne' (by linear_combination h)
  have t := taylor ha hc x0 (by nlinarith [mul_nonneg c0.le e0])
  have e1 : (x * r) ^ a / r ^ (a - 1) = x ^ a * r := by
    rw [mul_rpow x0 r0.le, rpow_sub r0, rpow_one]
    have := (rpow_pos_of_pos r0 a).ne'
    field_simp
  have e2 : c ^ a = c ^ (a - 2) * c ^ 2 := by rw [← rpow_two, ← rpow_add c0]; congr 1; ring
  have K0 : 0 ≤ c ^ (a - 2) := rpow_nonneg c0.le _
  rw [e1, e2, show (e * r) ^ 2 / r = e ^ 2 * r by field_simp]
  generalize c ^ (a - 2) = K at *
  have s : (x - 1) ^ 2 ≤ (c * e) ^ 2 + 2 * (c - 1) * (x - 1) := by
    rw [show c * e = c - x by linarith]; nlinarith [sq_nonneg (c - 1)]
  have k0 : 0 ≤ a * (a - 1) / 2 * K := mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) K0
  have s1 := mul_le_mul_of_nonneg_left s k0
  have s2 : a * (a - 1) / 2 * K * (c * e) ^ 2 ≤ a ^ 2 / 2 * K * (c * e) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) K0) (sq_nonneg _)
  have s3 : x ^ a + (a + a * (a - 1) * K * (c - 1)) ≤ 1 + (a + a * (a - 1) * K * (c - 1)) * x + a ^ 2 / 2 * (K * c ^ 2) * e ^ 2 := by
    linarith
  linarith [mul_le_mul_of_nonneg_right s3 r0.le]

/-- If p is r less the deficit δ, scaled by c, the moment passes 1 by a second moment of the deficit. -/
theorem renyi_deficit {p r : PMF L} {δ : L → ℝ≥0∞} {a c : ℝ} (ha : 2 ≤ a) (hc : 1 ≤ c)
    (h : ∀ Z, p Z + .ofReal c * δ Z = .ofReal c * r Z) :
    renyi a p r ≤ 1 + .ofReal (a ^ 2 / 2 * c ^ a) * ∑' Z, δ Z ^ 2 / r Z := by
  have c0 : 0 < c := zero_lt_one.trans_le hc
  have c0' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c0).ne'
  set l := a + a * (a - 1) * c ^ (a - 2) * (c - 1) with hl
  have l0 : 0 ≤ l := add_nonneg (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (rpow_nonneg c0.le _))
    (by linarith))
  have C0 : 0 ≤ a ^ 2 / 2 * c ^ a := by positivity
  have key (Z) : p Z ^ a / r Z ^ (a - 1) + .ofReal l * r Z ≤ r Z + .ofReal l * p Z + .ofReal (a ^ 2 / 2 * c ^ a) * (δ Z ^ 2 / r Z) := by
    have hZ := h Z
    by_cases z : r Z = 0
    · rw [z, mul_zero, add_eq_zero] at hZ
      simp [z, hZ.1, show 0 < a by linarith]
    have dt : δ Z ≠ ⊤ := fun t => by
      rw [t, ENNReal.mul_top c0', add_top] at hZ
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (r.apply_ne_top Z) hZ.symm
    obtain ⟨x, x0, hx⟩ : ∃ x, 0 ≤ x ∧ p Z = .ofReal x := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (p.apply_ne_top Z)).symm⟩
    obtain ⟨y, y0, hy⟩ : ∃ x, 0 < x ∧ r Z = .ofReal x :=
      ⟨_, ENNReal.toReal_pos z (r.apply_ne_top Z), (ENNReal.ofReal_toReal (r.apply_ne_top Z)).symm⟩
    obtain ⟨d, d0, hd⟩ : ∃ x, 0 ≤ x ∧ δ Z = .ofReal x := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal dt).symm⟩
    rw [hx, hy, hd] at hZ ⊢
    rw [← ENNReal.ofReal_mul c0.le, ← ENNReal.ofReal_mul c0.le, ← ENNReal.ofReal_add x0 (by positivity),
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hZ
    rw [ENNReal.ofReal_rpow_of_nonneg x0 (by linarith), ENNReal.ofReal_rpow_of_pos y0, ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_pow d0, ← ENNReal.ofReal_div_of_pos y0, ← ENNReal.ofReal_mul l0, ← ENNReal.ofReal_mul l0, ← ENNReal.ofReal_mul C0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (term_le ha hc x0 y0 d0 hZ)
  have s := ENNReal.tsum_le_tsum key
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] at s
  rw [add_right_comm] at s
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 s

theorem one_sub_prod_le {T : Type} (s : Finset T) {u : T → ℝ} (u0 : ∀ i, 0 ≤ u i) (u1 : ∀ i, u i ≤ 1) :
    1 - ∏ i ∈ s, u i ≤ ∑ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have := prod_le_one₀ (s := s) (fun i _ => u0 i) fun i _ => u1 i
    rw [prod_insert hj, sum_insert hj]
    nlinarith [mul_nonneg (sub_nonneg.2 (u1 j)) (sub_nonneg.2 this)]

/-- The draw P i is the draw Q i kept with the chance u i, at the rate m i. The indices off A pay their largest ratio, and those in A
pay the second moment of their deficit given the sum. -/
theorem renyi_masked {T β : Type} [Fintype T] [DecidableEq T] [AddCommMonoid β] (P Q : T → PMF β) (u : T → β → ℝ) (m f N : T → ℝ)
    (A : Finset T) {a ξ : ℝ} (ha : 2 ≤ a) (u0 : ∀ i y, 0 ≤ u i y) (u1 : ∀ i y, u i y ≤ 1) (m0 : ∀ i, 0 < m i)
    (hP : ∀ i y, P i y = Q i y * .ofReal (u i y / m i)) (hf : ∀ i, -a * log (m i) ≤ f i) (hξ : ∑ i ∈ A, f i ≤ ξ)
    (hN : ∀ i ∈ A, condSq (pi Q) (fun y => ∑ j, y j) (fun y => .ofReal (1 - u i (y i))) ≤ .ofReal (N i ^ 2)) :
    renyi a ((fun y => ∑ j, y j) <$> pi P) ((fun y => ∑ j, y j) <$> pi Q) ≤
      .ofReal (exp (∑ i ∈ Aᶜ, f i + ∑ i ∈ A, Fintype.card T * a ^ 2 / 2 * exp ξ * N i ^ 2)) := by
  have a0 : 0 < a := by linarith
  have top (i y) : P i y ≤ .ofReal (m i)⁻¹ * Q i y := by
    rw [hP, mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by rw [← one_div]; exact div_le_div_of_nonneg_right (u1 i y) (m0 i).le)) _
  have m1 (i) : 1 ≤ (m i)⁻¹ := ENNReal.one_le_ofReal.1 (RatioLe.one_le (top i))
  have pw (s : Finset T) : (∏ i ∈ s, (m i)⁻¹) ^ a ≤ exp (∑ i ∈ s, f i) := by
    rw [← Real.finsetProd_rpow _ _ fun i _ => (inv_pos.2 (m0 i)).le, exp_sum]
    refine prod_le_prod₀ (fun i _ => rpow_nonneg (inv_pos.2 (m0 i)).le _) fun i _ => ?_
    rw [rpow_def_of_pos (inv_pos.2 (m0 i)), log_inv, exp_le_exp]
    linarith [hf i]
  set S : (T → β) → β := fun y => ∑ j, y j
  let P' : T → PMF β := fun i => if i ∈ A then P i else Q i
  set c := ∏ i ∈ A, (m i)⁻¹ with hc
  set K := ∏ i ∈ Aᶜ, (m i)⁻¹ with hK
  have c1 : 1 ≤ c := one_le_prod₀ fun i _ => m1 i
  have K0 : 0 ≤ K := prod_nonneg fun i _ => (inv_pos.2 (m0 i)).le
  have ratio : RatioLe (.ofReal K) (pi P) (pi P') := fun y => by
    rw [Subgaussian.pi_apply, Subgaussian.pi_apply, ← prod_mul_prod_compl A, ← prod_mul_prod_compl A fun i => P' i (y i), mul_left_comm, hK,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (inv_pos.2 (m0 i)).le, ← prod_mul_distrib]
    exact mul_le_mul' (prod_congr rfl fun i hi => by simp only [P', if_pos hi]).le
      (prod_le_prod' fun i hi => by simp only [P', if_neg (mem_compl.1 hi)]; exact top i _)
  have U0 (y : T → β) : 0 ≤ ∏ i ∈ A, u i (y i) := prod_nonneg fun i _ => u0 i _
  have U1 (y : T → β) : ∏ i ∈ A, u i (y i) ≤ 1 := prod_le_one₀ (fun i _ => u0 i _) fun i _ => u1 i _
  have mass (y : T → β) : pi P' y = pi Q y * (.ofReal c * .ofReal (∏ i ∈ A, u i (y i))) := by
    rw [Subgaussian.pi_apply, Subgaussian.pi_apply, ← prod_mul_prod_compl A, ← prod_mul_prod_compl A fun i => Q i (y i), mul_right_comm,
      ← ENNReal.ofReal_mul (zero_le_one.trans c1), hc, ← prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (inv_pos.2 (m0 i)).le (u0 i _), ← prod_mul_distrib]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp only [P', if_pos hi, hP, div_eq_inv_mul])
      (prod_congr rfl fun i hi => by simp only [P', if_neg (mem_compl.1 hi)])
  have split (Z) : (S <$> pi P') Z + .ofReal c * part (pi Q) S (fun y => .ofReal (1 - ∏ i ∈ A, u i (y i))) Z = .ofReal c * (S <$> pi Q) Z := by
    have e : (S <$> pi P') Z = .ofReal c * part (pi Q) S (fun y => .ofReal (∏ i ∈ A, u i (y i))) Z := by
      rw [map_eq_mean, ← part_mul, part, mean, mean]
      exact tsum_congr fun y => by rw [mass]; ring
    rw [e, ← mul_add, ← part_add, ← part_one]
    congr 2
    funext y
    rw [← ENNReal.ofReal_add (U0 y) (sub_nonneg.2 (U1 y)), add_sub_cancel, ENNReal.ofReal_one]
  have core := renyi_deficit ha c1 split
  have second : condSq (pi Q) S (fun y => .ofReal (1 - ∏ i ∈ A, u i (y i))) ≤ .ofReal (Fintype.card T * ∑ i ∈ A, N i ^ 2) := by
    refine (condSq_mono (G := fun y => ∑ i ∈ A, .ofReal (1 - u i (y i))) fun y => ?_).trans ((condSq_sum_le A _).trans ?_)
    · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (u1 i _)]
      exact ENNReal.ofReal_le_ofReal (one_sub_prod_le A (fun i => u0 i _) fun i => u1 i _)
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      exact mul_le_mul' (Nat.cast_le.2 (card_le_univ A)) (sum_le_sum hN)
  have B0 : 0 ≤ (Fintype.card T : ℝ) * ∑ i ∈ A, N i ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have C0 : 0 ≤ a ^ 2 / 2 * c ^ a := by positivity
  have inner : renyi a (S <$> pi P') (S <$> pi Q) ≤ .ofReal (exp (∑ i ∈ A, Fintype.card T * a ^ 2 / 2 * exp ξ * N i ^ 2)) := by
    refine core.trans ((add_le_add_right (mul_le_mul_right second _) _).trans ?_)
    rw [← ENNReal.ofReal_mul C0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg C0 B0), add_comm]
    refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add_left ?_ 1) (add_one_le_exp _))
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((pw A).trans (exp_le_exp.2 hξ)) (by positivity : 0 ≤ a ^ 2 / 2)) B0
    linarith
  calc renyi a (S <$> pi P) (S <$> pi Q) ≤ .ofReal (K ^ a) * renyi a (S <$> pi P') (S <$> pi Q) := by
        rw [renyi, renyi, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun Z => ?_
        rw [← mul_div_assoc, ← ENNReal.ofReal_rpow_of_nonneg K0 a0.le, ← ENNReal.mul_rpow_of_nonneg _ _ a0.le]
        exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (ratio.map S Z) a0.le) _
    _ ≤ _ := by
        rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pw Aᶜ)) inner
end EarnedNearer
