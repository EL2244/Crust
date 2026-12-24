import LowerBounds.Leak.Proof.ReuseGauss.Count
/-! # Shared Gaussian nonces: witnesses and controls

A Gaussian test that also checks the size of the response is exactly free of the key, so it meets the premises of `Shows`.
On one coefficient with correlation 1/2 the pair then tells the keys 0 and 1 apart, and 32,000 pairs give the key.
Controls: independent nonces leak nothing, tests that never accept show nothing, tests that are not free of the key one
by one can hide the key in the pair, and least squares fails on noise that is not centred. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Leak.Gauss.Witness
open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal

section Inside
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Set (ι → ℝ)}

/-- The test `a`, which also refuses each response outside `B`. -/
def inside (B : Set (ι → ℝ)) (a : (ι → ℝ) → ℝ≥0∞) (u : ι → ℝ) : (ι → ℝ) → ℝ≥0∞ := ((· + u) ⁻¹' B).indicator a

theorem inside_isTest (hB : MeasurableSet B) {a : (ι → ℝ) → ℝ≥0∞} (ha : IsTest a) (u : ι → ℝ) : IsTest (inside B a u) :=
  ⟨ha.1.indicator (measurable_add_const u hB), fun y => (Set.indicator_le_self _ _ y).trans (ha.2 y)⟩

theorem once_inside (hB : MeasurableSet B) (p : Measure (ι → ℝ)) (a : (ι → ℝ) → ℝ≥0∞) (u : ι → ℝ) :
    once p (inside B a u) u = (once p a u).restrict B := by
  have h := measurable_add_const u hB
  rw [once, once, inside, withDensity_indicator h, ← restrict_withDensity h,
    Measure.restrict_map (measurable_add_const u) hB]

theorem twice_inside (hB : MeasurableSet B) (p : Measure ((ι → ℝ) × (ι → ℝ))) (a₁ a₂ : (ι → ℝ) → ℝ≥0∞) (u₁ u₂ : ι → ℝ) :
    twice p (inside B a₁ u₁) (inside B a₂ u₂) u₁ u₂ = (twice p a₁ a₂ u₁ u₂).restrict (B ×ˢ B) := by
  have h := measurable_shift u₁ u₂ (hB.prod hB)
  have e : (fun y : (ι → ℝ) × (ι → ℝ) => inside B a₁ u₁ y.1 * inside B a₂ u₂ y.2) =
      ((fun y : (ι → ℝ) × (ι → ℝ) => (y.1 + u₁, y.2 + u₂)) ⁻¹' B ×ˢ B).indicator fun y => a₁ y.1 * a₂ y.2 := by
    funext y
    by_cases h₁ : y.1 + u₁ ∈ B <;> by_cases h₂ : y.2 + u₂ ∈ B <;> simp [inside, h₁, h₂]
  rw [twice, twice, e, withDensity_indicator h, ← restrict_withDensity h,
    Measure.restrict_map (measurable_shift u₁ u₂) (hB.prod hB)]

/-- Gaussian rejection with a check that keeps the response where the test does not clip is exactly free of the key. -/
theorem checked_keyFree (hB : MeasurableSet B) {M : ℝ} (hM : 0 < M) {u : ι → ℝ} (h : B ⊆ unclipped M u) :
    once (normal ι) (inside B (gaussTest M u) u) u = (ENNReal.ofReal (1 / M) • normal ι).restrict B := by
  rw [once_inside hB, ← once_tilt hM u]
  exact restrict_congr _ (measurable_add_const u) hB fun y hy => gaussTest_eq hM (h hy)

/-- **Control.** With independent nonces the pair is the product of the two responses, for all tests. So it is free of
the key if they are. -/
theorem independent_free {a₁ a₂ : (ι → ℝ) → ℝ≥0∞} (h₁ : IsTest a₁) (h₂ : IsTest a₂) (u₁ u₂ : ι → ℝ) :
    twice (nonces 0) a₁ a₂ u₁ u₂ = (once (nonces 0).fst a₁ u₁).prod (once (nonces (0 : Matrix ι ι ℝ)).snd a₂ u₂) := by
  obtain ⟨c, -, h⟩ := nonces_ratio (K := (0 : Matrix ι ι ℝ)) fun x hx => by simpa using sq_pos' hx
  have e : ratio (0 : Matrix ι ι ℝ) c = fun _ => ENNReal.ofReal c := by
    funext z
    simp [ratio, gap, cov, fromBlocks_one]
  rw [e, withDensity_const] at h
  have h1 : ENNReal.ofReal c = 1 := by simpa using (congrArg (· Set.univ) h).symm
  rw [h1, one_smul] at h
  exact (pair_holds _ _ 1 a₁ a₂ u₁ u₂ measurable_const h₁ h₂ (by rw [withDensity_one]; exact h)).trans withDensity_one

theorem gram_smul (Q : ℕ) (a : ℝ) : gram (fun _ : Fin Q => a • (1 : Matrix ι ι ℝ)) = (Q * a ^ 2) • 1 := by
  simp only [gram, transpose_smul, transpose_one, smul_mul_smul_comm, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, sq]

theorem inv_smul_one {a : ℝ} (h : a ≠ 0) : (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • 1 :=
  inv_eq_left_inv (by simp [smul_smul, h])

/-- Standard Gaussian noise meets the premise of `LeastSquares` at width 1, with equality. -/
theorem normal_subGaussian (θ : ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (θ ⬝ᵥ y)) ∂normal ι = ENNReal.ofReal (exp (1 ^ 2 * (θ ⬝ᵥ θ) / 2)) := by
  rw [normal_mgf, one_pow, one_mul]

/-- **Control.** If the noise is always 1, least squares is wrong however many attempts are seen. -/
theorem centred_needed {Q : ℕ} (hQ : Q ≠ 0) (s : ι → ℤ) :
    estimate (fun _ : Fin Q => (1 : ℝ) • (1 : Matrix ι ι ℝ)) (fun _ => 1 + fun i => (s i : ℝ)) = 1 + s := by
  have h : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hQ
  funext i
  rw [estimate, gram_smul, inv_smul_one (by simpa using h)]
  simp [smul_mulVec, mul_add, h]

end Inside

/-! ## One coefficient, correlation 1/2 -/

/-- The cross-covariance. -/
def half : Matrix Unit Unit ℝ := (1 / 2 : ℝ) • 1
/-- Responses of size at most 1/2. -/
def box : Set (Unit → ℝ) := Set.univ.pi fun _ => Set.Icc (-(1 / 2)) (1 / 2)

theorem half_contracts : Contracts half := contracts_smul (by norm_num [abs_lt])
theorem measurable_box : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem normal_box : normal Unit box ≠ 0 := by
  rw [normal, box, Measure.pi_pi, Finset.prod_ne_zero_iff]
  intro _ _ h
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  norm_num at this

/-- With the constant 3 the test does not clip at `z` once `u² / 2 - z u ≤ 1`. -/
theorem mem_unclipped {u z : Unit → ℝ} (h : u () ^ 2 / 2 - z () * u () ≤ 1) : z ∈ unclipped 3 u := by
  have h1 : rho z ≤ exp 1 * rho (z - u) := by
    rw [rho, rho, ← exp_add, exp_le_exp]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply]
    show -(z () * z ()) / 2 ≤ 1 + -((z () - u ()) * (z () - u ())) / 2
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (rho_pos _).le)

/-- The checked Gaussian test under the key `k`, for the challenge 1. -/
def test (k : Unit → ℝ) : (Unit → ℝ) → ℝ≥0∞ := inside box (gaussTest 3 k) k

theorem test_isTest (k : Unit → ℝ) : IsTest (test k) := inside_isTest measurable_box (gaussTest_isTest _ _) _

theorem once_test {k : Unit → ℝ} (hk : k = 0 ∨ k = 1) :
    once (normal Unit) (test k) k = (ENNReal.ofReal (1 / 3) • normal Unit).restrict box := by
  refine checked_keyFree measurable_box (by norm_num) fun z hz => mem_unclipped ?_
  have := (hz () trivial).1
  rcases hk with rfl | rfl
  · simp
  · simp only [Pi.one_apply]
    linarith

/-- **Witness.** Under the keys 0 and 1 each accepted response is the same, with a positive pass rate, and the pairs
differ, also once both tests have accepted. -/
theorem pair_leaks :
    once (nonces half).fst (test 0) 0 = once (nonces half).fst (test 1) 1 ∧
    once (nonces half).snd (test 0) 0 = once (nonces half).snd (test 1) 1 ∧
    once (nonces half).fst (test 0) 0 ≠ 0 ∧ once (nonces half).snd (test 0) 0 ≠ 0 ∧
    ∀ r : ℝ≥0∞, twice (nonces half) (test 0) (test 0) 0 0 ≠ r • twice (nonces half) (test 1) (test 1) 1 1 := by
  have e : once (normal Unit) (test 0) 0 = once (normal Unit) (test 1) 1 := by
    rw [once_test (.inl rfl), once_test (.inr rfl)]
  have n : once (normal Unit) (test 0) 0 ≠ 0 := by
    rw [once_test (.inl rfl), Ne, Measure.restrict_eq_zero]
    simp [normal_box]
  have f := nonces_fst half_contracts
  have g := nonces_snd half_contracts
  refine ⟨f ▸ e, g ▸ e, f ▸ n, g ▸ n, fun r h => ?_⟩
  have h1 := (shows_holds Unit Unit half 1 1 test test 0 1 r half_contracts test_isTest test_isTest
    (by simpa [f] using e) (by simpa [g] using e) (by simpa [f] using n) (by simpa [g] using n) (by simpa using h)).1
  simpa [half, smul_mulVec] using congrFun h1 ()

/-- **Control.** Tests that never accept meet all premises of `Shows` but the positive pass rate, and the conclusion
fails. -/
theorem pass_needed : IsTest (0 : (Unit → ℝ) → ℝ≥0∞) ∧
    (∀ p u u', once p (0 : (Unit → ℝ) → ℝ≥0∞) u = once p 0 u') ∧
    twice (nonces half) 0 0 0 0 = (1 : ℝ≥0∞) • twice (nonces half) 0 0 1 1 ∧ half *ᵥ (1 : Matrix Unit Unit ℝ) *ᵥ (0 - 1) ≠ 0 := by
  refine ⟨⟨measurable_const, fun _ => zero_le_one⟩, fun p u u' => by simp [once], by simp [twice], fun h => ?_⟩
  simpa [half, smul_mulVec] using congrFun h ()

/-- A test that removes two thirds of its session's shift. -/
def partTest (k : Unit → ℝ) : (Unit → ℝ) → ℝ≥0∞ := inside box (gaussTest 3 ((2 / 3 : ℝ) • k)) k

theorem twice_partTest {k : Unit → ℝ} (hk : k = 0 ∨ k = 1) : ∃ b : ℝ≥0∞, b ≠ 0 ∧ b ≠ ∞ ∧
    twice (nonces half) (partTest k) (partTest k) k k = b • (nonces half).restrict (box ×ˢ box) := by
  set w := (2 / 3 : ℝ) • k with hw
  refine ⟨ENNReal.ofReal (exp (w ⬝ᵥ half *ᵥ w) / (3 * 3)), by simp [exp_pos], ENNReal.ofReal_ne_top, ?_⟩
  have h1 := congrArg (Measure.map fun z : (Unit → ℝ) × (Unit → ℝ) => (z.1 + (k - w), z.2 + (k - w)))
    (twice_tilt half_contracts (M₁ := 3) (M₂ := 3) (by norm_num) (by norm_num) w w)
  have e1 : -(half *ᵥ w) + (k - w) = 0 := by
    funext i
    simp [half, hw, smul_mulVec]
    ring
  have e2 : -(halfᵀ *ᵥ w) + (k - w) = 0 := by rwa [show halfᵀ = half by simp [half]]
  rw [twice, Measure.map_smul _ (measurable_shift _ _).aemeasurable, gaussPair_shift half_contracts, Measure.map_map (measurable_shift _ _) (measurable_shift _ _),
    Measure.map_map (measurable_shift _ _) (measurable_shift _ _)] at h1
  simp only [Function.comp_def, add_assoc, add_sub_cancel, e1, e2, add_zero, Measure.map_id'] at h1
  have hc (y : Unit → ℝ) (hy : y + k ∈ box) : gaussTest 3 w y = tilt 3 w y := by
    refine gaussTest_eq (by norm_num) (mem_unclipped ?_)
    have := (hy () trivial).1
    rcases hk with rfl | rfl <;> simp [hw] at this ⊢ <;> linarith
  rw [partTest, twice_inside measurable_box, ← Measure.restrict_smul, ← h1]
  exact restrict_congr _ (measurable_shift k k) (measurable_box.prod measurable_box) fun y hy => by
    rw [hc _ hy.1, hc _ hy.2]

/-- **Control.** If the single responses need not be free of the key, tests can hide it in the pair: the accepted pairs
under the keys 0 and 1 agree up to a factor and have a positive mass. The leak has moved to the single responses. -/
theorem keyFree_needed : (∀ k, IsTest (partTest k)) ∧ twice (nonces half) (partTest 0) (partTest 0) 0 0 ≠ 0 ∧
    ∃ r : ℝ≥0∞, twice (nonces half) (partTest 0) (partTest 0) 0 0 =
      r • twice (nonces half) (partTest 1) (partTest 1) 1 1 := by
  obtain ⟨b, hb, -, h⟩ := twice_partTest (.inl rfl)
  obtain ⟨b', hb', hb'', h'⟩ := twice_partTest (.inr rfl)
  refine ⟨fun k => inside_isTest measurable_box (gaussTest_isTest _ _) _, ?_, b / b', ?_⟩
  · obtain ⟨c, hc, e⟩ := nonces_ratio half_contracts
    have hac : (nonces half).fst.prod (nonces half).snd ≪ nonces half := by
      conv_rhs => rw [e]
      exact withDensity_absolutelyContinuous' (measurable_ratio _ _).aemeasurable
        (Filter.Eventually.of_forall fun z => by simp [ratio, hc, exp_pos])
    rw [h]
    intro h0
    have h1 : nonces half (box ×ˢ box) = 0 := by
      simpa [hb] using congrArg (· Set.univ) h0
    simpa [nonces_fst half_contracts, nonces_snd half_contracts, normal_box] using hac h1
  · rw [h, h', smul_smul, ENNReal.div_mul_cancel hb' hb'']

/-- **Witness for the count.** Shifts of a tenth of the key, the constant 3 and correlation 1/2: from 32,000 accepted
pairs (up to `2^30`) the estimate is the key in `{-1, 0, 1}`, but for a chance of 1/1000. -/
theorem count_instance {Q : ℕ} (h₁ : 32000 ≤ Q) (h₂ : Q ≤ 2 ^ 30) (s : Unit → ℤ) (hs : |s ()| ≤ 1) :
    let C : Fin Q → Matrix Unit Unit ℝ := fun _ => (1 / 10 : ℝ) • 1
    accepted ((1 / 2 : ℝ) • 1) 3 C C (fun i => s i) {z | estimate C (fun j => -(1 / 2 : ℝ)⁻¹ • (z j).1) ≠ s} ≤
      ENNReal.ofReal (1 / 1000) := by
  intro C
  have hQ : (32000 : ℝ) ≤ Q := by exact_mod_cast h₁
  have hQ' : (Q : ℝ) ≤ 2 ^ 30 := by exact_mod_cast h₂
  have hlog : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).2 (by linarith [exp_one_lt_d9])
  have hexp (n : ℕ) : exp (-(n : ℝ)) ≤ (1 / 2.7) ^ n := by
    rw [exp_neg, ← exp_one_pow, one_div, inv_pow]
    gcongr
    linarith [exp_one_gt_d9]
  have ht : tail 3 (1 / 10) ≤ 1 / 2 ^ 40 := by
    have h : exp (-(log 3 - 3 * (1 / 10) ^ 2 / 2) ^ 2 / (2 * (1 / 10) ^ 2)) ≤ exp (-((48 : ℕ) : ℝ)) :=
      exp_le_exp.2 (by
        rw [div_le_iff₀ (by norm_num)]
        push_cast
        nlinarith)
    have := h.trans (hexp 48)
    unfold tail
    norm_num at this ⊢
    linarith
  have hs' : ((s () : ℝ)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    exact_mod_cast hs
  have hu (j : Fin Q) : (C j *ᵥ fun i => (s i : ℝ)) ⬝ᵥ (C j *ᵥ fun i => (s i : ℝ)) ≤ (1 / 10) ^ 2 := by
    simp only [C, smul_mulVec, one_mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
    show 1 / 10 * (s () : ℝ) * (1 / 10 * (s () : ℝ)) ≤ _
    nlinarith
  have hG : (Q : ℝ) * (1 / 10) ^ 2 ≠ 0 := by positivity
  refine (countScalar_holds Unit Unit Q (1 / 2) C C s 3 (1 / 10) (1 / 320) (by norm_num) (by norm_num [abs_lt])
    ⟨by norm_num, by norm_num, by linarith, ht.trans_lt (by norm_num), fun j => ⟨hu j, hu j⟩⟩ (by norm_num)
    (by rw [gram_smul]; simpa using hG) fun i => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [gram_smul, inv_smul_one hG]
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  · have hε0 : 0 ≤ tail 3 (1 / 10) := by unfold tail; positivity
    have hB := one_add_mul_le_pow (a := -tail 3 (1 / 10)) (by linarith [ht.trans (show (1 : ℝ) / 2 ^ 40 ≤ 1 by norm_num)]) Q
    have hq : (Q : ℝ) * tail 3 (1 / 10) ≤ 2 ^ 30 * (1 / 2 ^ 40) := by gcongr
    have h10 := hexp 10
    rw [← sub_eq_add_neg] at hB
    rw [div_le_iff₀ (by linarith), show -(1 / 2 : ℝ) ^ 2 / (8 * (1 / 320)) = -((10 : ℕ) : ℝ) by norm_num]
    simp only [Fintype.card_unique, Nat.cast_one, mul_one]
    norm_num at h10 hq hB ⊢
    linarith

end LowerBounds.Leak.Gauss.Witness
