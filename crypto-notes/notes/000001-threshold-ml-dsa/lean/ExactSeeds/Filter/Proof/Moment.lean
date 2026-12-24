import Common.Tools.Renyi
import Common.Tools.StatDistBind
import Common.Tools.Given
import LowerBounds.Exact.Proof.Tuned
/-! # A measure under the real distribution with a small moment, and draws with caps -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common
open LowerBounds.Exact (law Plain law_bind law_pure)
open scoped BigOperators ENNReal
variable {V : Type}

theorem pow_div_le {r a s : ℝ≥0∞} (hs : s ≠ ⊤) (h : r ≤ a * s) : r ^ (256 : ℝ) / s ^ (255 : ℝ) ≤ a ^ 256 * s := by
  rw [show (256 : ℝ) = (256 : ℕ) by norm_num, show (255 : ℝ) = (255 : ℕ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
  refine ENNReal.div_le_of_le_mul ((pow_le_pow_left' h _).trans_eq ?_)
  rw [mul_pow, pow_succ' s 255, mul_assoc]
/-- The real masses `R` times the real chance `k'` of a kept draw are `R₀`. On accepted views `R₀` lies under the stock masses `T`. On the others it lies near
the masses `M₀` of the middle run, which lie under `U N₀`. The simulation `I` is `τ T` and `c N₀`. -/
theorem moment (R I : PMF V) (acc : V → Prop) (R₀ M₀ N₀ T U : V → ℝ≥0∞) {k k' τ c θ w e Z : ℝ≥0∞} (k0 : k ≠ 0) (k1 : k ≠ ⊤) (θ1 : 1 ≤ θ)
    (hR : ∀ v, k' * R v = R₀ v) (hk : k ≤ k' + w) (ha : ∀ v, acc v → R₀ v ≤ T v ∧ I v = τ * T v)
    (hn : ∀ v, ¬ acc v → M₀ v ≤ U v * N₀ v ∧ I v = c * N₀ v ∧ 1 ≤ U v) (hw : ∑' v, ind (¬ acc v) * (R₀ v - M₀ v) ≤ w) (hM : ∑' v, M₀ v ≤ k)
    (hT : ∀ v, T v ≠ ⊤) (hM' : ∀ v, M₀ v ≠ ⊤) (he : (k⁻¹ - τ) * ∑' v, T v + (1 - θ * c * k) ≤ e)
    (hZ : ∑' v, ind (¬ acc v) * ((U v ^ 256 - 1) * N₀ v) ≤ k * Z) :
    ∃ R' : V → ℝ≥0∞, (∀ v, R' v ≤ R v) ∧ 1 ≤ ∑' v, R' v + (2 * (w / k) + e) ∧ ∑' v, R' v ^ (256 : ℝ) / I v ^ (255 : ℝ) ≤ θ ^ 256 * (1 + Z) := by
  have kk : k⁻¹ * k = 1 := ENNReal.inv_mul_cancel k0 k1
  have ki : k⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 k0
  refine ⟨fun v => min (R v) (if acc v then I v else min (k⁻¹ * M₀ v) (θ * U v * I v)), fun _ => min_le_left _ _, ?_, ?_⟩
  · have point (v) : R v ≤ min (R v) (if acc v then I v else min (k⁻¹ * M₀ v) (θ * U v * I v)) + ((1 - k⁻¹ * k') * R v +
        (k⁻¹ * (ind (¬ acc v) * (R₀ v - M₀ v)) + ((k⁻¹ - τ) * T v + (1 - θ * c * k) * (k⁻¹ * M₀ v)))) := by
      rw [← tsub_le_iff_left, tsub_min]
      refine (tsub_le_tsub_add_tsub (b := k⁻¹ * R₀ v)).trans (add_le_add ?_ ?_)
      · rw [ENNReal.sub_mul fun _ _ => PMF.apply_ne_top _ _, one_mul, mul_assoc, hR]
      · split_ifs with h
        · refine le_add_left (le_add_right ?_)
          rw [ENNReal.sub_mul fun _ _ => hT v, (ha v h).2]
          exact tsub_le_tsub_right (mul_le_mul_right (ha v h).1 _) _
        · refine (tsub_le_tsub_add_tsub (b := k⁻¹ * M₀ v)).trans (add_le_add ?_ (le_add_left ?_))
          · rw [ind_pos h, one_mul, ENNReal.mul_sub fun _ _ => ki]
          · rw [tsub_min, ENNReal.sub_mul fun _ _ => ENNReal.mul_ne_top ki (hM' v), one_mul, (hn v h).2.1]
            refine tsub_le_tsub_left ?_ _
            rw [mul_assoc (θ * c), ← mul_assoc k, mul_comm k, kk, one_mul, mul_mul_mul_comm θ (U v), mul_assoc θ c]
            exact (mul_le_mul_right (mul_le_mul_right (hn v h).1 _) _).trans_eq (by ring)
    refine (R.tsum_coe.symm.trans_le (ENNReal.tsum_le_tsum point)).trans ?_
    simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    rw [two_mul, add_assoc, div_eq_mul_inv, mul_comm w]
    refine add_le_add_right (add_le_add ?_ (add_le_add (mul_le_mul_right hw _) (le_trans (add_le_add_right ?_ _) he))) _
    · rw [tsub_le_iff_left, ← mul_add, ← kk]; exact mul_le_mul_right hk _
    · exact mul_le_of_le_one_right' ((mul_le_mul_right hM _).trans_eq kk)
  · have θp : 1 ≤ θ ^ 256 := one_le_pow₀ θ1
    have point (v) : min (R v) (if acc v then I v else min (k⁻¹ * M₀ v) (θ * U v * I v)) ^ (256 : ℝ) / I v ^ (255 : ℝ) ≤
        θ ^ 256 * (I v + k⁻¹ * (ind (¬ acc v) * ((U v ^ 256 - 1) * N₀ v))) := by
      split_ifs with h
      · refine (pow_div_le (a := 1) (PMF.apply_ne_top _ _) ((min_le_right _ _).trans_eq (one_mul _).symm)).trans ?_
        rw [one_pow]; exact mul_le_mul' θp le_self_add
      obtain ⟨h1, h2, h3⟩ := hn v h
      have u (z : ℝ≥0∞) : U v ^ 256 * z ≤ z + (U v ^ 256 - 1) * z := by
        conv_lhs => rw [← add_tsub_cancel_of_le (one_le_pow₀ h3 : 1 ≤ U v ^ 256), add_mul, one_mul]
      rw [ind_pos h, one_mul, mul_left_comm k⁻¹]
      rcases le_total c k⁻¹ with l | l
      · refine (pow_div_le (PMF.apply_ne_top _ _) ((min_le_right _ _).trans (min_le_right _ _))).trans ?_
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_right ((u _).trans (add_le_add_right (mul_le_mul_right (h2 ▸ mul_le_mul_left l _) _) _)) _
      · have n : k⁻¹ * N₀ v ≤ I v := h2 ▸ mul_le_mul_left l _
        refine (ENNReal.div_le_div_left (ENNReal.rpow_le_rpow n (by norm_num)) _).trans ((pow_div_le (a := U v)
          (ne_top_of_le_ne_top (PMF.apply_ne_top _ _) n) ((min_le_right _ _).trans ((min_le_left _ _).trans
            ((mul_le_mul_right h1 _).trans_eq (mul_left_comm ..))))).trans ?_)
        exact ((u _).trans (add_le_add_left n _)).trans (le_mul_of_one_le_left' θp)
    refine (ENNReal.tsum_le_tsum point).trans ?_
    simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe]
    exact mul_le_mul_right (add_le_add_right ((mul_le_mul_right hZ _).trans_eq (by rw [← mul_assoc, kk, one_mul])) _) _

/-! ## Caps -/

theorem excess_first (p p' : Plain (Option V)) (n : ℕ) : excess (law (firstSome p n)) (law (firstSome p' n)) ≤ n * excess (law p) (law p') := by
  induction n with
  | zero => simp [firstSome]
  | succ n ih =>
    rw [firstSome, firstSome, law_bind, law_bind, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine excess_bind_le_add _ _ fun o _ => ?_
    cases o
    · exact ih
    · exact (excess_self _).trans_le zero_le
theorem some_add_none (p : PMF (Option V)) : p.toOuterMeasure {o | o ≠ none} + p none = 1 := by
  rw [← event_compl p {o | o ≠ none}, ← PMF.toOuterMeasure_apply_singleton]
  congr 2; ext; simp
theorem excess_cap (p : Plain (Option V)) (h : law p none ≠ 1) (n : ℕ) :
    excess (given (law p) (· ≠ none)) (law (firstSome p n)) ≤ law p none ^ n := by
  have s := some_add_none (law p)
  have P0 : (law p).toOuterMeasure {o | o ≠ none} ≠ 0 := fun z => h (by rwa [z, zero_add] at s)
  have geo : (law p).toOuterMeasure {o | o ≠ none} * ∑ j ∈ range n, law p none ^ j + law p none ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, pow_succ', add_assoc, ← add_mul, s, one_mul, ih]
  refine (ENNReal.tsum_le_tsum (g := fun o => law p none ^ n * given (law p) (· ≠ none) o) fun o => ?_).trans ?_
  · rw [tsub_le_iff_left, given_apply P0]
    cases o with
    | none => simp
    | some v =>
      rw [if_pos (Option.some_ne_none v), LowerBounds.Exact.first_some_eq]
      refine le_of_eq ?_
      conv_lhs => rw [← one_mul (_ * _), ← geo, add_mul, mul_comm ((law p).toOuterMeasure _), mul_mul_mul_comm,
        ENNReal.mul_inv_cancel P0 (event_ne_top _ _), mul_one]
  · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
end ExactSeeds.Filter.Proof
