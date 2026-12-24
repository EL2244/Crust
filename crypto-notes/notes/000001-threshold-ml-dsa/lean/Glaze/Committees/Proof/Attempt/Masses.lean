import Glaze.Committees.Statement.Attempt
import Glaze.Committees.Proof.Test
/-! # The masses of the ideal law fit under the weight -/
noncomputable section
namespace Glaze.Committees
open Classical Common Finset Function Real Ogive
open scoped ENNReal
variable {ρ : Row} {τ : Test} {h : ℕ} {n' : ℤ}

theorem tsum_mean {α ι : Type} (p : PMF α) (g : ι → α → ℝ≥0∞) : ∑' i, mean p (g i) = mean p fun a => ∑' i, g i a := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem geometric (ρ : Row) (N : ℕ) (m : ℤ) {a : ℝ} (a0 : 0 ≤ a) :
    ∑' v : ℤ, (if 0 ≤ v ∧ v < N then ENNReal.ofReal ((1 - ρ.ϱ) * ρ.ϱ ^ (v + m) * a) else 0) = .ofReal ((1 - ρ.ϱ ^ N) * ρ.ϱ ^ m * a) := by
  have r0 := ρ.ϱ_pos; have r1 := sub_pos.2 ρ.ϱ_lt_one
  rw [tsum_eq_sum (s := (range N).image (↑)) fun v hv => if_neg fun c => hv (mem_image.2 ⟨v.toNat, mem_range.2 (by omega), by omega⟩),
    sum_image fun _ _ _ _ e => Nat.cast_injective e, sum_congr rfl fun i hi => if_pos ⟨by omega, by exact_mod_cast mem_range.1 hi⟩,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp only [zpow_add₀ r0.ne', zpow_natCast, ← mul_assoc, ← sum_mul, ← mul_sum, mul_neg_geom_sum]
theorem ideal_at {k : ℕ} (l : k < 2 ^ ρ.g * τ.chain) : ideal ρ τ k = .ofReal ((1 - ρ.ϱ) * ρ.ϱ ^ k) := by rw [masses, if_pos l, one_mul]
theorem mean_at (p : PMF ℕ) (m v : ℤ) : mean p (fun E => ind (E - m = v)) = if 0 ≤ v + m then p (v + m).toNat else 0 := by
  split_ifs with c
  · rw [← mean_ind_eq]; exact mean_congr _ fun E _ => ind_congr (by omega)
  · exact (mean_ind_eq_zero ..).2 fun E _ => by omega
theorem below_chain (R : Ranged ρ τ) {m v : ℤ} (r : τ.InRange m) (i : τ.Inside v) (c : 0 ≤ v + m) : (v + m).toNat < 2 ^ ρ.g * τ.chain := by
  have := R.2.1; have := r.2; have := i.2
  zify; rw [Int.toNat_of_nonneg c]; linarith
/-- The masses at one total m. -/
theorem fit_at (R : Ranged ρ τ) (m : ℤ) : ∑' v : ℤ, (if τ.Inside v then ENNReal.ofReal ((1 - ρ.ϱ) * ρ.ϱ ^ (v + m))
    else mean (ideal ρ τ) fun E => ind (E - m = v ∧ τ.InRange m)) ≤ 1 + .ofReal (ρ.ϱ ^ m - 1) := by
  have r0 := ρ.ϱ_pos; have z := zpow_pos r0 m
  by_cases r : τ.InRange m
  · refine (ENNReal.tsum_le_tsum (g := fun v => mean (ideal ρ τ) (fun E => ind (E - m = v)) +
      if 0 ≤ v ∧ v < (-m).toNat then .ofReal ((1 - ρ.ϱ) * ρ.ϱ ^ (v + m) * 1) else 0) fun v => ?_).trans ?_
    · by_cases i : τ.Inside v
      · rw [if_pos i, mean_at, mul_one]
        by_cases c : 0 ≤ v + m
        · rw [if_pos c, ideal_at (below_chain R r i c), ← zpow_natCast, Int.toNat_of_nonneg c]; exact le_self_add
        · rw [if_pos (c := _ ∧ _) ⟨i.1, by omega⟩]; exact le_add_self
      · rw [if_neg i]; exact le_add_right (mean_ind_mono _ fun _ _ => And.left)
    rw [ENNReal.tsum_add, geometric _ _ _ zero_le_one, tsum_mean, mul_one]
    refine add_le_add (mean_le _ fun E _ => ?_) ?_
    · rw [tsum_eq_single (E - m : ℤ) fun v hv => ind_neg (Ne.symm hv), ind_pos rfl]
    · rcases le_total 0 m with s | s
      · rw [show (-m).toNat = 0 by omega]; simp
      · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_mul, ← zpow_add₀ r0.ne', neg_add_cancel, zpow_zero, one_mul]
  · refine (ENNReal.tsum_le_tsum (g := fun v : ℤ => if 0 ≤ v ∧ v < τ.W then .ofReal ((1 - ρ.ϱ) * ρ.ϱ ^ (v + m) * 1) else 0) fun v => ?_).trans ?_
    · by_cases i : τ.Inside v
      · rw [if_pos i, if_pos (c := _ ∧ _) i, mul_one]
      · rw [if_neg i]; simp [r]
    rw [geometric _ _ _ zero_le_one, mul_one, add_comm, ← Row.split_one z.le]
    exact le_add_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left z.le (sub_le_self _ (pow_pos r0 _).le)))
theorem onWindow_eq (v : ℤ) : onWindow ρ h n' v = (1 - ρ.ϱ) * ρ.pass h (v + n') := by rw [onWindow, Row.pass, mul_assoc]
theorem offWindow_eq (v : ℤ) : ENNReal.ofReal (offWindow ρ τ h n' v) =
    mean (ρ.normalCount h) fun n => mean (ideal ρ τ) fun E => ind (E - (n' + n) = v ∧ τ.InRange (n' + n)) := by
  rw [offWindow, chance, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_comm]
  simp only [mean_bind', mean_pure', sub_sub, add_comm n']
theorem mass_nonneg (v : ℤ) : 0 ≤ mass ρ τ h n' v := by
  unfold mass; split_ifs
  · rw [onWindow_eq]; exact mul_nonneg (sub_pos.2 ρ.ϱ_lt_one).le (ρ.pass_pos _ _).le
  · exact ENNReal.toReal_nonneg
theorem masses_le (R : Ranged ρ τ) : ∑' v, ENNReal.ofReal (mass ρ τ h n' v) ≤ .ofReal (ρ.weight h n') := by
  have e (v : ℤ) : ENNReal.ofReal (mass ρ τ h n' v) = mean (ρ.normalCount h) fun n => if τ.Inside v then .ofReal ((1 - ρ.ϱ) * ρ.ϱ ^ (v + (n' + n)))
      else mean (ideal ρ τ) fun E => ind (E - (n' + n) = v ∧ τ.InRange (n' + n)) := by
    unfold mass; split_ifs
    · simp only [onWindow_eq, ENNReal.ofReal_mul (sub_pos.2 ρ.ϱ_lt_one).le, mean_mul, ← add_assoc, ρ.mean_pow]
    · exact offWindow_eq v
  simp only [e]
  rw [tsum_mean, ρ.weight_eq, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ρ.over_ne_top _ _), ENNReal.ofReal_one,
    add_comm, ← mean_add_const]
  exact mean_mono _ fun n _ => (fit_at R _).trans_eq (add_comm ..)
theorem shown_some (R : Ranged ρ τ) (v : ℤ) : shownLaw ρ τ h n' (some v) = .ofReal (mass ρ τ h n' v / ρ.weight h n') := by
  have w := zero_lt_one.trans_le (ρ.one_le_weight h n')
  refine RimeCapped.partly_some ?_ v
  simp only [ENNReal.ofReal_div_of_pos w]
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact (mul_le_mul_left (masses_le R) _).trans (ENNReal.mul_inv_le_one _)
theorem rate_mean : mean (shownLaw ρ τ h n') (fun v => ind (∃ x ∈ v, τ.Inside x)) = .ofReal (rate ρ τ h n') := by
  rw [rate, chance, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
theorem rate_eq (R : Ranged ρ τ) : rate ρ τ h n' = (1 - ρ.ϱ ^ τ.W) * ρ.rate h n' := by
  have w := zero_lt_one.trans_le (ρ.one_le_weight h n')
  have p := ρ.pass_pos h n'
  have l : 0 ≤ 1 - ρ.ϱ ^ τ.W := sub_nonneg.2 (pow_le_one₀ ρ.ϱ_pos.le ρ.ϱ_lt_one.le)
  have := geometric ρ τ.W n' (a := exp (-(h * ρ.Λ / 3)) / ρ.weight h n') (by positivity)
  rw [rate, chance, ← mean_ind, RimeCapped.mean_option, ind_neg (by simp), mul_zero, zero_add, Row.rate,
    ← ENNReal.toReal_ofReal (mul_nonneg l (div_pos p w).le), Row.pass, mul_div_assoc, ← mul_assoc, ← this]
  refine congrArg _ (tsum_congr fun v => ?_)
  rw [shown_some R, mass]
  by_cases i : τ.Inside v
  · rw [if_pos i, if_pos (c := _ ∧ _) i, ind_pos ⟨v, rfl, i⟩, mul_one, onWindow, mul_div_assoc]
  · rw [if_neg (c := _ ∧ _) i, ind_neg (by simpa using i), mul_zero]
theorem massesFit : MassesFit := fun _ _ R _ _ => ⟨masses_le R, shown_some R, rate_eq R⟩
theorem rate_mem : 0 ≤ rate ρ τ h n' ∧ rate ρ τ h n' ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_le_one.1 (rate_mean.ge.trans (mean_ind_le_one _ _))⟩
theorem rate_anti (R : Ranged ρ τ) : Antitone (rate ρ τ h) := fun a b l => by
  rw [rate_eq R, rate_eq R]
  exact mul_le_mul_of_nonneg_left (ρ.rate_anti h l) (sub_nonneg.2 (pow_le_one₀ ρ.ϱ_pos.le ρ.ϱ_lt_one.le))
end Glaze.Committees
