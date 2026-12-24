import MoulinCores.Statement.Numbers
import MoulinCores.Proof.Table.Enclose

/-! # The table of the nonce in numbers -/
noncomputable section
namespace MoulinCores
open Common Common.Gauss Finset Real
open scoped ENNReal
set_option exponentiation.threshold 400

/-- A distribution by integer masses gives each point its share of the total. -/
theorem byMass_apply {n : ℕ} (w : Fin (n + 1) → ℕ) (h : ∑ j, w j ≠ 0) (j : Fin (n + 1)) :
    byMass w j = (w j : ℝ≥0∞) / (∑ j, w j : ℕ) := by
  have e : ∑' j, (w j : ℝ≥0∞) = (∑ j, w j : ℕ) := by rw [tsum_fintype, Nat.cast_sum]
  unfold byMass
  rw [dif_pos ⟨by rw [e]; exact_mod_cast h, by rw [e]; exact ENNReal.natCast_ne_top _⟩, PMF.normalize_apply, e, div_eq_mul_inv]
theorem mean_byMass {n : ℕ} (w : Fin (n + 1) → ℕ) (h : ∑ j, w j ≠ 0) (f : Fin (n + 1) → ℝ≥0∞) :
    mean (byMass w) f = ∑ j, (w j : ℝ≥0∞) / (∑ j, w j : ℕ) * f j := by
  rw [mean, tsum_fintype]; exact sum_congr rfl fun j _ => by rw [byMass_apply w h]

namespace Table
/-- The masses of the magnitudes 0 to 28, in units of `2^-65`. -/
def magList : List ℕ := [
  4906124097831534981, 9281989091950805321, 7857034136970382332, 5951429371379618775, 4033935830744061752,
  2446705760659625737, 1327943388748003401, 644944636321139691, 280291783531416402, 109004231237995362,
  37933367913119571, 11812573062083989, 3291642565348813, 820778344175092, 183140403382151,
  36566845863590, 6533349531867, 1044550264204, 149440341270, 19131605440,
  2191694602, 224674466, 20609737, 1691750, 124263,
  8167, 480, 25, 1]
/-- The mass of a magnitude, in units of `2^-65`. It is zero from 29 on. -/
def mag (m : ℕ) : ℕ := magList.getD m 0

theorem mag_checks : ∀ m < 32, m ≠ 0 → mag m * 2 ^ 134 ≤ fix m ∧ fix m + 1 < (mag m + 1) * 2 ^ 134 := by decide +kernel
theorem sum_mag : ∑ m : Fin 32, mag m = 2 ^ 65 := by decide +kernel
theorem mag_zero_iff : ∀ m : Fin 32, mag m = 0 ↔ 28 < m.val := by decide +kernel
theorem mag_of_lt {m : ℕ} (h : 28 < m) : mag m = 0 := List.getD_eq_default _ _ (by simp [magList]; omega)

theorem floor_mass {m : ℕ} (hm : m < 32) (h0 : m ≠ 0) : ⌊2 ^ 65 * (2 * (gauss 3 0 (m : ℤ)).toReal)⌋₊ = mag m := by
  obtain ⟨c1, c2⟩ := mag_checks m hm h0
  have c1 : (mag m : ℝ) * 2 ^ 134 ≤ fix m := by exact_mod_cast c1
  have c2 : (fix m : ℝ) + 1 < (mag m + 1) * 2 ^ 134 := by exact_mod_cast c2
  obtain ⟨g1, g2⟩ := gauss_fix (m := m) (by omega)
  rw [Nat.floor_eq_iff (mul_nonneg (by norm_num) (mul_nonneg zero_le_two ENNReal.toReal_nonneg))]
  generalize (gauss 3 0 (m : ℤ)).toReal = g at g1 g2 ⊢
  generalize (mag m : ℝ) = a at c1 c2 ⊢
  generalize (fix m : ℝ) = b at c1 c2 g1 g2
  have e : (2 : ℝ) ^ 200 * g = 2 ^ 65 * (2 * g) * 2 ^ 134 := by ring
  rw [e] at g1 g2
  exact ⟨le_of_mul_le_mul_right (c1.trans g1) (by positivity), lt_of_mul_lt_mul_right (g2.trans_lt c2) (by positivity)⟩
end Table
open Table

theorem magnitudes_eq (m : Fin 32) : magnitudes m = mag m := by
  have e (i : Fin 32) (hi : i ≠ 0) : ⌊2 ^ 65 * (2 * (gauss 3 0 (i.val : ℤ)).toReal)⌋₊ = mag i :=
    floor_mass i.2 fun h => hi (Fin.ext h)
  unfold magnitudes restAtZero
  split_ifs with h
  · rw [sum_congr rfl fun i hi => e i (mem_filter.1 hi).2, h]; decide +kernel
  · exact e m h
theorem sum_magnitudes : ∑ m, magnitudes m = 32 * 2 ^ 60 := by simp only [magnitudes_eq, sum_mag]; norm_num
theorem magnitudes_eq_zero (m : Fin 32) : magnitudes m = 0 ↔ 28 < m.val := by rw [magnitudes_eq]; exact mag_zero_iff m

/-- A mean over one place of a nonce. -/
theorem mean_entry (f : ℤ → ℝ≥0∞) : mean entry f = ∑ m ∈ range 29, (mag m : ℝ≥0∞) / 2 ^ 66 * (f m + f (-m)) := by
  have e : mean entry f = mean (byMass magnitudes) fun m => (f m.val + f (-m.val)) / 2 := by
    show mean (PMF.bind _ _) f = _
    rw [mean_bind]
    refine congrArg _ (funext fun m => ?_)
    show mean (PMF.bind _ _) f = _
    rw [mean_bind, mean_unif]
    have (x : ℤ) : mean (pure x : PMF ℤ) f = f x := mean_pure x f
    simp [this, add_comm]
  rw [e, mean_byMass _ (by rw [sum_magnitudes]; norm_num), sum_magnitudes]
  simp only [magnitudes_eq]
  rw [Fin.sum_univ_eq_sum_range (fun m => (mag m : ℝ≥0∞) / (32 * 2 ^ 60 : ℕ) * ((f m + f (-m)) / 2)) 32,
    ← sum_subset (range_mono (by norm_num : 29 ≤ 32)) fun m _ h => by rw [mag_of_lt (by simp at h; omega)]; simp]
  refine sum_congr rfl fun m _ => ?_
  have : ((32 * 2 ^ 60 : ℕ) : ℝ≥0∞)⁻¹ * 2⁻¹ = (2 ^ 66)⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← this]; ring

/-- The mass of a value of one place. -/
def mass (x : ℤ) : ℝ := mag x.natAbs / if x = 0 then 2 ^ 65 else 2 ^ 66
theorem mass_nonneg (x : ℤ) : 0 ≤ mass x := by unfold mass; split_ifs <;> positivity
theorem mass_neg (x : ℤ) : mass (-x) = mass x := by simp [mass]
theorem mass_of_lt {x : ℤ} (h : 28 < |x|) : mass x = 0 := by
  rw [← Int.natCast_natAbs] at h
  rw [mass, mag_of_lt (by omega)]; simp
theorem mass_pos {x : ℤ} (h : |x| ≤ 28) : 0 < mass x := by
  rw [← Int.natCast_natAbs] at h
  have : mag x.natAbs ≠ 0 := fun e => by have := (mag_zero_iff ⟨x.natAbs, by omega⟩).1 e; simp only at this; omega
  unfold mass; split_ifs <;> positivity

theorem entry_apply (x : ℤ) : entry x = .ofReal (mass x) := by
  rw [← mean_ind_eq, mean_entry]
  by_cases hx : x.natAbs < 29
  · rw [sum_eq_single x.natAbs (fun m _ h => by rw [ind_neg (by omega), ind_neg (by omega)]; simp) (by simp [hx])]
    have two : (2 : ℝ≥0∞) ^ 66 = .ofReal (2 ^ 66) := by rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [two, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity), mass]
    split_ifs with h
    · rw [ind_pos (by omega), ind_pos (by omega), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rcases Int.natAbs_eq x with e | e
      · rw [ind_pos e.symm, ind_neg (by omega)]; simp
      · rw [ind_neg (by omega), ind_pos e.symm]; simp
  · rw [mass_of_lt (by rw [← Int.natCast_natAbs]; omega), sum_eq_zero fun m hm => by
      have := mem_range.1 hm
      rw [ind_neg (by omega), ind_neg (by omega)]; simp]
    simp
theorem entry_toReal (x : ℤ) : (entry x).toReal = mass x := by rw [entry_apply, ENNReal.toReal_ofReal (mass_nonneg x)]
theorem entry_support {x : ℤ} : x ∈ entry.support ↔ |x| ≤ 28 := by
  rw [PMF.mem_support_iff, entry_apply, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun h => not_lt.1 fun e => h.ne' (mass_of_lt e), mass_pos⟩

/-- A mean of a real function over one place. -/
theorem mean_entry_real (f : ℤ → ℝ) (h : ∀ x, 0 ≤ f x) :
    mean entry (fun x => .ofReal (f x)) = .ofReal (∑ m ∈ range 29, (mag m : ℝ) / 2 ^ 66 * (f m + f (-m))) := by
  rw [mean_entry, ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (by positivity) (add_nonneg (h _) (h _))]
  refine sum_congr rfl fun m _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (h _) (h _), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num)]
  simp
theorem sum_mag_range : ∑ m ∈ range 29, (mag m : ℝ) = 2 ^ 65 := by
  have : ∑ m ∈ range 29, mag m = 2 ^ 65 := by decide +kernel
  exact_mod_cast this

/-- Off zero the table lies under the Gaussian. -/
theorem mass_le_gauss {x : ℤ} (h : x ≠ 0) : mass x ≤ (gauss 3 0 x).toReal := by
  by_cases hx : x.natAbs < 32
  · have := Nat.floor_le (a := 2 ^ 65 * (2 * (gauss 3 0 (x.natAbs : ℤ)).toReal)) (by positivity)
    rw [floor_mass hx (by omega), gauss_natAbs] at this
    rw [mass, if_neg h, div_le_iff₀ (by positivity)]; linarith
  · rw [mass_of_lt (by rw [← Int.natCast_natAbs]; omega)]; exact ENNReal.toReal_nonneg
theorem entry_le_gauss {x : ℤ} (h : x ≠ 0) : entry x ≤ gauss 3 0 x := by
  rw [entry_apply]; exact ENNReal.ofReal_le_of_le_toReal (mass_le_gauss h)

theorem table_apply (x : Vec 5 ℤ) : table x = ∏ i, entry (x i) := each_apply _ x
theorem table_real (x : Vec 5 ℤ) : table x = .ofReal (∏ i, mass (x i)) := by
  rw [table_apply, ENNReal.ofReal_prod_of_nonneg fun i _ => mass_nonneg _]; simp only [entry_apply]
theorem table_support {x : Vec 5 ℤ} : x ∈ table.support ↔ ∀ i, |x i| ≤ 28 := by
  simp only [PMF.mem_support_iff, table_apply, prod_ne_zero_iff, mem_univ, true_imp_iff, ← entry_support]
/-- The places are independent. -/
theorem mean_table_prod (f : Fin (5 * 256) → ℤ → ℝ≥0∞) : mean table (fun x => ∏ i, f i (x i)) = ∏ i, mean entry (f i) :=
  mean_each_prod _ f

end MoulinCores
