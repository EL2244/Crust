import MoulinCores.Proof.Table.Tails
import Common.Tools.Norm

/-! # The total of the tilted table, from the first four even moments of a place -/
noncomputable section
namespace MoulinCores
open Common Common.Gauss Finset Real Table
open scoped ENNReal

theorem le_cosh (z : ℝ) : 1 + z ^ 2 / 2 + z ^ 4 / 24 + z ^ 6 / 720 + z ^ 8 / 40320 ≤ cosh z := by
  have := sum_le_hasSum (range 5) (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh z)
  norm_num [sum_range_succ, Nat.factorial] at this
  linarith

/-- The even moments of a place are nearly those of a normal value of variance 9. -/
theorem moments_nat : 999999999999999989 * (9 * 2 ^ 65) ≤ 10 ^ 18 * ∑ m ∈ range 29, mag m * m ^ 2 ∧
    99999999999999 * (243 * 2 ^ 65) ≤ 10 ^ 14 * ∑ m ∈ range 29, mag m * m ^ 4 ∧
    999999999999 * (10935 * 2 ^ 65) ≤ 10 ^ 12 * ∑ m ∈ range 29, mag m * m ^ 6 ∧
    9999999999 * (688905 * 2 ^ 65) ≤ 10 ^ 10 * ∑ m ∈ range 29, mag m * m ^ 8 := by decide +kernel

theorem poly_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 6 / 10 ^ 6) : (1 - 12 / 10 ^ 18 * w) * exp w ≤
    1 + (1 - 11 / 10 ^ 18) * w + (1 - 1 / 10 ^ 14) * (w ^ 2 / 2) + (1 - 1 / 10 ^ 12) * (w ^ 3 / 6) + (1 - 1 / 10 ^ 10) * (w ^ 4 / 24) := by
  have e := Real.exp_bound' h0 (by linarith) (n := 5) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at e
  have g := add_one_le_exp w
  have p2 : w ^ 2 ≤ 6 / 10 ^ 6 * w := by nlinarith
  have p3 : w ^ 3 ≤ 6 / 10 ^ 6 * w ^ 2 := by nlinarith [sq_nonneg w]
  have p4 : w ^ 4 ≤ 6 / 10 ^ 6 * w ^ 3 := by nlinarith [pow_nonneg h0 3]
  have p5 : w ^ 5 ≤ 6 / 10 ^ 6 * w ^ 4 := by nlinarith [pow_nonneg h0 4]
  have p : w ≤ w * exp w := by nlinarith
  nlinarith

/-- The total of one tilted place. -/
def placeTotal (t : ℝ) : ℝ :=
  ∑ m ∈ range 29, (mag m : ℝ) / 2 ^ 66 * (exp (-(t / 9) * m - t ^ 2 / 18) + exp (-(t / 9) * -m - t ^ 2 / 18))

theorem mean_place (t : ℝ) : mean entry (fun x => .ofReal (exp (-(t / 9) * x - t ^ 2 / 18))) = .ofReal (placeTotal t) := by
  rw [mean_entry_real _ fun _ => (exp_pos _).le]; simp [placeTotal]
theorem placeTotal_nonneg (t : ℝ) : 0 ≤ placeTotal t := sum_nonneg fun _ _ => by positivity

theorem le_placeTotal {t : ℝ} (h : t ^ 2 / 18 ≤ 6 / 10 ^ 6) : 1 - 12 / 10 ^ 18 * (t ^ 2 / 18) ≤ placeTotal t := by
  obtain ⟨n1, n2, n3, n4⟩ := moments_nat
  have n1 : 999999999999999989 * (9 * 2 ^ 65) ≤ 10 ^ 18 * ∑ m ∈ range 29, (mag m : ℝ) * m ^ 2 := by exact_mod_cast n1
  have n2 : 99999999999999 * (243 * 2 ^ 65) ≤ 10 ^ 14 * ∑ m ∈ range 29, (mag m : ℝ) * m ^ 4 := by exact_mod_cast n2
  have n3 : 999999999999 * (10935 * 2 ^ 65) ≤ 10 ^ 12 * ∑ m ∈ range 29, (mag m : ℝ) * m ^ 6 := by exact_mod_cast n3
  have n4 : 9999999999 * (688905 * 2 ^ 65) ≤ 10 ^ 10 * ∑ m ∈ range 29, (mag m : ℝ) * m ^ 8 := by exact_mod_cast n4
  have n0 := sum_mag_range
  set w := t ^ 2 / 18 with hw
  have w0 : 0 ≤ w := by positivity
  have e : placeTotal t * exp w = ∑ m ∈ range 29, (mag m : ℝ) / 2 ^ 65 * cosh (t / 9 * m) := by
    rw [placeTotal, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_assoc, add_mul, ← exp_add, ← exp_add, cosh_eq, show -(t / 9) * m - t ^ 2 / 18 + w = -(t / 9 * m) by rw [hw]; ring,
      show -(t / 9) * -m - t ^ 2 / 18 + w = t / 9 * m by rw [hw]; ring]
    ring
  have l : (∑ m ∈ range 29, (mag m : ℝ)) / 2 ^ 65 + (∑ m ∈ range 29, (mag m : ℝ) * m ^ 2) / (9 * 2 ^ 65) * w +
      (∑ m ∈ range 29, (mag m : ℝ) * m ^ 4) / (243 * 2 ^ 65) * (w ^ 2 / 2) +
      (∑ m ∈ range 29, (mag m : ℝ) * m ^ 6) / (10935 * 2 ^ 65) * (w ^ 3 / 6) +
      (∑ m ∈ range 29, (mag m : ℝ) * m ^ 8) / (688905 * 2 ^ 65) * (w ^ 4 / 24) ≤ placeTotal t * exp w := by
    rw [e]
    simp only [sum_div, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun m _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_cosh _) (by positivity))
    rw [hw]; ring
  refine le_of_mul_le_mul_right ((poly_le w0 h).trans (le_trans ?_ l)) (exp_pos w)
  rw [n0, div_self (by positivity)]
  gcongr <;> rw [le_div_iff₀ (by positivity)] <;> linarith

theorem one_sub_sum_le_prod {ι : Type} (s : Finset ι) {a f : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (f0 : ∀ i, 0 ≤ f i) (h : ∀ i, 1 - a i ≤ f i) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have p : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i _ => f0 i
    have q : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i _ => h0 i
    by_cases c : ∑ i ∈ s, a i ≤ 1
    · nlinarith [mul_le_mul (h j) ih (sub_nonneg.2 c) (f0 j), mul_nonneg (h0 j) q]
    · nlinarith [mul_nonneg (f0 j) p, h0 j]

/-- The total of the tilted table is the product of the totals of its places. -/
theorem mean_tilt {k : ℕ} (hk : Scale k) (ν : Vec 5 ℤ) :
    mean table (fun x => .ofReal (exp (logRatio k ν x))) = .ofReal (∏ i, placeTotal (ν i / stepSize k)) := by
  have e (x) := exp_logRatio hk ν x 1
  simp only [one_mul] at e
  simp only [e]
  rw [mean_table_prod fun i x => .ofReal (exp (-(ν i / stepSize k / 9) * x - (ν i / stepSize k) ^ 2 / 18)),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => placeTotal_nonneg _]
  exact prod_congr rfl fun i _ => mean_place _
theorem tiltTotal_eq {k : ℕ} (hk : Scale k) (ν : Vec 5 ℤ) : tiltTotal k ν = ∏ i, placeTotal (ν i / stepSize k) := by
  rw [tiltTotal, mean_tilt hk, ENNReal.toReal_ofReal (prod_nonneg fun _ _ => placeTotal_nonneg _)]

/-- A tilted place has a total of at most 1. -/
theorem placeTotal_le (t : ℝ) : placeTotal t ≤ 1 := by
  have e (x : ℤ) : ENNReal.ofReal (exp (-(t / 9) * x - t ^ 2 / 18)) = .ofReal (exp (-(t ^ 2 / 18))) * .ofReal (exp (-(t / 9) * x)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  have := mean_place t
  simp only [e, mean_mul] at this
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (exp (-(t ^ 2 / 18))))) (entry_mgf (-(t / 9)))
  rw [this, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, show -(t ^ 2 / 18) + (-(t / 9)) ^ 2 * 9 / 2 = 0 by ring, exp_zero] at h
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h

theorem shift_sq_le {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) (i : Fin (5 * 256)) :
    (ν i / stepSize k) ^ 2 / 18 ≤ 6 / 10 ^ 6 := by
  have h1 : |(ν i : ℝ)| ≤ 196 := by exact_mod_cast size_le_iff_abs.1 h.2 i
  have h2 := stepSize_ge hk
  have h3 : (ν i : ℝ) ^ 2 ≤ 196 ^ 2 := by rw [← sq_abs]; gcongr
  have h4 : (20460 : ℝ) ^ 2 ≤ stepSize k ^ 2 := by gcongr
  rw [div_pow, div_div, div_le_iff₀ (by linarith)]; linarith

theorem tiltTotal_le_one {k : ℕ} (hk : Scale k) (ν : Vec 5 ℤ) : tiltTotal k ν ≤ 1 := by
  rw [tiltTotal_eq hk]; exact prod_le_one₀ (fun _ _ => placeTotal_nonneg _) fun _ _ => placeTotal_le _

theorem le_bits_tilt : 1.4 / 2 ^ 70 ≤ bits 69.5 := by
  have : bits 69.5 = √2 / 2 ^ 70 := by
    rw [bits, sqrt_eq_rpow, show (-69.5 : ℝ) = 1 / 2 - (70 : ℕ) by norm_num, rpow_sub two_pos, rpow_natCast]
  rw [this]
  gcongr
  exact le_sqrt_of_sq_le (by norm_num)

/-- The total of the tilted table. -/
theorem tiltTotal_near {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) : |tiltTotal k ν - 1| ≤ bits 69.5 := by
  have u := tiltTotal_le_one hk ν
  have l := one_sub_sum_le_prod univ (a := fun i => 12 / 10 ^ 18 * ((ν i / stepSize k) ^ 2 / 18)) (fun i => by positivity)
    (fun i => placeTotal_nonneg _) fun i => le_placeTotal (shift_sq_le hk h i)
  rw [← tiltTotal_eq hk, ← mul_sum] at l
  have s := sum_shift_le hk h
  have b : spread k ≤ 9.5 / 10 ^ 5 := by rcases hk with rfl | rfl | rfl <;> norm_num [spread, stepSize]
  have := le_bits_tilt
  rw [abs_le]
  constructor <;> nlinarith [bits_pos 69.5]

end MoulinCores
