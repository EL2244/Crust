import Graupel.Proof.BindSlot
import Graupel.Proof.Games.Eng.Num
import Graupel.Proof.Games.Wit.A
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Protocol
open Graupel.Proof.Games
/-! # Graupel: exponential moments of the signers' noise

A draw from the table is at most a factor 1 + 2 ^ -104 above the discrete Gaussian of deviation 13.2 at each value, so its
exponential moments are those of a normal value up to `drawFactor` = 1 + 2/10^9. A value of noise is a weighted sum of 20 independent
draws, and the signers draw independently, so the moments multiply. -/
noncomputable section
namespace Graupel.Luck.Tail
open Classical Finset Real Common
open Common (mean mean_map mean_mono mean_mul mean_const)
open Graupel.Proof.Games.Wit (each_prod gauss_sub κ)
open scoped ENNReal
variable {α : Type} {n m : ℕ}

/-- The mean of a function of one coordinate of independent draws. -/
theorem mean_at (p : Fin n → PMF α) (i : Fin n) (g : α → ℝ≥0∞) : mean (each n p) (fun v => g (v i)) = mean (p i) g := by
  have h := each_prod n p fun k a => if k = i then g a else 1
  simp only [prod_ite_eq', mem_univ, if_true] at h
  rw [h, prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp
theorem mean_unif_at [Fintype α] [Nonempty α] (i : Fin n) (g : α → ℝ≥0∞) :
    mean (unif (Fin n → α)) (fun v => g (v i)) = mean (unif α) g := by
  rw [unif_pi]; exact mean_at _ i g
/-- The mean of a product over some coordinates of a uniform function. -/
theorem mean_unif_prod [Fintype α] [Nonempty α] (S : Finset (Fin n)) (g : Fin n → α → ℝ≥0∞) :
    mean (unif (Fin n → α)) (fun v => ∏ j ∈ S, g j (v j)) = ∏ j ∈ S, mean (unif α) (g j) := by
  have h := each_prod n (fun _ => unif α) fun k a => if k ∈ S then g k a else 1
  simp only [prod_ite_mem, univ_inter] at h
  rw [unif_pi, h, ← Fintype.prod_ite_mem S fun j => mean (unif α) (g j)]
  exact prod_congr rfl fun k _ => by split_ifs <;> simp
theorem ofReal_exp_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (exp (∑ k ∈ S, f k)) = ∏ k ∈ S, ENNReal.ofReal (exp (f k)) := by
  rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun k _ => (exp_pos _).le]

/-- The factor that one draw pays. -/
def drawFactor : ℝ := 1 + 2 / 10 ^ 9
theorem scan_mgf (l : ℝ) : mean (unif (Fin 16 → Fin 256)) (fun v => .ofReal (exp (l * tableScan v))) ≤
    .ofReal (drawFactor * exp (l ^ 2 * 13.2 ^ 2 / 2)) := by
  have near := Engine.draw_near 13.2 155 16 (by norm_num)
  have small : Engine.D 13.2 155 16 ≤ 1 + 1 / 10 ^ 10 := Engine.constants.1.trans <| by
    have : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 2 ^ (-(40 : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [rpow_neg (by norm_num) ((40 : ℕ) : ℝ), rpow_natCast] at this
    exact add_le_add le_rfl (this.trans (by norm_num))
  calc _ = mean (tableDraw 13.2 155 16) fun z => .ofReal (exp (l * z)) :=
        (mean_map (unif (Fin 16 → Fin 256)) tableScan fun z => .ofReal (exp (l * z))).symm
    _ ≤ .ofReal (1 + 1 / 10 ^ 10) * mean (gauss 13.2) fun z => .ofReal (exp (l * z)) := by
        unfold mean
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [← mul_assoc]
        exact mul_le_mul' ((near z).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal small) le_rfl)) le_rfl
    _ ≤ _ := by
        refine (mul_le_mul' le_rfl (gauss_sub (s := 13.2) (by norm_num) l)).trans ?_
        rw [← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
        norm_num [κ, drawFactor]

/-- The last weight of the chain of each width. -/
def lastWeight : Noise → ℕ
  | .wide => 587 * 2 ^ 43 | .narrow => 765 * 2 ^ 42 | .lock => 650 * 2 ^ 43 | .flood => 611 * 2 ^ 43
/-- The sum of the squared weights. -/
def squares (d : Noise) : ℕ := ∑ j : Fin 20, (chainWeights 19 (lastWeight d)).getD j 0 ^ 2
/-- The variance of one signer's noise, in units of the value that it is added to. -/
def variance (d : Noise) : ℝ := 13.2 ^ 2 * squares d / 4 ^ d.bits
theorem value_eq (d : Noise) (u : NoiseBytes) :
    d.value u = ∑ j : Fin 20, ((chainWeights 19 (lastWeight d)).getD j 0 : ℤ) * tableScan (u j) := by
  cases d <;> rfl
theorem value_mgf (d : Noise) (l : ℝ) : mean (unif NoiseBytes) (fun u => .ofReal (exp (l * (d.value u / 2 ^ d.bits)))) ≤
    .ofReal (drawFactor ^ 20 * exp (l ^ 2 * variance d / 2)) := by
  let w (j : Fin 20) : ℝ := l * ((chainWeights 19 (lastWeight d)).getD j 0 : ℕ) / 2 ^ d.bits
  have e (u : NoiseBytes) : l * (d.value u / 2 ^ d.bits) = ∑ j, w j * tableScan (u j) := by
    rw [value_eq, Int.cast_sum, sum_div, mul_sum]
    exact sum_congr rfl fun j _ => by simp only [w]; push_cast; ring
  simp only [e, ofReal_exp_sum]
  rw [mean_unif_prod univ fun j v => .ofReal (exp (w j * tableScan v))]
  refine (prod_le_prod' fun j _ => scan_mgf (w j)).trans (le_of_eq ?_)
  have pos : 0 ≤ drawFactor := by norm_num [drawFactor]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, prod_mul_distrib, prod_const, card_fin, ← exp_sum]
  congr 3
  rw [variance, squares, Nat.cast_sum, mul_sum, sum_div, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have four : (4 : ℝ) ^ d.bits = (2 ^ d.bits) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [w]
  rw [four]; push_cast; ring
/-- The summed noise of the signers of S at one coordinate. -/
theorem noise_mgf (d : Noise) (S : Finset Party) (i : Fin m) (l : ℝ) :
    mean (unif (Party → Fin m → NoiseBytes))
      (fun u => .ofReal (exp (l * ∑ j ∈ S, (d.value (u j i) : ℝ) / 2 ^ d.bits))) ≤
    .ofReal (1.00001 * exp (l ^ 2 * (#S * variance d) / 2)) := by
  simp only [mul_sum, ofReal_exp_sum]
  rw [mean_unif_prod S fun _ (v : Fin m → NoiseBytes) => .ofReal (exp (l * (d.value (v i) / 2 ^ d.bits)))]
  have one := (mean_unif_at i fun u : NoiseBytes => ENNReal.ofReal (exp (l * (d.value u / 2 ^ d.bits)))).trans_le
    (value_mgf d l)
  have pos : 1 ≤ drawFactor := by norm_num [drawFactor]
  refine (prod_le_prod' fun j _ => one).trans ?_
  rw [prod_const, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← exp_nat_mul, ← pow_mul]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (le_of_eq (congrArg exp (by ring))) (exp_pos _).le (by norm_num))
  have few : 20 * #S ≤ 2560 := by have := card_le_univ S; rw [Fintype.card_fin] at this; omega
  refine (pow_le_pow_right₀ pos few).trans ?_
  calc drawFactor ^ 2560 ≤ exp (2 / 10 ^ 9) ^ 2560 :=
        pow_le_pow_left₀ (by positivity) (by rw [drawFactor, add_comm]; exact add_one_le_exp _) _
    _ = exp (5120 / 10 ^ 9) := by rw [← exp_nat_mul]; norm_num
    _ ≤ 1 / (1 - 5120 / 10 ^ 9) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ ≤ _ := by norm_num
/-- A bound B on the sum of squared weights bounds the variance. The wide and the narrow variance follow, rounded up. -/
theorem variance_le (d : Noise) {B : ℕ} {v : ℝ} (h : squares d ≤ B) (hv : 13.2 ^ 2 * (B : ℝ) / 4 ^ d.bits ≤ v) :
    variance d ≤ v := by
  have : (squares d : ℝ) ≤ B := by exact_mod_cast h
  exact le_trans (by rw [variance]; gcongr) hv
theorem variance_wide : variance .wide ≤ 62214615 :=
  variance_le _ (B := 276263924244 * 10 ^ 20) (by decide +kernel) (by norm_num [Noise.bits])
theorem variance_narrow : variance .narrow ≤ 1729333 :=
  variance_le _ (B := 122865551417 * 10 ^ 20) (by decide +kernel) (by norm_num [Noise.bits])
theorem variance_nonneg (d : Noise) : 0 ≤ variance d := by rw [variance]; positivity
end Graupel.Luck.Tail
