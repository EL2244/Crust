import Graupel.Proof.BindFrame
import Graupel.Proof.RangeBase
open Common
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real
open Graupel.Reshare.Range (chance chance_eq)
open scoped ENNReal Nat

def bessel (d : ℕ) (y : ℝ) : ℝ := ∑ m ∈ range (d + 1), y ^ m / (m ! : ℝ) ^ 2
theorem one_le_bessel (d : ℕ) {y : ℝ} (h : 0 ≤ y) : 1 ≤ bessel d y :=
  le_trans (by simp) (single_le_sum (f := fun m => y ^ m / (m ! : ℝ) ^ 2) (fun _ _ => by positivity) (mem_range.2 d.succ_pos))
theorem bessel_mono (d : ℕ) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : bessel d x ≤ bessel d y :=
  sum_le_sum fun _ _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h _) (by positivity)
theorem even_power {K m : ℕ} (h : 2 * m < K) (w : ℂ) :
    ∑ j ∈ range K, (2 * (unitRoot K ^ j * w).re) ^ (2 * m) = K * ((2 * m).choose m * ‖w‖ ^ (2 * m)) := by
  have prim := unitRoot_prim (m := K) (by omega)
  have unit : ‖unitRoot K‖ = 1 := prim.norm'_eq_one (by omega)
  have := Bind.parseval (N := K) (by omega) (fun i : Fin (m + 1) => unitRoot K ^ (2 * i.val))
    (fun i => by rw [← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow])
    (fun i i' e => Fin.ext (by have := prim.pow_inj (by omega) (by omega) e; omega))
    fun i => w ^ i.val * (starRingEnd ℂ) w ^ (m - i) * m.choose i
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (this.trans (congrArg _ ?_))
  · have one : unitRoot K ^ j * (starRingEnd ℂ) (unitRoot K ^ j) = 1 := by rw [Complex.mul_conj', norm_pow, unit]; simp
    have e : (unitRoot K ^ j) ^ 2 * w + (starRingEnd ℂ) w = unitRoot K ^ j * (2 * (unitRoot K ^ j * w).re : ℝ) := by
      rw [← Complex.add_conj, map_mul]; linear_combination -(starRingEnd ℂ) w * one
    have := congrArg (‖· ^ m‖ ^ 2) e
    simp only [norm_pow, norm_mul, unit, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    rw [mul_comm 2 m, pow_mul, ← sq_abs, abs_pow, abs_mul, ← this, ← norm_pow, add_pow, sum_range]
    congr 2; exact sum_congr rfl fun i _ => by ring
  · simp only [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_natCast]
    rw [← Nat.sum_range_choose_sq, Nat.cast_sum, sum_mul, sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ i.2)]
    push_cast; ring
abbrev Turn (d : ℕ) := Fin (2 * d + 1) × Bool
def turn {d : ℕ} (j : Turn d) : ℂ := (if j.2 then 1 else -1) * unitRoot (2 * d + 1) ^ j.1.val
theorem norm_turn {d : ℕ} (j : Turn d) : ‖turn j‖ = 1 := by
  rw [turn, norm_mul, norm_pow, (unitRoot_prim (by omega)).norm'_eq_one (by omega)]
  split_ifs <;> simp
theorem bessel_le (d : ℕ) (u : ℝ) (w : ℂ) :
    bessel d (u ^ 2 * ‖w‖ ^ 2 / 4) ≤ ∑ j : Turn d, 1 / (2 * (2 * d + 1)) * exp (u * (turn j * w).re) := by
  have both (j : Fin (2 * d + 1)) : ∑ b, exp (u * (turn (j, b) * w).re) = 2 * cosh (u * (unitRoot (2 * d + 1) ^ j.val * w).re) := by
    simp only [turn, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul, Complex.neg_re, mul_neg, cosh_eq]
    ring
  have part (y : ℝ) : ∑ m ∈ range (d + 1), y ^ (2 * m) / (2 * m)! ≤ cosh y :=
    sum_le_hasSum _ (fun m _ => by rw [pow_mul]; positivity) (hasSum_cosh y)
  rw [← mul_sum, Fintype.sum_prod_type, sum_congr rfl fun j _ => both j, ← mul_sum, one_div, ← div_eq_inv_mul,
    mul_div_mul_left _ _ two_ne_zero, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => part _)
  rw [sum_comm, bessel, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  have := even_power (K := 2 * d + 1) (m := m) (by have := mem_range.1 hm; omega) w
  have c : ((2 * m).choose m : ℝ) * m ! * m ! = (2 * m)! := by
    rw [two_mul]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m m
  simp only [mul_pow, ← mul_sum, sum_range] at this
  simp only [mul_pow, ← mul_sum, ← sum_div]
  rw [← c, eq_div_of_mul_eq (by positivity) ((mul_comm _ _).trans this), div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_mul 2]
  have : ((2 * m).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  push_cast; field_simp; norm_num

variable {α : Type} (p : PMF α)
theorem mean_mixed {ι κ : Type} [Fintype ι] [Fintype κ] (f : κ → ι → α → ℝ) {A L : ι → ℝ} (pos : ∀ i, 0 ≤ A i)
    (h : ∀ g : κ → ι, mean p (fun a => .ofReal (exp (∑ k, f k (g k) a))) ≤ .ofReal (exp (∑ k, L (g k)))) :
    mean p (fun a => .ofReal (∏ k, ∑ i, A i * exp (f k i a))) ≤ .ofReal ((∑ i, A i * exp (L i)) ^ Fintype.card κ) := by
  have split (F : κ → ι → ℝ) : ENNReal.ofReal (∏ k, ∑ i, A i * exp (F k i)) =
      ∑ g : κ → ι, .ofReal (∏ k, A (g k)) * .ofReal (exp (∑ k, F k (g k))) := by
    rw [prod_univ_sum, Fintype.piFinset_univ,
      ENNReal.ofReal_sum_of_nonneg fun g _ => prod_nonneg fun k _ => mul_nonneg (pos _) (exp_pos _).le]
    exact sum_congr rfl fun g _ => by rw [prod_mul_distrib, ← exp_sum, ENNReal.ofReal_mul (prod_nonneg fun k _ => pos _)]
  rw [← card_univ, ← prod_const, split fun _ => L]
  simp only [fun a => split (f · · a), mean_sum, mean_mul]
  exact sum_le_sum fun g _ => mul_le_mul_right (h g) _
theorem radial (z : α → ℂ) (d : ℕ) {u r L : ℝ} (hr : 0 ≤ r)
    (h : ∀ e : ℂ, ‖e‖ = 1 → mean p (fun a => .ofReal (exp (u * (e * z a).re))) ≤ .ofReal (exp L)) :
    chance p (fun a => r < ‖z a‖ ^ 2) ≤ .ofReal (exp L / bessel d (u ^ 2 * r / 4)) := by
  have B : 0 < bessel d (u ^ 2 * r / 4) := one_pos.trans_le (one_le_bessel d (by positivity))
  have := mean_mixed p (κ := Unit) (ι := Turn d) (fun _ j a => u * (turn j * z a).re) (A := fun _ => 1 / (2 * (2 * d + 1)))
    (L := fun _ => L) (fun _ => by positivity) fun g => by simpa using h _ (norm_turn (g ()))
  rw [chance_eq, div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 B).le]
  refine (mean_mono _ fun a _ => ?_).trans ((mean_mul ..).trans_le (mul_le_mul_right (this.trans (le_of_eq ?_)) _))
  · by_cases c : r < ‖z a‖ ^ 2
    swap; · exact (if_neg c).trans_le zero_le
    rw [← ENNReal.ofReal_mul (inv_pos.2 B).le, Fintype.prod_unique]
    refine (ind_le_one _).trans (ENNReal.one_le_ofReal.2 ?_)
    rw [← div_eq_inv_mul, one_le_div B]
    exact (bessel_mono d (by positivity) (by gcongr)).trans (bessel_le ..)
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, pow_one,
      nsmul_eq_mul]
    congr 1; push_cast; field_simp
end Graupel.Proof.Noise.Tail
