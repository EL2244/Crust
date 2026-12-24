import Graupel.Proof.GPlanHead
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Label
open Finset Real

theorem sum_two_mul (f : ℕ → ℂ) (m : ℕ) : ∑ l ∈ range (2 * m), f l = ∑ l ∈ range m, (f (2 * l) + f (2 * l + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem sum_bits (u : ℕ → ℂ) (n : ℕ) :
    ∑ l ∈ range (2 ^ n), ∏ j ∈ range n, u j ^ (l / 2 ^ (n - 1 - j) % 2) = ∏ j ∈ range n, (1 + u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', sum_two_mul, prod_range_succ (fun j => 1 + u j), ← ih, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    have h (b : ℕ) (hb : b < 2) : ∏ j ∈ range (n + 1), u j ^ ((2 * l + b) / 2 ^ (n + 1 - 1 - j) % 2) =
        (∏ j ∈ range n, u j ^ (l / 2 ^ (n - 1 - j) % 2)) * u n ^ b := by
      rw [prod_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, Nat.div_one, show (2 * l + b) % 2 = b by omega]
      refine congrArg (· * _) (prod_congr rfl fun j hj => ?_)
      have : n + 1 - 1 - j = n - 1 - j + 1 := by have := mem_range.1 hj; omega
      rw [this, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * l + b) / 2 = l by omega]
    have h0 := h 0 (by norm_num)
    rw [add_zero] at h0
    rw [h0, h 1 (by norm_num)]; ring

def weight (j : ℕ) : ℕ := (P4 + 2 ^ j) / 2 ^ (j + 1)

theorem cis_mask (x : ℝ) (l : ℕ) :
    cis (x * mask l) = ∏ j ∈ range 12, cis (x * weight j) ^ (l / 2 ^ (12 - 1 - j) % 2) := by
  simp only [cis, mask, ← Complex.exp_nat_mul, ← Complex.exp_sum, weight]
  generalize P4 = t
  congr 1
  rw [Nat.cast_sum, mul_sum, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  generalize (t + 2 ^ j) / 2 ^ (j + 1) = w
  push_cast; ring

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal t

theorem norm_one_add (t : ℝ) : ‖1 + cis t‖ = 2 * |cos (t / 2)| := by
  have : 1 + cis t = cis (t / 2) * ((2 * cos (t / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos, cis, cis, mul_add, ← Complex.exp_add,
      ← Complex.exp_add, add_comm, ← Complex.exp_zero]
    congr 2 <;> push_cast <;> ring
  rw [this, norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

theorem norm_maskHat (x : ℝ) : ‖maskTransform x‖ = ∏ j ∈ range 12, |cos (x * weight j / 2)| := by
  have h : ∑ i : Fin (2 ^ 12), cis (x * mask i) = ∏ j ∈ range 12, (1 + cis (x * weight j)) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => cis (x * mask l)), ← sum_bits]
    exact sum_congr rfl fun l _ => cis_mask x l
  have e : maskTransform x = (∑ i : Fin (2 ^ 12), cis (x * mask i)) / (2 ^ 12 : ℕ) := by
    rw [maskTransform, uniformMean, Fintype.card_fin]
    exact congrArg₂ _ (sum_congr rfl fun i _ => by rw [Plan.samePlan.2.2.2.1]) rfl
  rw [e, h, norm_div, norm_prod, prod_congr rfl fun j _ => norm_one_add _, prod_mul_distrib, prod_const, card_range]
  norm_num

theorem abs_sin_eq (t : ℝ) (n : ℕ) : 2 ^ n * |sin (t / 2 ^ n)| * ∏ j ∈ range n, |cos (t / 2 ^ (j + 1))| = |sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, prod_range_succ, show t / 2 ^ n = 2 * (t / 2 ^ (n + 1)) by rw [pow_succ]; field_simp, sin_two_mul, abs_mul,
      abs_mul, abs_two]
    ring
end Graupel.Proof.Head.Label
