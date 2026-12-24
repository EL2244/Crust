import Rejected.Basic
open Finset Real
namespace Rejected.Fourier
noncomputable section
open Classical
variable {q : ℕ} [NeZero q]

def e (x : ZMod q) : ℂ := Complex.exp (2 * π * Complex.I * (x.val : ℂ) / q)

theorem q_ne : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q

theorem e_int (n : ℤ) : e (n : ZMod q) = Complex.exp (2 * π * Complex.I * (n : ℂ) / q) := by
  unfold e
  have h1 : (((n : ZMod q).val : ℤ)) = n % q := ZMod.val_intCast n
  have h2 : (n : ℤ) = q * (n / q) + ((n : ZMod q).val : ℤ) := by rw [h1]; exact (Int.mul_ediv_add_emod n q).symm
  have h3 : (n : ℂ) = q * ((n / q : ℤ) : ℂ) + ((n : ZMod q).val : ℂ) := by exact_mod_cast h2
  have h4 : 2 * π * Complex.I * (n : ℂ) / q
      = 2 * π * Complex.I * ((n : ZMod q).val : ℂ) / q + ((n / q : ℤ) : ℂ) * (2 * π * Complex.I) := by
    have := @q_ne q _
    rw [h3]; field_simp; ring
  rw [h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem e_add (x y : ZMod q) : e (x + y) = e x * e y := by
  have hx : x = ((x.valMinAbs : ℤ) : ZMod q) := (ZMod.coe_valMinAbs x).symm
  have hy : y = ((y.valMinAbs : ℤ) : ZMod q) := (ZMod.coe_valMinAbs y).symm
  have : x + y = ((x.valMinAbs + y.valMinAbs : ℤ) : ZMod q) := by rw [Int.cast_add, ← hx, ← hy]
  rw [this, e_int]
  conv_rhs => rw [hx, hy, e_int, e_int, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem e_zero : e (0 : ZMod q) = 1 := by simp [e]

theorem e_eq (x : ZMod q) : e x = Complex.exp (((2 * (π * x.valMinAbs / q) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← ZMod.coe_valMinAbs x, e_int]
  congr 1; push_cast; ring

theorem norm_e (x : ZMod q) : ‖e x‖ = 1 := by
  rw [e_eq, mul_comm]; exact Complex.norm_exp_I_mul_ofReal _

theorem norm_exp_sub_one (t : ℝ) : ‖Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |sin t| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ t two_ne_zero, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

theorem norm_e_sub_one (x : ZMod q) : ‖e x - 1‖ = 2 * sin (π * (|x.valMinAbs| : ℤ) / q) := by
  rw [e_eq, norm_exp_sub_one]
  congr 1
  rw [← abs_of_nonneg (sin_abs_nonneg x)]
  rcases abs_cases x.valMinAbs with h | h
  · rw [h.1]
  · rw [h.1]; push_cast
    rw [show π * -(x.valMinAbs : ℝ) / q = -(π * x.valMinAbs / q) by ring, sin_neg, abs_neg]

theorem sin_abs_pos {x : ZMod q} (hx : x ≠ 0) : 0 < sin (π * (|x.valMinAbs| : ℤ) / q) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 : x.valMinAbs.natAbs < q := lt_of_le_of_lt (ZMod.natAbs_valMinAbs_le x) (Nat.div_lt_self hq0 (by norm_num))
  have h2 : ((|x.valMinAbs| : ℤ) : ℝ) < q := by
    have : |x.valMinAbs| < (q : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have h3 : (0 : ℝ) < ((|x.valMinAbs| : ℤ) : ℝ) := by
    have : 0 < |x.valMinAbs| := abs_pos.2 (fun h => hx ((ZMod.valMinAbs_eq_zero x).1 h))
    exact_mod_cast this
  apply sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos pi_pos h3) hq
  · rw [div_lt_iff₀ hq]; exact mul_lt_mul_of_pos_left h2 pi_pos

theorem e_ne_one {x : ZMod q} (hx : x ≠ 0) : e x - 1 ≠ 0 := by
  intro h
  have := norm_e_sub_one x
  rw [h, norm_zero] at this
  linarith [sin_abs_pos hx]

theorem sum_shift {M : Type} [AddCommMonoid M] (f : ZMod q → M) (c : ZMod q) : ∑ x, f (x + c) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight c) f

theorem orth (x : ZMod q) : ∑ u : ZMod q, e (u * x) = if x = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, e_zero, ZMod.card]
  · have h1 := sum_shift (fun u : ZMod q => e (u * x)) 1
    simp only [add_mul, one_mul, e_add] at h1
    rw [← sum_mul] at h1
    have h2 : (∑ u : ZMod q, e (u * x)) * (e x - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
    exact (mul_eq_zero.1 h2).resolve_right (e_ne_one h)

theorem e_sum {I : Type} (s : Finset I) (f : I → ZMod q) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, e_add, ih]

def ft (g : ZMod q → ℂ) (u : ZMod q) : ℂ := ∑ x, g x * e (u * x)

theorem inversion (g : ZMod q → ℂ) (x : ZMod q) : g x = ∑ k, (ft g (-k) / q) * e (k * x) := by
  have h : ∀ k, (ft g (-k) / q) * e (k * x) = ∑ y, g y / q * e (k * (x - y)) := by
    intro k; unfold ft
    rw [sum_div, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [show k * (x - y) = -k * y + k * x by ring, e_add]; ring
  simp only [h]
  rw [sum_comm]
  simp only [← mul_sum, orth, sub_eq_zero]
  rw [sum_eq_single x]
  · have := @q_ne q _
    simp [this]
  · intro y _ hy; rw [if_neg (Ne.symm hy), mul_zero]
  · intro h; exact absurd (mem_univ x) h

theorem ft_le_sum (g : ZMod q → ℂ) (u : ZMod q) : ‖ft g u‖ ≤ ∑ x, ‖g x‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_mul, norm_e, mul_one]

theorem ft_le_tv (g : ZMod q → ℂ) (u : ZMod q) :
    2 * sin (π * (|u.valMinAbs| : ℤ) / q) * ‖ft g u‖ ≤ tv g := by
  rw [← norm_e_sub_one, ← norm_mul]
  have h1 : ft g u = ∑ x, g (x + 1) * e (u * x) * e u := by
    unfold ft
    rw [← sum_shift (fun x => g x * e (u * x)) 1]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_add, mul_one, e_add, mul_assoc]
  have h2 : (e u - 1) * ft g u = ∑ x, -((g (x + 1) - g x) * e (u * x) * e u) := by
    have : e u * ft g u = ∑ x, g x * e (u * x) * e u := by
      unfold ft; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [sub_mul, one_mul, this]
    conv_lhs => rw [h1]
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [h2]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [norm_neg, norm_mul, norm_mul, norm_e, norm_e, mul_one, mul_one]

theorem family_le {C : Type} [Fintype C] {a m : ℝ} (ha : 0 < a) (g : C → ZMod q → ℂ)
    (h1 : ∑ γ, ∑ x, ‖g γ x‖ ≤ m) (h2 : ∑ γ, tv (g γ) ≤ 2 * m / a) (u : ZMod q) :
    ∑ γ, ‖ft (g γ) u‖ ≤ m * w a u := by
  have hA : ∑ γ, ‖ft (g γ) u‖ ≤ m := (sum_le_sum fun γ _ => ft_le_sum _ _).trans h1
  unfold w; split_ifs with hu
  · rwa [mul_one]
  · have hs := sin_abs_pos hu
    set s := sin (π * (|u.valMinAbs| : ℤ) / q)
    have hB : 2 * s * ∑ γ, ‖ft (g γ) u‖ ≤ 2 * m / a := by
      rw [mul_sum]; exact (sum_le_sum fun γ _ => ft_le_tv _ _).trans h2
    rcases le_total 1 (1 / (a * s)) with h | h
    · rw [min_eq_left h, mul_one]; exact hA
    · rw [min_eq_right h, mul_one_div, le_div_iff₀ (mul_pos ha hs)]
      rw [le_div_iff₀ ha] at hB
      linarith

end
end Rejected.Fourier
