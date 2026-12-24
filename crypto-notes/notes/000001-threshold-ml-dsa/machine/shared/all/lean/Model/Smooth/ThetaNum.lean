import Model.Smooth.ThetaNum2
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp th G eps

variable {t : ℝ}

theorem isExp : IsExp exp := ⟨exp_add, add_one_le_exp⟩

theorem G_one : (250662827 : ℝ) / 100000000 ≤ G 1 ∧ G 1 ≤ (250662828 : ℝ) / 100000000 := TN.g_bounds

namespace TN

theorem good_mid {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (gl : eps l ≤ 2 * exp (-(a' * l))) (gr : eps r ≤ 2 * exp (-(a' * r))) :
    eps ((l + r) / 2) ≤ 2 * exp (-(a' * ((l + r) / 2))) := by
  have m := eps_mid (s := l / 2) (t := r / 2) (by grind) (by grind) (exp_pos (a' * ((l - r) / 2)))
  rw [show 2 * (l / 2) = l by grind, show 2 * (r / 2) = r by grind, show l / 2 + r / 2 = (l + r) / 2 by grind,
    Field.div_eq_mul_inv (eps r), ← exp_neg] at m
  have a := Noise.mul_le_left (Std.le_of_lt (exp_pos (a' * ((l - r) / 2)))) gl
  have b := Noise.mul_le_right (Std.le_of_lt (exp_pos (-(a' * ((l - r) / 2))))) gr
  have e1 : exp (a' * ((l - r) / 2)) * exp (-(a' * l)) = exp (-(a' * ((l + r) / 2))) := by
    rw [← exp_add]; congr 1; grind
  have e2 : exp (-(a' * r)) * exp (-(a' * ((l - r) / 2))) = exp (-(a' * ((l + r) / 2))) := by
    rw [← exp_add]; congr 1; grind
  generalize exp (-(a' * ((l + r) / 2))) = z at *
  generalize exp (a' * ((l - r) / 2)) = x at *
  generalize exp (-(a' * ((l - r) / 2))) = y at *
  generalize exp (-(a' * l)) = p at *
  generalize exp (-(a' * r)) = q at *
  have e3 : x * (2 * p) = 2 * z := by rw [← e1]; grind
  have e4 : 2 * q * y = 2 * z := by rw [← e2]; grind
  rw [e3] at a
  rw [e4] at b
  grind

theorem good_near (h1 : 1 ≤ t) (h2 : t ≤ 16) (n : Nat) : ∃ l r : ℝ, 1 ≤ l ∧ l ≤ t ∧ t ≤ r ∧
    eps l ≤ 2 * exp (-(a' * l)) ∧ eps r ≤ 2 * exp (-(a' * r)) ∧ (r - l) * ((2 ^ n : Nat) : ℝ) = 15 := by
  induction n with
  | zero => exact ⟨1, 16, Std.le_refl _, h1, h2, good1, good16, by rw [Nat.pow_zero, cast_one]; grind⟩
  | succ n ih =>
    obtain ⟨l, r, a, b, c, d, e, f⟩ := ih
    have g := good_mid (show 0 < l by grind) (show 0 < r by grind) d e
    rw [Nat.pow_succ, cast_mul, cast_ofNat 2]
    generalize ((2 ^ n : Nat) : ℝ) = W at *
    rcases Std.le_total (a := t) (b := (l + r) / 2) with h | h
    · exact ⟨l, (l + r) / 2, a, b, h, d, g, by grind⟩
    · exact ⟨(l + r) / 2, r, by grind, h, c, g, e, by grind⟩

end TN

theorem eps_le_two_exp (h1 : 1 ≤ t) (h2 : t ≤ 16) :
    eps t ≤ 2 * exp (-(((197392088 : Nat) : ℝ) / ((10000000 : Nat) : ℝ) * t)) := by
  obtain ⟨l, r, a, b, c, d, _, f⟩ := TN.good_near h1 h2 40
  rw [show 2 ^ 40 = 1099511627776 from rfl, cast_ofNat 1099511627776] at f
  have e := eps_anti (show 0 < l by grind) b
  have g : exp (-(TN.a' * l)) ≤ exp (-(((197392088 : Nat) : ℝ) / ((10000000 : Nat) : ℝ) * t)) := by
    apply exp_le_exp
    unfold TN.a'
    rw [cast_ofNat 19739208801, cast_ofNat 1000000000, cast_ofNat 197392088, cast_ofNat 10000000]
    grind
  grind

theorem exp_neg_le_two_pow {x : ℝ} (n : Nat) (h : (6932 : ℝ) / 10000 * (n : ℝ) ≤ x) :
    exp (-x) * ((2 ^ n : Nat) : ℝ) ≤ 1 := by
  have a : exp (-x) ≤ exp ((n : ℝ) * (-((6932 : ℝ) / 10000))) := exp_le_exp (by grind)
  rw [exp_nat_mul] at a
  have b := TN.pow_bound (m := 1) (Std.le_of_lt (exp_pos (-((6932 : ℝ) / 10000))))
    (by rw [show 2 ^ 1 = 2 from rfl, cast_ofNat 2]; have := TN.half_ge; grind) n
  rw [Nat.one_mul] at b
  exact Std.le_trans (Noise.mul_le_right (cast_nonneg _) a) b

theorem eps_le_pow (n : Nat) (h0 : 0 < n) (h : (n : ℝ) ≤ t) : eps t * ((2 ^ (27 * n) : Nat) : ℝ) ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact TN.eps_pow TN.eps1_pow m h
theorem eps_small (h : (4 : ℝ) / 25 ≤ t) : eps t ≤ (851 : ℝ) / 10000 :=
  Std.le_trans (eps_anti (by grind) h) TN.eps_four25
theorem th_half_narrow (ht : 0 < t) {e e' B : ℝ} (he : exp (-(1 / (8 * t))) ≤ e) (he' : exp (-(1 / t)) ≤ e')
    (h1 : e' < 1) (hB : 2 * e ≤ (1 - e') * B) : th t (1 / 2) ≤ B := TN.th_half ht he he' h1 hB

end Sm
