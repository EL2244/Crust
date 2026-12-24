import Faest.Spec.PRP
import Faest.Proof.AvgEnum
/-! Arithmetic for hybrid chains. -/
namespace Faest
open Ctx

theorem sumTo_succ (n : Nat) (f : Nat → Rat) : sumTo (n + 1) f = sumTo n f + f n := by
  simp [sumTo, List.range_succ, List.sum_append]

theorem sumTo_nonneg {f : Nat → Rat} (h : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ]; have := h n; grind

theorem one_le_pow' {c : Rat} (hc : 1 ≤ c) (n : Nat) : 1 ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hc (c := c ^ n) (by grind)
    grind

theorem chain_le {P a : Nat → Rat} {c : Rat} (hc : 1 ≤ c) (ha : ∀ i, 0 ≤ a i) (n : Nat)
    (h : ∀ i, i < n → P i ≤ c * (P (i + 1) + a i)) : P 0 ≤ c ^ n * (P n + sumTo n a) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    have h3 := sumTo_nonneg ha n
    have h4 : (0 : Rat) ≤ c ^ n := Rat.pow_nonneg (by grind)
    have h5 : sumTo n a ≤ c * sumTo n a := by
      have := Rat.mul_le_mul_of_nonneg_right hc h3; grind
    have h6 : P n + sumTo n a ≤ c * (P (n + 1) + (sumTo n a + a n)) := by grind
    have h7 := Rat.mul_le_mul_of_nonneg_left h6 h4
    rw [sumTo_succ, Rat.pow_succ]; grind

theorem le_of_adv {p q η c : Rat} (hη : 0 ≤ η) {r : Rat} (hc : 1 ≤ c) (hq : q ≤ c * r) :
    p ≤ (1 + η) * c * (r + max 0 (p - (1 + η) * q)) := by
  have h0 : (0 : Rat) ≤ max 0 (p - (1 + η) * q) := by grind
  have h1 : p - (1 + η) * q ≤ max 0 (p - (1 + η) * q) := by grind
  generalize max 0 (p - (1 + η) * q) = a at *
  have h2 := Rat.mul_le_mul_of_nonneg_left hq (c := 1 + η) (by grind)
  have h3 : 1 ≤ (1 + η) * c := by
    have := Rat.mul_le_mul_of_nonneg_left hc (c := 1 + η) (by grind); grind
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 h0
  grind

theorem mul_pow' (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Rat.pow_succ, ih]; grind

theorem pow_mul' (a : Rat) (m n : Nat) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, ih, Nat.mul_succ]; grind

theorem bernoulli {ρ x : Rat} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (h : ρ * (1 - x) = 1) (m : Nat) :
    ρ ^ m * (1 - m * x) ≤ 1 := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    have h1 : (0 : Rat) ≤ ρ ^ m := Rat.pow_nonneg hρ
    have h2 : (0 : Rat) ≤ (m : Rat) * x * x * ρ :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by exact_mod_cast Nat.zero_le m) hx) hx) hρ
    have e : ρ * (1 - ((m : Rat) + 1) * x) + m * x * x * ρ = (1 - m * x) * (ρ * (1 - x)) := by grind
    rw [h, Rat.mul_one] at e
    have h3 : ρ * (1 - ((m : Rat) + 1) * x) ≤ 1 - m * x := by
      generalize ρ * (1 - ((m : Rat) + 1) * x) = A at *; generalize (m : Rat) * x * x * ρ = B at *; grind
    have h4 := Rat.mul_le_mul_of_nonneg_left h3 h1
    rw [Rat.pow_succ]; push_cast; grind

theorem renyi_le {N : Rat} {n Q : Nat} (hN : 0 < N) (hn : (n : Rat) < N) (h : ((Q * n ^ 2 : Nat) : Rat) < N) :
    1 ≤ N / (N - n) ∧ ((N / (N - n)) ^ n) ^ Q ≤ 1 / (1 - ((Q * n ^ 2 : Nat) : Rat) / N) := by
  have hn0 : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
  have hd : 0 < N - n := by grind
  have hi : 0 < (N - n)⁻¹ := Rat.inv_pos.2 hd
  have hi2 : 0 < N⁻¹ := Rat.inv_pos.2 hN
  have e1 : (N - n) * (N - n)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have e2 : N * N⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hρ : 1 ≤ N / (N - n) := by
    have := Rat.mul_nonneg hn0 (Rat.le_of_lt hi)
    rw [Rat.div_def]; grind
  refine ⟨hρ, ?_⟩
  have hb := bernoulli (ρ := N / (N - n)) (x := n / N)
    (by rw [Rat.div_def]; exact Rat.mul_nonneg hn0 (Rat.le_of_lt hi2)) (by grind)
    (by simp only [Rat.div_def]; grind) (n * Q)
  rw [pow_mul']
  have e3 : ((n * Q : Nat) : Rat) * (n / N) = ((Q * n ^ 2 : Nat) : Rat) / N := by
    push_cast; simp only [Rat.div_def]; grind
  rw [e3] at hb
  have hp : 0 < 1 - ((Q * n ^ 2 : Nat) : Rat) / N := by
    have := Rat.mul_lt_mul_of_pos_right h hi2
    rw [Rat.div_def]; grind
  generalize 1 - ((Q * n ^ 2 : Nat) : Rat) / N = y at *
  have hy : 0 < y⁻¹ := Rat.inv_pos.2 hp
  have e4 : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hy)
  rw [Rat.mul_assoc, e4, Rat.mul_one] at this
  rw [Rat.div_def 1]; exact this

end Faest
