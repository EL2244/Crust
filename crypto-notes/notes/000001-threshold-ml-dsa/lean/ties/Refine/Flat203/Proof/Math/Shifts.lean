import Refine.Flat.Proof.Math.Ext
import Aggregate.Registered.Statement.Rounds
/-! # Sums of eq below a bound, at records, and over shifts -/
namespace Refine.Flat203.Shifts
open Finset Refine.Flat
open Aggregate.Flat (eqR cat)
variable {R : Type} [CommRing R]

theorem sum_halves (n : ℕ) (f : ℕ → R) : ∑ j ∈ range (2 ^ (n + 1)), f j = ∑ j ∈ range (2 ^ n), (f j + f (2 ^ n + j)) := by
  rw [pow_succ, mul_two, sum_range_add, sum_add_distrib]
theorem sum_eqR (n : ℕ) (p : ℕ → R) : ∑ j ∈ range (2 ^ n), eqR n p j = 1 := by
  induction n with
  | zero => simp [eqR_zero]
  | succ n ih =>
    rw [sum_halves, ← ih]
    exact sum_congr rfl fun j hj => by rw [eqR_low _ (mem_range.1 hj), eqR_high _ (mem_range.1 hj)]; ring
theorem eqR_at_zero (n : ℕ) (p : ℕ → R) : eqR n p 0 = ∏ b ∈ range n, (1 - p b) := prod_congr rfl fun _ _ => by simp
theorem below_step (k s : ℕ) (p : ℕ → R) : ∑ j ∈ range (s % 2 ^ (k + 1)), eqR (k + 1) p j =
    if s.testBit k then 1 - p k + p k * ∑ j ∈ range (s % 2 ^ k), eqR k p j
    else ∑ j ∈ range (s % 2 ^ k), eqR k p j - p k * ∑ j ∈ range (s % 2 ^ k), eqR k p j := by
  have hl : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with h | h
  · simp only [h, mul_zero, add_zero, zero_ne_one, decide_false, Bool.false_eq_true, if_false]
    rw [sum_congr rfl fun j hj => eqR_low p ((mem_range.1 hj).trans hl), ← sum_mul]; ring
  · simp only [h, mul_one, decide_true, if_true]
    rw [add_comm (s % _), sum_range_add, sum_congr rfl fun j hj => eqR_low p (mem_range.1 hj),
      sum_congr rfl fun j hj => eqR_high p ((mem_range.1 hj).trans hl), ← sum_mul, ← sum_mul, sum_eqR]
    ring

theorem sum_eqR_mul (n : ℕ) (a b : ℕ → R) :
    ∑ y ∈ range (2 ^ n), eqR n a y * eqR n b y = ∏ k ∈ range n, ((1 - a k) * (1 - b k) + a k * b k) := by
  induction n with
  | zero => simp [eqR_zero]
  | succ n ih =>
    rw [sum_halves, prod_range_succ, ← ih, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.1 hj
    rw [eqR_low _ h, eqR_low _ h, eqR_high _ h, eqR_high _ h]; ring
theorem eqR_sixteen (m : ℕ) (z : ℕ → R) (y : ℕ) :
    eqR (4 + m) z (16 * y) = (1 - z 0) * (1 - z 1) * (1 - z 2) * (1 - z 3) * eqR m (fun k => z (4 + k)) y := by
  have h (b : ℕ) : (16 * y).testBit b = (decide (4 ≤ b) && y.testBit (b - 4)) := by
    rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_two_pow_mul]
  simp only [eqR, prod_range_add, h]
  simp [prod_range_succ]
theorem records_eq (m : ℕ) (a z : ℕ → R) : ∑ y ∈ range (2 ^ m), eqR m a y * eqR (4 + m) z (16 * y) =
    (1 - z 0) * (1 - z 1) * (1 - z 2) * (1 - z 3) * ∏ k ∈ range m, ((1 - a k) * (1 - z (4 + k)) + a k * z (4 + k)) := by
  rw [← sum_eqR_mul m a fun k => z (4 + k), mul_sum]
  exact sum_congr rfl fun y _ => by rw [eqR_sixteen]; ring

variable (y z : ℕ → R) (ρ : R)
/-- The weighted powers at the pairs of k bits whose sum has no carry, and at those whose sum has one. -/
def clear (k : ℕ) : R := ∑ v ∈ range (2 ^ k), ∑ t ∈ range (2 ^ k),
  eqR k y v * eqR k z t * if v + t < 2 ^ k then ρ ^ (v + t) else 0
@[inherit_doc clear]
def carry (k : ℕ) : R := ∑ v ∈ range (2 ^ k), ∑ t ∈ range (2 ^ k),
  eqR k y v * eqR k z t * if v + t < 2 ^ k then 0 else ρ ^ (v + t - 2 ^ k)
theorem clear_zero : clear y z ρ 0 = 1 := by simp [clear, eqR_zero]
theorem carry_zero : carry y z ρ 0 = 0 := by simp [carry]
theorem pairs_succ (k : ℕ) (f : ℕ → R) : ∑ v ∈ range (2 ^ (k + 1)), ∑ t ∈ range (2 ^ (k + 1)),
    eqR (k + 1) y v * eqR (k + 1) z t * f (v + t) = ∑ v ∈ range (2 ^ k), ∑ t ∈ range (2 ^ k), eqR k y v * eqR k z t *
      ((1 - y k) * (1 - z k) * f (v + t) + (y k + z k - y k * z k - y k * z k) * f (v + t + 2 ^ k) +
        y k * z k * f (v + t + 2 ^ k + 2 ^ k)) := by
  rw [sum_halves]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_halves, sum_halves, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hv := mem_range.1 hv
  have ht := mem_range.1 ht
  rw [eqR_low _ hv, eqR_low _ ht, eqR_high _ hv, eqR_high _ ht, show v + (2 ^ k + t) = v + t + 2 ^ k by omega,
    show 2 ^ k + v + t = v + t + 2 ^ k by omega, show 2 ^ k + v + (2 ^ k + t) = v + t + 2 ^ k + 2 ^ k by omega]
  ring
theorem clear_succ (k : ℕ) : clear y z ρ (k + 1) = let both := y k * z k; let one := y k + z k - both - both
    clear y z ρ k * (1 - one - both + ρ ^ 2 ^ k * one) + carry y z ρ k * ρ ^ 2 ^ k * (1 - one - both) := by
  rw [clear, pairs_succ y z k fun s => if s < 2 ^ (k + 1) then ρ ^ s else 0]
  simp only [clear, carry, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => sum_congr rfl fun t ht => ?_
  have hv := mem_range.1 hv
  have ht := mem_range.1 ht
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  rw [if_pos (by omega), if_neg (by omega : ¬ v + t + 2 ^ k + 2 ^ k < _)]
  by_cases c : v + t < 2 ^ k
  · rw [if_pos (by omega), if_pos c, if_pos c, pow_add _ (v + t)]; ring
  · rw [if_neg (by omega), if_neg c, if_neg c]
    obtain ⟨u, hu⟩ : ∃ u, v + t = u + 2 ^ k := ⟨v + t - 2 ^ k, by omega⟩
    rw [hu, Nat.add_sub_cancel, pow_add]; ring
theorem carry_succ (k : ℕ) : carry y z ρ (k + 1) = let both := y k * z k; let one := y k + z k - both - both
    clear y z ρ k * both + carry y z ρ k * (one + ρ ^ 2 ^ k * both) := by
  rw [carry, pairs_succ y z k fun s => if s < 2 ^ (k + 1) then 0 else ρ ^ (s - 2 ^ (k + 1))]
  simp only [clear, carry, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => sum_congr rfl fun t ht => ?_
  have hv := mem_range.1 hv
  have ht := mem_range.1 ht
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  rw [if_pos (by omega), if_neg (by omega : ¬ v + t + 2 ^ k + 2 ^ k < _), show v + t + 2 ^ k + 2 ^ k - 2 ^ (k + 1) = v + t by omega]
  by_cases c : v + t < 2 ^ k
  · rw [if_pos (by omega), if_pos c, if_pos c]; ring
  · rw [if_neg (by omega), if_neg c, if_neg c]
    obtain ⟨u, hu⟩ : ∃ u, v + t = u + 2 ^ k := ⟨v + t - 2 ^ k, by omega⟩
    rw [hu, Nat.add_sub_cancel, show u + 2 ^ k + 2 ^ k - 2 ^ (k + 1) = u by omega, pow_add]; ring
theorem shifts_eq (yu yg : ℕ → R) : clear (cat 4 yg yu) z ρ 12 - carry (cat 4 yg yu) z ρ 12 =
    ∑ i ∈ range 4096, eqR 12 z i * Aggregate.Registered.onShift ρ yu yg i := by
  simp only [clear, carry, ← sum_sub_distrib, Aggregate.Registered.onShift, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [show (2 : ℕ) ^ 12 = 4096 from rfl]
  split <;> ring

end Refine.Flat203.Shifts
