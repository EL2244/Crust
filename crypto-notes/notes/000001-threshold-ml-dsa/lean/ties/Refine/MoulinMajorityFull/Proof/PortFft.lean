import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Field
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Majority.Alg.Sizes
import Moulin.Proof.Majority.Check.Base
import MoulinMajority.Model.Task
open Moulin MoulinMajority.Check
namespace MoulinMajority
open Finset Moulin.Proof Shared.Games
open MoulinMajority.Check (weightAt)

theorem sum_even_odd' (h : ℕ) (f : ℕ → Fp) : ∑ j ∈ range (2 * h), f j = ∑ j ∈ range h, f (2 * j) + ∑ j ∈ range h, f (2 * j + 1) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring
open Polynomial in
theorem odd_value' {k1 : ℕ} (hk : 0 < k1) (hc : (k1 : Fp) ≠ 0) {w : Fp} (hw : IsPrimitiveRoot w (2 * k1)) (v : ℕ → Fp) (m : ℕ)
    (at' : ℕ → Fp) (ha : ∀ i < k1, at' i = w ^ (2 * i)) :
    ∑ i ∈ range k1, (w * w) ^ (1 * m * i) * ((k1 : Fp)⁻¹ * w ^ i * ∑ l ∈ range k1, (w ^ (2 * k1 - 2)) ^ (1 * i * l) * v l) =
      ∑ l ∈ range k1, weightAt (range k1) at' l (w ^ (2 * m + 1)) * v l := by
  have hu : IsPrimitiveRoot (w ^ 2) k1 := hw.pow (by omega) rfl
  set u' := w ^ (2 * k1 - 2) with hu'
  have hinv : u' * w ^ 2 = 1 := by rw [hu', ← pow_add, show 2 * k1 - 2 + 2 = 2 * k1 by omega, hw.pow_eq_one]
  let c (i : ℕ) : Fp := (k1 : Fp)⁻¹ * ∑ l ∈ range k1, u' ^ (i * l) * v l
  let p : Fp[X] := ∑ i ∈ range k1, C (c i) * Polynomial.X ^ i
  have hp (z : Fp) : p.eval z = ∑ i ∈ range k1, c i * z ^ i := by simp [p, eval_finsetSum]
  have hd : p.natDegree < #(range k1) := by
    rw [card_range]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := k1 - 1) _ _ fun i hi => ?_) (by omega)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hi; omega)
  have hi : Set.InjOn at' (range k1) := fun a h1 b h2 e => by
    have h1 := mem_range.1 (mem_coe.1 h1); have h2 := mem_range.1 (mem_coe.1 h2)
    rw [ha a h1, ha b h2, pow_mul, pow_mul] at e
    exact hu.pow_inj h1 h2 e
  have hv (l' : ℕ) (hl' : l' < k1) : p.eval (at' l') = v l' := by
    have ho (l : ℕ) (hl : l < k1) : ∑ i ∈ range k1, (u' ^ l * (w ^ 2) ^ l') ^ i = if l = l' then (k1 : Fp) else 0 := by
      split_ifs with e
      · subst e; rw [← mul_pow, hinv]; simp
      · have h1 : (u' ^ l * (w ^ 2) ^ l') ^ k1 = 1 := by
          rw [mul_pow, ← pow_mul, ← pow_mul (w ^ 2), mul_comm l, mul_comm l', pow_mul, pow_mul (w ^ 2), hu.pow_eq_one,
            show u' ^ k1 = 1 by simpa only [mul_pow, hu.pow_eq_one, mul_one, one_pow] using congrArg (· ^ k1) hinv]
          simp
        have h2 : 1 - u' ^ l * (w ^ 2) ^ l' ≠ 0 := fun h => e (hu.pow_inj hl hl' (by
          rw [← mul_one ((w ^ 2) ^ l), sub_eq_zero.1 h, ← mul_assoc, ← mul_pow, mul_comm (w ^ 2), hinv, one_pow, one_mul]))
        have h3 := mul_neg_geom_sum (u' ^ l * (w ^ 2) ^ l') k1
        rw [h1, sub_self] at h3
        exact (mul_eq_zero.1 h3).resolve_left h2
    calc p.eval (at' l') = (k1 : Fp)⁻¹ * ∑ l ∈ range k1, v l * ∑ i ∈ range k1, (u' ^ l * (w ^ 2) ^ l') ^ i := by
          rw [hp, ha l' hl']
          simp only [c, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
      _ = v l' := by
          rw [sum_congr rfl fun l hl => by rw [ho l (mem_range.1 hl)]]
          simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, if_pos hl']
          field_simp
  have h := Chk.through_eval (K := Fp) hi hd (w ^ (2 * m + 1))
  rw [Check.through, hp] at h
  calc _ = ∑ i ∈ range k1, c i * (w ^ (2 * m + 1)) ^ i := sum_congr rfl fun i _ => by simp only [c, one_mul]; ring
    _ = _ := by
      rw [← h]
      exact sum_congr rfl fun l hl => by rw [smul_eq_mul]; exact congrArg _ (hv l (mem_range.1 hl))
theorem second_root {j : ℕ} (hj : j ≤ 16) : IsPrimitiveRoot ((7 : Fp) ^ ((P - 1) / (2 * 2 ^ j))) (2 * 2 ^ j) := by
  have h := IsPrimitiveRoot.orderOf ((7 : Fp) ^ ((P - 1) / (2 * 2 ^ j)))
  rwa [orderOf_second hj] at h
end MoulinMajority
