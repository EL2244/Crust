import Sylvanite.Spec.Lemmas.Math.Quantum.Comm
import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
import Sylvanite.Proof.Math.Quantum.Block
/-! The commutator bound of Quantum/Comm.lean for permutations of another register, in coordinates. -/
open ENNReal
namespace Sylvanite.Quantum
variable {O D : Type} [Fintype O] [Fintype D]

theorem enorm_sub_sq_le (x y : ℂ) : ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h := two_mul_le_sq ‖x‖ₑ ‖y‖ₑ
  calc _ ≤ (‖x‖ₑ + ‖y‖ₑ) ^ 2 := by gcongr; exact enorm_sub_le
    _ = ‖x‖ₑ ^ 2 + 2 * ‖x‖ₑ * ‖y‖ₑ + ‖y‖ₑ ^ 2 := add_sq _ _
    _ ≤ ‖x‖ₑ ^ 2 + (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) + ‖y‖ₑ ^ 2 := by gcongr
    _ = _ := by ring

open Classical in
/-- `U o` differs from `U o₀` only on `B`, which has weight at most `e` wherever `a` lives. -/
theorem comm_perm (v : O → ℂ) (hv : nsq v = 2) (U : O → Equiv.Perm D) (o₀ : O) (B : D → O → Prop)
    (hB : ∀ o d, B (U o d) = B d) (hU : ∀ o d, ¬ B d o → U o d = U o₀ d) (a : O → D → ℂ) {e : ℝ≥0∞}
    (he : ∀ o d, a o d ≠ 0 → nsq (fun o => if B d o then v o else 0) ≤ e) :
    ∑ o, ∑ d, ‖v o * ∑ o', v o' * (a o' (U o d) - a o' (U o' d))‖ₑ ^ 2 ≤
      32 * e * ∑ o, ∑ d, ‖a o d‖ₑ ^ 2 := by
  set u : D → O → ℂ := fun d o => if B d o then v o else 0 with hu
  set N := ∑ o, ∑ d, ‖a o d‖ₑ ^ 2 with hN
  set s : D → ℂ := fun d => ∑ o', v o' * a o' d with hs
  have huU : ∀ o d, u (U o d) = u d := fun o d => by simp only [hu, hB]
  have hμ : ∀ o d, nsq (u d) * ‖a o d‖ₑ ^ 2 ≤ e * ‖a o d‖ₑ ^ 2 := fun o d => by
    by_cases h : a o d = 0
    · simp [h]
    · gcongr; exact he o d h
  -- every permuted copy of the weighted norm is at most e N
  have hA : ∀ t : O → O, ∑ d, ∑ o, nsq (u d) * ‖a o (U (t o) d)‖ₑ ^ 2 ≤ e * N := fun t => by
    rw [Finset.sum_comm, hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp (U (t o)) fun d => e * ‖a o d‖ₑ ^ 2]
    exact Finset.sum_le_sum fun d _ => by rw [← huU (t o) d]; exact hμ _ _
  have hS : ∀ t : O → O, ∑ o, ∑ d, ‖u d o‖ₑ ^ 2 * ‖s (U (t o) d)‖ₑ ^ 2 ≤ 2 * (e * N) := fun t => by
    have : ∑ o, ∑ d, ‖u d o‖ₑ ^ 2 * ‖s (U (t o) d)‖ₑ ^ 2 = ∑ d, nsq (u d) * ‖s d‖ₑ ^ 2 := by
      simp only [nsq, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := D))]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← Equiv.sum_comp (U (t o)) fun d => ‖u d o‖ₑ ^ 2 * ‖s d‖ₑ ^ 2]
      simp only [huU]
    rw [this]
    calc _ ≤ ∑ d, nsq (u d) * (2 * ∑ o, ‖a o d‖ₑ ^ 2) := Finset.sum_le_sum fun d _ => by
          gcongr; exact (enorm_dot_sq v fun o => a o d).trans_eq (by rw [hv]; rfl)
      _ = 2 * ∑ d, ∑ o, nsq (u d) * ‖a o d‖ₑ ^ 2 := by
          simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          rw [hN, Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun o _ => by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => hμ o d
  have split : ∀ o d, v o * ∑ o', v o' * (a o' (U o d) - a o' (U o' d)) =
      u d o * (s (U o d) - s (U o₀ d)) - v o * ∑ o', u d o' * (a o' (U o' d) - a o' (U o₀ d)) := by
    intro o d
    have h1 : u d o * (s (U o d) - s (U o₀ d)) = v o * (s (U o d) - s (U o₀ d)) := by
      by_cases h : B d o
      · simp [hu, h]
      · simp [hU o d h]
    have h2 : ∀ o', u d o' * (a o' (U o' d) - a o' (U o₀ d)) =
        v o' * (a o' (U o' d) - a o' (U o₀ d)) := fun o' => by
      by_cases h : B d o'
      · simp [hu, h]
      · simp [hU o' d h]
    rw [h1]
    simp only [h2, hs, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun o' _ => ?_; ring
  have t1 : ∑ o, ∑ d, ‖u d o * (s (U o d) - s (U o₀ d))‖ₑ ^ 2 ≤ 8 * (e * N) := by
    calc _ ≤ ∑ o, ∑ d, (2 * (‖u d o‖ₑ ^ 2 * ‖s (U o d)‖ₑ ^ 2) +
          2 * (‖u d o‖ₑ ^ 2 * ‖s (U o₀ d)‖ₑ ^ 2)) := by
          gcongr with o _ d _
          rw [enorm_mul, mul_pow]
          exact (mul_le_mul_right (enorm_sub_sq_le _ _) _).trans_eq (by ring)
      _ ≤ 2 * (2 * (e * N)) + 2 * (2 * (e * N)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          gcongr
          exacts [by simpa only [Finset.mul_sum, id] using hS id, by simpa only [Finset.mul_sum] using hS fun _ => o₀]
      _ = _ := by ring
  have t2 : ∑ o, ∑ d, ‖v o * ∑ o', u d o' * (a o' (U o' d) - a o' (U o₀ d))‖ₑ ^ 2 ≤ 8 * (e * N) := by
    have : ∀ d, ‖∑ o', u d o' * (a o' (U o' d) - a o' (U o₀ d))‖ₑ ^ 2 ≤
        2 * ∑ o, nsq (u d) * ‖a o (U o d)‖ₑ ^ 2 + 2 * ∑ o, nsq (u d) * ‖a o (U o₀ d)‖ₑ ^ 2 := fun d => by
      refine (enorm_dot_sq _ _).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine (Finset.mul_sum _ _ _).trans_le ?_
      exact Finset.sum_le_sum fun o _ =>
        (mul_le_mul_right (enorm_sub_sq_le _ _) _).trans_eq (by ring)
    simp only [enorm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show ∑ o, ‖v o‖ₑ ^ 2 = 2 from hv]
    calc _ ≤ 2 * (2 * (e * N) + 2 * (e * N)) := by
          gcongr
          refine (Finset.sum_le_sum fun d _ => this d).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          exacts [hA id, hA fun _ => o₀]
      _ = _ := by ring
  simp only [split]
  calc _ ≤ ∑ o, ∑ d, (2 * ‖u d o * (s (U o d) - s (U o₀ d))‖ₑ ^ 2 +
        2 * ‖v o * ∑ o', u d o' * (a o' (U o' d) - a o' (U o₀ d))‖ₑ ^ 2) := by
        gcongr; exact enorm_sub_sq_le _ _
    _ ≤ 2 * (8 * (e * N)) + 2 * (8 * (e * N)) := by
        simp only [Finset.sum_add_distrib]
        simp only [← Finset.mul_sum (a := (2 : ℝ≥0∞))]
        gcongr
    _ = _ := by ring

end Sylvanite.Quantum
