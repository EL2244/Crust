import Mathlib.Data.Sign.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! # Sums over cycles of signs by transfer matrices, and digits of a sum of powers -/
namespace Graupel.Filter
open Finset SignType
variable {R : Type} [CommSemiring R]

theorem path_sum (M : Matrix SignType SignType R) (n : ℕ) (f : SignType → SignType → R) :
    ∑ v : Fin (n + 1) → SignType, (∏ t : Fin n, M (v t.castSucc) (v t.succ)) * f (v 0) (v (Fin.last n)) =
      ∑ x, ∑ y, (M ^ n) x y * f x y := by
  induction n generalizing f with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) SignType).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => SignType).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last,
      ← Fin.succ_castSucc, pow_succ', Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, ← sum_congr rfl fun m _ => sum_congr rfl fun y _ => show (M ^ n) m y * (M x m * f x y) = _ by ring,
      ← ih fun m y => M x m * f x y]
    exact sum_congr rfl fun v _ => by ring
/-- A matrix that is unchanged when both signs are turned. -/
def mat (e : R × R × R × R × R) : Matrix SignType SignType R
  | 0, 0 => e.1 | 0, _ => e.2.1 | _, 0 => e.2.2.1
  | 1, 1 => e.2.2.2.1 | -1, -1 => e.2.2.2.1 | _, _ => e.2.2.2.2
def sq5 (e : R × R × R × R × R) : R × R × R × R × R :=
  (e.1 * e.1 + 2 * (e.2.1 * e.2.2.1), e.2.1 * (e.1 + e.2.2.2.1 + e.2.2.2.2), e.2.2.1 * (e.1 + e.2.2.2.1 + e.2.2.2.2),
    e.2.1 * e.2.2.1 + e.2.2.2.1 * e.2.2.2.1 + e.2.2.2.2 * e.2.2.2.2, e.2.1 * e.2.2.1 + 2 * (e.2.2.2.1 * e.2.2.2.2))
theorem sum_sign (f : SignType → R) : ∑ x, f x = f 0 + f (-1) + f 1 := by
  rw [univ_eq, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]
theorem mat_sq (e : R × R × R × R × R) : mat e * mat e = mat (sq5 e) := by
  ext x y
  rw [Matrix.mul_apply, sum_sign]
  cases x <;> cases y <;> (show _ * _ + _ * _ + _ * _ = _; simp only [mat, sq5]; ring)
theorem mat_pow (e : R × R × R × R × R) (m : ℕ) : mat e ^ 2 ^ m = mat (sq5^[m] e) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, sq, mat_sq, Function.iterate_succ_apply']
/-- The sum over a cycle of 2 ^ m signs whose last edge turns the sign. -/
theorem cycle_sum (e : R × R × R × R × R) {m n : ℕ} (h : n + 1 = 2 ^ m) :
    ∑ v : Fin (n + 1) → SignType, (∏ t : Fin n, mat e (v t.castSucc) (v t.succ)) * mat e (v (Fin.last n)) (-v 0) =
      (sq5^[m] e).1 + 2 * (sq5^[m] e).2.2.2.2 := by
  rw [path_sum (mat e) n fun x y => mat e y (-x)]
  simp only [← Matrix.mul_apply, ← pow_succ, h, mat_pow, sum_sign]
  show mat _ 0 0 + mat _ (-1) 1 + mat _ 1 (-1) = _
  simp only [mat]; ring
theorem digit_count {X : Type} (s : Finset X) (e : X → ℕ) {B j J : ℕ} (hB : #s < B) (hj : j < J) :
    (∑ x ∈ s, B ^ e x) % B ^ J / B ^ j % B = #{x ∈ s | e x = j} := by
  have B0 : 0 < B := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [add_assoc, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self B d.succ_ne_zero),
    ← sum_filter_add_sum_filter_not s (e · < j), ← sum_filter_add_sum_filter_not (s.filter (¬ e · < j)) (e · = j)]
  have low : ∑ x ∈ s with e x < j, B ^ e x < B ^ j := by
    cases j with
    | zero => simp
    | succ j =>
      refine (sum_le_card_nsmul _ _ (B ^ j) fun x hx => Nat.pow_le_pow_right B0 (Nat.lt_succ_iff.1 (mem_filter.1 hx).2)).trans_lt ?_
      rw [pow_succ', smul_eq_mul]
      exact Nat.mul_lt_mul_of_pos_right ((card_filter_le ..).trans_lt hB) (Nat.pow_pos B0)
  have mid : ∑ x ∈ s.filter (¬ e · < j) with e x = j, B ^ e x = B ^ j * #{x ∈ s | e x = j} := by
    rw [filter_filter, filter_congr (q := (e · = j)) fun x _ => by omega, sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]]
    simp [mul_comm]
  obtain ⟨h, high⟩ : B ^ j * B ∣ ∑ x ∈ s.filter (¬ e · < j) with ¬ e x = j, B ^ e x := dvd_sum fun x hx => by
    simp only [mem_filter] at hx
    rw [← pow_succ]; exact pow_dvd_pow _ (by omega)
  rw [mid, high, mul_assoc, ← mul_add, Nat.add_mul_div_left _ _ (Nat.pow_pos B0), Nat.div_eq_of_lt low, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((card_filter_le ..).trans_lt hB)]
end Graupel.Filter
