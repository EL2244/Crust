import Sylvanite.Spec.Lemmas.Math.PkCert.GroupMore
/-!
`c2 u` = 2cos(πu/512), with |c2 u| ≤ 2 and a product recurrence, plus rational lower and upper bounds on
2cos(π/2^(n+1)) certified by sign checks on iterates of x ↦ x² − 2.
-/
namespace Sylvanite.Math.PkCert
open Real

noncomputable def c2 (u : ℕ) : ℝ := 2 * cos (π * u / 512)

theorem abs_c2 (u : ℕ) : |c2 u| ≤ 2 := by
  rw [c2, abs_mul, abs_two]; linarith [abs_cos_le_one (π * u / 512)]

theorem c2_add (u v : ℕ) : c2 (2 * u + v) = c2 u * c2 (u + v) - c2 v := by
  have e1 : π * ((2 * u + v : ℕ) : ℝ) / 512 = π * (u + v : ℕ) / 512 + π * u / 512 := by
    push_cast; ring
  have e2 : π * (v : ℝ) / 512 = π * (u + v : ℕ) / 512 - π * u / 512 := by push_cast; ring
  rw [c2, c2, c2, c2, e1, e2, cos_add, cos_sub]; ring

def dbl (x : ℚ) : ℚ := x ^ 2 - 2

theorem cos_half_sq (n : ℕ) : (2 * cos (π / 2 ^ (n + 2))) ^ 2 - 2 = 2 * cos (π / 2 ^ (n + 1)) := by
  have : π / 2 ^ (n + 1) = 2 * (π / 2 ^ (n + 2)) := by field_simp; ring
  rw [this, cos_two_mul]; ring

theorem cos_half_nonneg (n : ℕ) : 0 ≤ 2 * cos (π / 2 ^ (n + 1)) := by
  have h1 : 0 ≤ π / 2 ^ (n + 1) := by positivity
  have h2 : π / 2 ^ (n + 1) ≤ π / 2 :=
    div_le_div_of_nonneg_left pi_pos.le two_pos (le_self_pow₀ one_le_two (by omega))
  have := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h2
  linarith

theorem lo_le (n : ℕ) (x : ℚ) (h : dbl^[n] x ≤ 0) : (x : ℝ) ≤ 2 * cos (π / 2 ^ (n + 1)) := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    have := ih (dbl x) h
    rw [← cos_half_sq, dbl] at this
    push_cast at this
    exact (abs_le_of_sq_le_sq' (by linarith) (cos_half_nonneg (n + 1))).2

def hiOk : ℕ → ℚ → Bool
  | 0, x => 0 ≤ x
  | n + 1, x => 0 ≤ x && hiOk n (dbl x)

theorem le_hi (n : ℕ) (x : ℚ) (h : hiOk n x = true) : 2 * cos (π / 2 ^ (n + 1)) ≤ (x : ℝ) := by
  induction n generalizing x with
  | zero => simpa [hiOk] using h
  | succ n ih =>
    simp only [hiOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih (dbl x) h.2
    rw [← cos_half_sq, dbl] at this
    push_cast at this
    exact (abs_le_of_sq_le_sq' (by linarith) (by exact_mod_cast h.1)).2

end Sylvanite.Math.PkCert
