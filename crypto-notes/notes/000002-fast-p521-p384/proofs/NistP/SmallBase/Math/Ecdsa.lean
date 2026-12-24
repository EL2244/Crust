import NistP.SmallBase.Math.Comb
import NistP.Protocol.Ecdsa
import NistP.Protocol.Ecdh
import NistP.Spec.Twist
import Mathlib.Data.Nat.Size
/-! # The columns and the accumulator of a half scalar -/
namespace NistP.SmallBase
open Finset

variable {C : Curve} {s : Shape}

/-- What is added to the half scalar to get the signs. -/
def Shape.offset (s : Shape) (n : ℕ) : ℕ := (2 ^ (s.columns * s.teeth) - n) / 2

theorem Fits.col_le (u f g j : ℕ) : |s.col u f g j| ≤ s.bound := Shape.abs_val_le (s.abs_seg_le u _ _ j)

theorem Room.col_odd (h : Room C s) (u j : ℕ) {g : ℕ} (hg : 0 < g) : s.col u 0 g j % 2 = 1 := by
  have := (h.first_lt 0).trans_le (Shape.first_mono (s := s) hg)
  rw [Shape.col, Shape.val_parity h.columns h.teeth, Shape.seg, if_pos (by simpa [Shape.first_zero] using this), sg_odd]

theorem Fits.acc_all (h : Fits C s) {c k : ℕ} (hc : s.columns = c + 1) (hk : k < C.n) :
    acc (s.col (k + s.offset C.n) 0 s.count) c 0 = 2 * k - C.n := by
  have p := h.places
  have o := n_odd (C := C)
  have e : 2 ∣ 2 ^ (s.columns * s.teeth) := dvd_pow_self 2 (by have := h.columns; have := h.teeth; positivity)
  have := Shape.acc_all (s := s) h.plain hc (u := k + s.offset C.n) (by unfold Shape.offset; omega)
  unfold Shape.col
  rw [Shape.first_zero, Shape.first_count h.count.1, this, Shape.offset]
  have : ((2 : ℤ) ^ (s.columns * s.teeth)) = ((2 ^ (s.columns * s.teeth) : ℕ) : ℤ) := by push_cast; rfl
  omega

theorem Fits.acc_not_dvd (h : Fits C s) {c k : ℕ} (hc : s.columns = c + 1) (hk : k < C.n) {i : ℕ} (hi : i ≤ c) (h0 : i = 0 → k ≠ 0) :
    ¬ (C.n : ℤ) ∣ acc (s.col (k + s.offset C.n) 0 s.count) c i := by
  have sm := h.small
  refine not_dvd_odd (acc_odd (fun j => h.col_odd _ j h.count.1) hi) ?_
  match i with
  | 0 => rw [h.acc_all hc hk, abs_lt]; have := h0 rfl; omega
  | i + 1 =>
    have := two_abs_acc_le (S := s.bound) (n := C.n) (Fits.col_le (k + s.offset C.n) 0 s.count) (by omega) (top := c)
      (by rw [h.acc_all hc hk, abs_le]; omega) i (by omega)
    omega

theorem smul_two_sub (k : ℕ) (P : C.Point) : (2 * k - C.n : ℤ) • P = (2 * k : C.S) • P := by
  rw [← C.intCast_smul]; simp

/-- The loop of a verification has no third turn. -/
theorem no_third_turn (r : ℕ) : ¬ r + C.n + C.n < C.p := by have := C.p_lt_two_n; omega

theorem not_dvd_two {x : ℤ} (h : |x| < 2 * C.n) (h0 : x ≠ 0) (h1 : x ≠ C.n) (h2 : x ≠ -C.n) : ¬ (C.n : ℤ) ∣ x := by
  rintro ⟨m, rfl⟩
  have : (0 : ℤ) < C.n := by exact_mod_cast C.n_prime.pos
  rw [abs_mul, abs_of_pos this, mul_comm 2, mul_lt_mul_iff_right₀ this, abs_lt] at h
  obtain ⟨a, b⟩ := h
  interval_cases m <;> simp at h0 h1 h2

end NistP.SmallBase
