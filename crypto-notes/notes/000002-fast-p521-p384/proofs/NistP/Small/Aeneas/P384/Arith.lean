import Mathlib.Tactic
/-! # The arithmetic of the folds -/
namespace NistP.Small.Aeneas.F384
set_option exponentiation.threshold 1000

theorem shifted {h0 h1 h2 h3 : ℕ} (a : h0 < 2 ^ 64) (b : h1 < 2 ^ 64) (c : h2 < 2 ^ 64) (d : h3 ≤ 1) :
    h0 * 2 ^ 32 % 2 ^ 64 + 2 ^ 64 * (h1 % 2 ^ 32 * 2 ^ 32 + h0 / 2 ^ 32) + 2 ^ 128 * (h2 % 2 ^ 32 * 2 ^ 32 + h1 / 2 ^ 32) + 2 ^ 192 * (h3 % 2 ^ 32 * 2 ^ 32 + h2 / 2 ^ 32) =
      2 ^ 32 * (h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 + 2 ^ 192 * h3) ∧ h3 % 2 ^ 32 * 2 ^ 32 + h2 / 2 ^ 32 < 2 ^ 33 := by
  rw [show 2 ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt (show h3 < 2 ^ 32 by omega)]
  have e0 := Nat.mod_add_div h0 (2 ^ 32); have e1 := Nat.mod_add_div h1 (2 ^ 32); have e2 := Nat.mod_add_div h2 (2 ^ 32)
  refine ⟨?_, by omega⟩
  zify at e0 e1 e2 ⊢
  linear_combination 2 ^ 32 * e0 + 2 ^ 96 * e1 + 2 ^ 160 * e2

/-- (y − 1)·e is not negative, and its top word is small. -/
theorem no_borrow {s0 t0 c1 e0 e1 e2 e3 f0 f1 f2 f3 b : ℕ} (h0 : t0 + e0 = s0 + 2 ^ 64 * c1) (l0 : t0 < 2 ^ 64) (c : c1 ≤ 1) (l : e0 < 2 ^ 64 ∧ e1 < 2 ^ 64 ∧ e2 < 2 ^ 64 ∧ e3 < 2 ^ 33)
    (k : f0 < 2 ^ 64 ∧ f1 < 2 ^ 64 ∧ f2 < 2 ^ 64 ∧ f3 < 2 ^ 64)
    (h : f0 + 2 ^ 64 * f1 + 2 ^ 128 * f2 + 2 ^ 192 * f3 + (e1 + 2 ^ 64 * e2 + 2 ^ 128 * e3) + c1 = e0 + 2 ^ 64 * e1 + 2 ^ 128 * e2 + 2 ^ 192 * e3 + 2 ^ 256 * b) : b = 0 ∧ f3 < 2 ^ 33 := by
  have : c1 ≤ e0 := by omega
  have : b = 0 := by
    by_contra
    have : 2 ^ 256 ≤ 2 ^ 256 * b := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  subst this
  refine ⟨rfl, ?_⟩
  by_contra
  nlinarith

/-- lo: nine words, H: three above them; after the first fold T and h, after the second W and c. -/
theorem folded {p δ lo H T h W c : ℕ} (hp : p + δ = 2 ^ 384) (hδ : δ < 2 ^ 129) (h1 : T + 2 ^ 384 * h = lo + 2 ^ 192 * H * δ + 2 ^ 384) (h2 : W + 2 ^ 384 * c = T + h * δ)
    (hT : T < 2 ^ 384) (hW : W < 2 ^ 384) (hh : h < 2 ^ 193) (hc : c ≤ 1) : (W + if c = 1 then 0 else p) % 2 ^ 384 = (lo + 2 ^ 576 * H) % p := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have b : (k + 1) * δ < 2 ^ 193 * 2 ^ 129 := Nat.mul_lt_mul'' hh hδ
  have e : lo + 2 ^ 576 * H = T + k * δ + p * (k + 2 ^ 192 * H) := by zify at h1 hp ⊢; linear_combination -h1 - (k + 2 ^ 192 * H) * hp
  rw [e, Nat.add_mul_mod_self_left]
  rw [add_mul, one_mul] at h2 b
  generalize k * δ = q at *
  split
  · subst c
    rw [add_zero, Nat.mod_eq_of_lt hW, show T + q = W + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · obtain rfl : c = 0 := by omega
    rw [show W + p = T + q + 2 ^ 384 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end NistP.Small.Aeneas.F384
