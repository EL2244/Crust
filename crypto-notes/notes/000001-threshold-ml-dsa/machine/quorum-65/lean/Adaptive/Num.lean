import Adaptive.Stmt
import Moulin.JNum
import Model.AX.Stmt
import Model.AM.Eng
/-! The small terms. -/
namespace Threshold.Moulin
open E2E.RO E2E.AK E2E.AX
set_option exponentiation.threshold 3000

/-- The loss of the byte layer. -/
def byteLoss (a : Nat) : Rat := (a : Rat) ^ 2 / 2 ^ 512 + (1 / 2 ^ 278 + a / 2 ^ 400)
theorem sets_eq : ∀ n f, sets n f = E2E.AD.UB.B n f
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, f + 1 => by rw [sets, E2E.AD.UB.B, sets_eq n, sets_eq n]
theorem byteLoss_le {x y a : Nat} (hx : x ≤ a) (hy : y ≤ a) : (x : Rat) ^ 2 / 2 ^ 512 + (1 / 2 ^ 278 + y / 2 ^ 400) ≤ byteLoss a := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have h1 : (x : Rat) ≤ a := Rat.natCast_le_natCast.2 hx
  have h2 : (y : Rat) ≤ a := Rat.natCast_le_natCast.2 hy
  have s1 : (x : Rat) * x ≤ a * a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (z x)) (Rat.mul_le_mul_of_nonneg_right h1 (z a))
  simp only [byteLoss]; grind
theorem smallA_le {γ : Rat} (hγ : 0 ≤ γ) {x a n p k r : Nat} (hN : x + 2 ^ 15 * (2 * n) ≤ a) :
    roLossA ⟨p, k, r⟩ γ x (2 * n) + byteLoss a ≤ deltaA γ a n (k * r) := by
  have z : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have hn : 65536 * n ≤ a := by omega
  unfold roLossA
  dsimp only
  generalize x + 2 ^ 15 * (2 * n) = N at *
  generalize k * r = c
  have h1 : (N : Rat) ≤ a := Rat.natCast_le_natCast.2 hN
  have h3 : 65536 * (n : Rat) ≤ a := by have := Rat.natCast_le_natCast.2 hn; rwa [Rat.natCast_mul] at this
  have s1 : (N : Rat) * N ≤ a * a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h1 (z N)) (Rat.mul_le_mul_of_nonneg_right h1 (z a))
  have s3 : (N : Rat) * N * γ ≤ a * a * γ := Rat.mul_le_mul_of_nonneg_right s1 hγ
  have s4 : 0 ≤ (c : Rat) * n * γ := Rat.mul_nonneg (Rat.mul_nonneg (z c) (z n)) hγ
  have s7 : 0 ≤ (N : Rat) * N := Rat.mul_nonneg (z N) (z N)
  have s8 : 0 ≤ (N : Rat) * N * γ := Rat.mul_nonneg s7 hγ
  have := z n; have := z a
  simp only [δAlias, δBox, deltaA, byteLoss, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
  grind
end Threshold.Moulin
