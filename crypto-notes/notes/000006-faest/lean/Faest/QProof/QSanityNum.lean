import Faest.Spec.QStatement
/-! `rtUp`, an upper bound on the square root of a rational number for evaluating the bounds, and all-zero tables.
Newton's method runs for a fixed number of steps and the result is checked, so `rtUp_root` holds for every input. -/
namespace Faest
open Ctx

def newton (n : Nat) : Nat → Nat → Nat
  | 0, s => s
  | f + 1, s => let s' := (s + n / s) / 2; if s' < s then newton n f s' else s

/-- The binary logarithm of `n < 2 ^ 2 ^ k`, by bisection. -/
def lg : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n >>> 2 ^ k = 0 then lg k n else 2 ^ k + lg k (n >>> 2 ^ k)

def rtUp (x : Rat) : Rat :=
  let n := x.num.toNat * 2 ^ 1024 / x.den + 1
  let s := newton n 64 (2 ^ (lg 12 n / 2 + 1)) + 1
  if x * (2 ^ 512 * 2 ^ 512) ≤ (s : Rat) * s then (s : Rat) / 2 ^ 512 else x + 1

theorem rtUp_root : IsRoot rtUp := by
  intro x hx
  unfold rtUp
  simp only []
  generalize newton _ _ _ = s
  have hp : (0 : Rat) < 2 ^ 512 := Rat.pow_pos (by decide)
  generalize (2 : Rat) ^ 512 = c at *
  split
  · rename_i h
    have hs : (0 : Rat) < ((s + 1 : Nat) : Rat) := Rat.natCast_pos.2 (Nat.succ_pos s)
    generalize ((s + 1 : Nat) : Rat) = a at *
    have hi : 0 < c⁻¹ := Rat.inv_pos.2 hp
    have hc : c * c⁻¹ = 1 := Rat.mul_inv_cancel c (by grind)
    rw [Rat.div_def]
    refine ⟨Rat.mul_pos hs hi, ?_⟩
    have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.mul_pos hi hi))
    have e : x * (c * c) * (c⁻¹ * c⁻¹) = x := by
      have : x * (c * c) * (c⁻¹ * c⁻¹) = x * ((c * c⁻¹) * (c * c⁻¹)) := by grind
      rw [this, hc]; grind
    rw [e] at h2
    have e2 : a * a * (c⁻¹ * c⁻¹) = a * c⁻¹ * (a * c⁻¹) := by grind
    rwa [e2] at h2
  · have := Rat.mul_nonneg hx hx
    constructor <;> grind

def tab0 (P : Params) : Tables P :=
  ⟨fun _ => 0, 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0⟩

end Faest
