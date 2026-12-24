import Complete.Defs
import Complete.Closed
/-! The chance of a hint at one place against the weights. -/
namespace MlDsa.Complete
set_option maxRecDepth 100000

theorem e_range : 0 ≤ e ∧ e ≤ 1 := by decide +kernel
theorem ex_mono {x y : Nat} (h : x ≤ y) : ex x ≤ ex y :=
  Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)))) _
theorem wt_mono (x y : Nat) (h : x ≤ y) : wt x ≤ wt y := Nat.add_le_add_left (ex_mono h) _
theorem near (x : Nat) (hx : 0 ≤ x ∧ x < 0 + 4 * 8192) : (1 - e) ^ wt x * (523535 : Nat) ≤ ((523535 - (x - 120) : Nat) : Rat) :=
  weights_of e_range.1 e_range.2 (p := 65535) (E := 65536) (R := 68451562846) (S := 2 ^ 36) (g := 256) wt_mono
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) x hx
theorem far (x : Nat) (hx : 32768 ≤ x ∧ x < 32768 + 256 * 833) : (1 - e) ^ wt x * (523535 : Nat) ≤ ((523535 - (x - 120) : Nat) : Rat) :=
  weights_of e_range.1 e_range.2 (p := 65535) (E := 65536) (R := 68451562846) (S := 2 ^ 36) (g := 256) wt_mono
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) x hx
theorem weights : Weights := fun x hx =>
  if h : x < 32768 then near x (by omega) else far x (by unfold xmax at hx; omega)
end MlDsa.Complete
