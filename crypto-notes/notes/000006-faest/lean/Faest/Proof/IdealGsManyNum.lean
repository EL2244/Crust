import Faest.Proof.IdealGsDefs
import Faest.Proof.Padm
import Faest.Proof.MuPrpIdeal
/-! The numbers for `many_bound`. -/
namespace Faest.Ideal.Gs.Many

/-- The base of the exponential moment at depth `d`. -/
def z (c d : Nat) : Rat := 1 + 100 / (100 * c - 51 * d)

def start (s : ParamSet) : Nat := if !s.params.em then 32 else if s = .em128f then 10 else 16

def Steps (c D : Nat) : Prop := ∀ d ≤ D, 1 ≤ z c d ∧ z c d ≤ z c D ∧
  (z c d - 1) * (1 + 1 / 2 ^ 100) < 2 ∧
  (2 + (z c d - 1) * (1 + 1 / 2 ^ 100)) / (2 - (z c d - 1) * (1 + 1 / 2 ^ 100)) ≤ z c (d + 1)

instance (c D) : Decidable (Steps c D) := by unfold Steps; infer_instance

def depthOf (s : ParamSet) : Nat := Ctx.depth (2 * s.params.L - 2)

theorem steps (s : ParamSet) : Steps (start s) (depthOf s) := by cases s <;> decide +kernel

theorem last (s : ParamSet) :
    z (start s) (depthOf s) ^ (s.params.N 1 * if s.params.em then 1 else 128) * 2 ^ (2 * s.params.lam + 130) ≤
      z (start s) 0 ^ (most s + 1) := by cases s <;> decide +kernel

theorem sizes (s : ParamSet) : (s.params.L + 1) * 32 ≤ 2 ^ 22 ∧ s.params.lam ≤ 256 ∧ 2 ≤ s.params.L ∧ 2 ≤ s.params.tau := by
  cases s <;> decide +kernel

/-- One level of the recursion. -/
theorem level {c D d : Nat} (h : Steps c D) (hd : d ≤ D) {γ : Rat} (h0 : 0 ≤ γ) (hγ : γ ≤ 1 + 1 / 2 ^ 100) (κ m : Nat) :
    (1 + (z c d - 1) * γ * (m / 2 ^ κ)) ^ 2 ^ κ ≤ z c (d + 1) ^ m := by
  obtain ⟨h1, -, h2, h3⟩ := h d hd
  generalize z c d = y at *
  generalize hε : (1 : Rat) + 1 / 2 ^ 100 = g at *
  have hN : (0 : Rat) < 2 ^ κ := Rat.pow_pos (by decide)
  have hy : 0 ≤ y - 1 := by grind
  have ha : 0 ≤ (y - 1) * g := Rat.mul_nonneg hy (by grind)
  have hi : 0 ≤ ((2 : Rat) ^ κ)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hN)
  have hx : 0 ≤ (y - 1) * g / 2 ^ κ := Rat.mul_nonneg ha hi
  have hm : (0 : Rat) ≤ m / 2 ^ κ := Rat.mul_nonneg Rat.natCast_nonneg hi
  have e : ((2 ^ κ : Nat) : Rat) * ((y - 1) * g / 2 ^ κ) = (y - 1) * g := by
    rw [Rat.natCast_pow]; have := Rat.mul_inv_cancel _ (Rat.ne_of_gt hN); simp only [Rat.div_def]
    show (2 : Rat) ^ κ * _ = _; grind
  have a1 : 1 + (y - 1) * γ * (m / 2 ^ κ) ≤ 1 + m * ((y - 1) * g / 2 ^ κ) := by
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hγ hy) hm
    simp only [Rat.div_def] at *; grind
  have a0 : 0 ≤ 1 + (y - 1) * γ * (m / 2 ^ κ) := by
    have := Rat.mul_nonneg (Rat.mul_nonneg hy h0) hm; grind
  have a2 := pow_le_pade hx (2 ^ κ) (by rw [e]; exact h2)
  rw [e] at a2
  refine Rat.le_trans (pow_le_pow_of_le a0 (Rat.le_trans a1 (one_add_mul_le hx m)) _) ?_
  rw [← rat_pow_mul, Nat.mul_comm, rat_pow_mul]
  exact pow_le_pow_of_le (Rat.pow_nonneg (by grind)) (Rat.le_trans a2 h3) _

end Faest.Ideal.Gs.Many
