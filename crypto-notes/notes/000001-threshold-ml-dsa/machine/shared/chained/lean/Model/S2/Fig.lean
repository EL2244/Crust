import Model.S2.Stmt
namespace E2E.S2
open MM Fields Classical Skel Skel.Q E2E.RO
namespace Fg
def Up (a b : Rat) : Prop := 0 ≤ a ∧ a ≤ b
theorem Up.add {a b c d : Rat} (h : Up a b) (k : Up c d) : Up (a + c) (b + d) :=
  ⟨Rat.add_nonneg h.1 k.1, by have := h.2; have := k.2; grind⟩
theorem Up.mul {a b c d : Rat} (h : Up a b) (k : Up c d) : Up (a * c) (b * d) := ⟨Rat.mul_nonneg h.1 k.1, mul_le_mul' h.2 k.2 h.1 k.1⟩
theorem Up.cast {a b : Nat} (h : a ≤ b) : Up a b := ⟨Rat.natCast_nonneg, Rat.natCast_le_natCast.2 h⟩
theorem Up.rfl {a : Rat} (h : 0 ≤ a) : Up a a := ⟨h, Rat.le_refl⟩
theorem Up.div {a b : Rat} (h : Up a b) (k : Nat) : Up (a / 2 ^ k) (b / 2 ^ k) := by
  rw [Rat.div_def, Rat.div_def]; exact h.mul (.rfl (inv_nonneg' (Rat.pow_nonneg (by decide))))
theorem Up.pow {a b : Rat} (h : Up a b) (k : Nat) : Up (a ^ k) (b ^ k) := ⟨Rat.pow_nonneg h.1, pow_le_pow_left h.1 h.2 k⟩
theorem Up.inv {e : Rat} (h : 0 < e) : Up e⁻¹ e⁻¹ := .rfl (inv_nonneg' (Rat.le_of_lt h))
macro "up" : tactic => `(tactic| repeat first
  | with_reducible apply Up.add | with_reducible apply Up.div | with_reducible apply Up.mul | with_reducible apply Up.pow
  | with_reducible assumption | (with_reducible refine Up.inv ?_); assumption | (with_reducible refine Up.cast ?_); omega
  | (with_reducible refine Up.rfl ?_); decide)
end Fg
end E2E.S2
