import Routines.Math.Ntt
/-! The layers of the transform, block by block. -/
namespace MlDsa.Pm

/-- The butterfly at place j of block b. -/
theorem fwd_at {l b j : Nat} (hl : l < 8) (w : Nat → Nat) (h1 : 2 * (128 / 2 ^ l) * b ≤ j)
    (h2 : j < 2 * (128 / 2 ^ l) * b + 128 / 2 ^ l) :
    fwdLayer (128 / 2 ^ l) w j = (w j + zeta (2 ^ l + b) * w (j + 128 / 2 ^ l) % 8380417) % 8380417 ∧
    fwdLayer (128 / 2 ^ l) w (j + 128 / 2 ^ l) =
      (w j + 8380417 - zeta (2 ^ l + b) * w (j + 128 / 2 ^ l) % 8380417) % 8380417 := by
  have e : j % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l ∧ ¬ (j + 128 / 2 ^ l) % (2 * (128 / 2 ^ l)) < 128 / 2 ^ l ∧
      128 / (128 / 2 ^ l) + j / (2 * (128 / 2 ^ l)) = 2 ^ l + b ∧
      128 / (128 / 2 ^ l) + (j + 128 / 2 ^ l) / (2 * (128 / 2 ^ l)) = 2 ^ l + b := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceDiv] at * <;> omega
  rw [fwdLayer, fwdLayer, if_pos e.1, if_neg e.2.1, e.2.2.1, e.2.2.2, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem inv_at {l b j : Nat} (hl : l < 8) (w : Nat → Nat) (h1 : 2 * 2 ^ l * b ≤ j) (h2 : j < 2 * 2 ^ l * b + 2 ^ l) :
    invLayer (2 ^ l) w j = (w j + w (j + 2 ^ l)) % 8380417 ∧
    invLayer (2 ^ l) w (j + 2 ^ l) = zeta (256 / 2 ^ l - 1 - b) * ((w (j + 2 ^ l) + 8380417 - w j) % 8380417) % 8380417 := by
  have e : j % (2 * 2 ^ l) < 2 ^ l ∧ ¬ (j + 2 ^ l) % (2 * 2 ^ l) < 2 ^ l ∧ (j + 2 ^ l) / (2 * 2 ^ l) = b := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] at * <;> omega
  rw [invLayer, invLayer, if_pos e.1, if_neg e.2.1, e.2.2, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

end MlDsa.Pm
