/-! `rfl`, and so `rw`, closes goals of the form a ≤ a on numbers. -/
attribute [refl] Nat.le_refl Int.le_refl Rat.le_refl
