import MoulinCores.Proof.Sampled.Rows

/-! # Chains by the rule exist -/
noncomputable section
namespace MoulinCores
open Common Moulin.Sampler Classical
namespace ChainRows

/-- A width between two chains has a chain by the rule. -/
theorem picked_between {W : ℝ} {n : ℕ} (lo : width (1, 0) < W) (hi : W ≤ width (n + 1, 0)) : ∃ d, Picked W d ∧ 1 ≤ d.1 ∧ d.1 ≤ n := by
  have ex : ∃ m, W ≤ width (m + 1, 0) := ⟨n, hi⟩
  have m1 : 1 ≤ Nat.find ex := Nat.pos_of_ne_zero fun e => by have := Nat.find_spec ex; rw [e] at this; exact this.not_gt lo
  have below : width (Nat.find ex, 0) < W := by
    have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    rwa [Nat.sub_add_cancel m1, not_le] at this
  have ex' : ∃ a, W ≤ width (Nat.find ex, a) := ⟨_, width_succ _ ▸ Nat.find_spec ex⟩
  exact ⟨(Nat.find ex, Nat.find ex'), ⟨below, Nat.find_spec ex, Nat.find_spec ex', fun _ h => Nat.find_min' ex' h⟩, m1, Nat.find_min' ex hi⟩
theorem squares_one : squares 1 0 = 1 := by decide +kernel
end ChainRows
open ChainRows

theorem chainsExist : ChainsExist := by
  intro k h hk h1 h2
  have a1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have a2 : (h : ℝ) ≤ 256 := by exact_mod_cast h2
  obtain ⟨-, -, s4, -, -, s12⟩ := values
  have v0 : 0 ≤ smoothing k ∧ smoothing k ≤ 2 * 10 ^ 9 := by rcases hk with rfl | rfl | rfl <;> norm_num [smoothing, stepSize]
  have low {V : ℝ} (hV : 1200 ^ 2 ≤ V) : 5625 ≤ V / h := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have high {V : ℝ} (hV : 0 ≤ V) : V / h ≤ V := div_le_self hV a1
  obtain ⟨d, pd, d1, d2⟩ := picked_between (W := 2 ^ 17 * (deviation k h).1) (n := 11)
    (by rw [first_eq, width_eq, squares_one]
        exact Real.sqrt_lt_sqrt (by positivity) (by have := low (V := smoothing k + 32 * 1183 ^ 2) (by linarith); norm_num at this ⊢; linarith))
    (by rw [first_eq, width_eq, s12]
        exact Real.sqrt_le_sqrt (by have := high (V := smoothing k + 32 * 1183 ^ 2) (by linarith); norm_num at this ⊢; linarith))
  obtain ⟨e, pe, e1, e2⟩ := picked_between (W := (deviation k h).2) (n := 3)
    (by rw [second_eq, width_eq, squares_one]
        exact Real.sqrt_lt_sqrt (by positivity) (by have := low (V := 1200 ^ 2) le_rfl; norm_num at this ⊢; linarith))
    (by rw [second_eq, width_eq, s4]
        exact Real.sqrt_le_sqrt (by have := high (V := 1200 ^ 2) (by norm_num); norm_num at this ⊢; linarith))
  exact ⟨⟨d, e⟩, pd, pe, ⟨d1, d2⟩, e1, e2⟩

end MoulinCores
