import MoulinCores.Statement.Sampled

/-! # The rule for chains, and the rows of the table -/
noncomputable section
namespace MoulinCores
open Common Moulin.Sampler
namespace ChainRows

/-- The sum of the squares of the weights. -/
def squares (m a : ℕ) : ℕ := ((weights m a).map (· ^ 2)).sum
theorem width_eq (m a : ℕ) : width (m, a) = √(13.2 ^ 2 * squares m a) := by
  rw [width, spread, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), squares, Nat.cast_list_sum, List.map_map]
  simp only [Function.comp_def, Nat.cast_pow]
theorem squares_last (m a : ℕ) : squares m a = squares m 0 + a ^ 2 := by
  by_cases h : a = 0 <;> simp [squares, weights, h]
theorem squares_succ (m : ℕ) : squares (m + 1) 0 = squares m (w (m + 1)) := by
  rw [squares_last m]; simp [squares, weights, List.range'_concat, add_comm]
theorem width_succ (m : ℕ) : width (m + 1, 0) = width (m, w (m + 1)) := by rw [width_eq, width_eq, squares_succ]
theorem Picked.le {W : ℝ} {d : ℕ × ℕ} (h : Picked W d) : d.2 ≤ w (d.1 + 1) ∧ W ≤ width d :=
  ⟨h.2.2.2 (show W ≤ width (d.1, w (d.1 + 1)) from width_succ d.1 ▸ h.2.1), h.2.2.1⟩

/-- The rule, on squares. -/
theorem picked_of {W V : ℝ} (hW : W = √V) (m a : ℕ) (h1 : 13.2 ^ 2 * (squares m 0 : ℝ) < V) (h2 : V ≤ 13.2 ^ 2 * squares (m + 1) 0)
    (h3 : V ≤ 13.2 ^ 2 * (squares m 0 + (a + 1) ^ 2 : ℝ)) (h4 : 13.2 ^ 2 * (squares m 0 + a ^ 2 : ℝ) < V) : Picked W (m, a + 1) := by
  subst hW
  refine ⟨?_, ?_, ?_, fun b hb => ?_⟩
  · rw [width_eq]; exact Real.sqrt_lt_sqrt (by positivity) h1
  · rw [width_eq]; exact Real.sqrt_le_sqrt h2
  · show _ ≤ width (m, a + 1)
    rw [width_eq, squares_last]; exact Real.sqrt_le_sqrt (by push_cast; exact h3)
  · by_contra lt
    have hb : √V ≤ width (m, b) := hb
    have le : (b : ℝ) ≤ a := by exact_mod_cast Nat.le_of_lt_succ (not_le.1 lt)
    rw [width_eq, squares_last] at hb
    refine hb.not_gt (Real.sqrt_lt_sqrt (by positivity) (lt_of_le_of_lt ?_ h4))
    push_cast
    gcongr
theorem first_eq (k h : ℕ) : 2 ^ 17 * (deviation k h).1 = √(2 ^ 34 * ((smoothing k + 32 * 1183 ^ 2) / h)) := by
  rw [Real.sqrt_mul (by norm_num), show (2 : ℝ) ^ 34 = (2 ^ 17) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; rfl
theorem second_eq (k h : ℕ) : (deviation k h).2 = √(1200 ^ 2 / h) := rfl
theorem values : squares 2 0 = 37 ∧ squares 3 0 = 1718 ∧ squares 4 0 = 80679 ∧ squares 10 0 = 867286235128435 ∧ squares 11 0 = 40743991791337111 ∧
    squares 12 0 = 1914100327957715672 := by decide +kernel
end ChainRows
open ChainRows

theorem rows : Rows := by
  refine ⟨fun d k h b => ?_, ?_⟩
  · have x := Picked.le b.1; have y := Picked.le b.2.1
    refine ⟨⟨⟨b.2.2.1.1, b.2.2.1.2, x.1⟩, b.2.2.2.1, b.2.2.2.2, y.1⟩, ?_, y.2⟩
    show _ ≤ width d.first / 2 ^ 17
    rw [le_div_iff₀ (by norm_num), mul_comm]; exact x.2
  · obtain ⟨s2, s3, s4, s10, s11, s12⟩ := values
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Chains.ByRule]
    refine ⟨⟨picked_of (first_eq _ _) 11 183952502 ?_ ?_ ?_ ?_, picked_of (second_eq _ _) 3 80 ?_ ?_ ?_ ?_, by norm_num⟩,
      ⟨picked_of (first_eq _ _) 11 254385451 ?_ ?_ ?_ ?_, picked_of (second_eq _ _) 3 80 ?_ ?_ ?_ ?_, by norm_num⟩,
      ⟨picked_of (first_eq _ _) 11 348636121 ?_ ?_ ?_ ?_, picked_of (second_eq _ _) 3 80 ?_ ?_ ?_ ?_, by norm_num⟩,
      ⟨picked_of (first_eq _ _) 10 131015504 ?_ ?_ ?_ ?_, picked_of (second_eq _ _) 2 29 ?_ ?_ ?_ ?_, by norm_num⟩,
      picked_of (first_eq _ _) 10 107780551 ?_ ?_ ?_ ?_, picked_of (second_eq _ _) 2 24 ?_ ?_ ?_ ?_, by norm_num⟩ <;>
    norm_num [s2, s3, s4, s10, s11, s12, smoothing, stepSize]

end MoulinCores
