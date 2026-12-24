import MoulinCores.Witness.Rows
import MoulinCores.Proof.Sampled.Rows
import MoulinCores.Statement.Rate

/-! # Two real rows with their chains meet the premises on sampled noise -/
noncomputable section
namespace MoulinCores.Witness

/-- **The rows 13 of 25 beside 12 and 17 of 25 beside 8, at the widths of their chains, are in bounds, and the chains fit.** -/
theorem chains_met : ∀ r ∈ [(alone, Chains.mk (11, 183952503) (3, 81)), (inRuns, ⟨(10, 131015505), (2, 30)⟩)],
    r.2.Fit ∧ Profile.Ok { r.1 with dev := r.2.dev } := by
  have a := rows.1 _ _ _ (rows.2 (320, 1, ⟨(11, 183952503), (3, 81)⟩) (by simp))
  have b := rows.1 _ _ _ (rows.2 (480, 9, ⟨(10, 131015505), (2, 30)⟩) (by simp))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨a.1, { alone_ok with widths := a.2 }⟩, b.1, { inRuns_ok with widths := b.2 }⟩

theorem root_le {a b s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (h : a ≤ (s * t) ^ 2 * b) : √a / t ≤ s * √b := by
  rw [div_le_iff₀ ht, mul_right_comm, ← Real.sqrt_sq (mul_nonneg hs ht.le), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h
/-- **Both rows at the widths of their chains meet the premise of the rate.** -/
theorem chains_priced : ∀ r ∈ [(alone, Chains.mk (11, 183952503) (3, 81)), (inRuns, ⟨(10, 131015505), (2, 30)⟩)],
    Profile.Priced { r.1 with dev := r.2.dev } := by
  obtain ⟨s2, s3, -, s10, s11, -⟩ := ChainRows.values
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨rfl, rfl, ⟨?_, ?_⟩, fun _ => le_rfl⟩, rfl, rfl, ⟨?_, ?_⟩, fun _ => le_rfl⟩
  · show width (11, 183952503) / 2 ^ 17 ≤ 1.0001 * √((smoothing 320 + 32 * 1183 ^ 2) / (1 : ℕ))
    rw [ChainRows.width_eq, ChainRows.squares_last, s11]
    exact root_le (by norm_num) (by norm_num) (by norm_num [smoothing, stepSize, Common.q])
  · show width (3, 81) ≤ 1.011 * √(1200 ^ 2 / (1 : ℕ))
    rw [ChainRows.width_eq, ChainRows.squares_last, s3, ← div_one √_]
    exact root_le (by norm_num) (by norm_num) (by norm_num)
  · show width (10, 131015505) / 2 ^ 17 ≤ 1.0001 * √((smoothing 480 + 32 * 1183 ^ 2) / (9 : ℕ))
    rw [ChainRows.width_eq, ChainRows.squares_last, s10]
    exact root_le (by norm_num) (by norm_num) (by norm_num [smoothing, stepSize, Common.q])
  · show width (2, 30) ≤ 1.011 * √(1200 ^ 2 / (9 : ℕ))
    rw [ChainRows.width_eq, ChainRows.squares_last, s2, ← div_one √_]
    exact root_le (by norm_num) (by norm_num) (by norm_num)

end MoulinCores.Witness
