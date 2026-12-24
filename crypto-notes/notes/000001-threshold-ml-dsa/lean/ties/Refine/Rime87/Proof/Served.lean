import Refine.Rime87.Statement.World
/-! # The rows that a mode serves -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
theorem listed_cases {ρ : Row} (h : ρ ∈ listed) :
    (Form.mode = .flags ∧ ρ ∈ flagRows) ∨ (Form.mode ≠ .flags ∧ ρ ∈ masked ∧ (Form.mode = .wanted → 3 ≤ ρ.t)) := by
  unfold listed at h
  cases e : Form.mode <;> simp only [e, List.mem_filter, decide_eq_true_eq] at h <;> simp [h]
theorem listed_of {ρ : Row} (h : ρ ∈ masked) (h1 : Form.mode ≠ .flags) (h2 : Form.mode = .wanted → 3 ≤ ρ.t) : ρ ∈ listed := by
  unfold listed
  cases e : Form.mode <;> simp_all
theorem listed_rows {ρ : Row} (h : ρ ∈ listed) : ρ ∈ rows := by
  obtain ⟨-, h⟩ | ⟨-, h, -⟩ := listed_cases h
  · exact List.mem_of_mem_drop h
  · rcases List.mem_append.1 h with h | h
    exacts [List.mem_of_mem_drop (List.mem_of_mem_take h), List.mem_of_mem_take h]
theorem lower_served {ρ : Row} (h : ρ ∈ listed) {K : ℕ} (a : ρ.t < K) (b : K ≤ ρ.K) (c : ¬ Form.fewer → K = ρ.K) :
    { ρ with K := K } ∈ served := by
  unfold served
  split
  · exact List.mem_flatMap.2 ⟨ρ, h, Row.mem_fewer.2 ⟨K, a, b, rfl⟩⟩
  · rw [c ‹_›]; exact h
theorem listed_served {ρ : Row} (h : ρ ∈ listed) : ρ ∈ served :=
  lower_served h (allowed_sizes ρ (listed_rows h)).2.1 le_rfl fun _ => rfl
/-- A served row is a listed row with its own K or, under the option, with fewer attempts. -/
theorem served_from {ρ : Row} (h : ρ ∈ served) :
    ∃ ρ₀ ∈ listed, ∃ K, ρ₀.t < K ∧ K ≤ ρ₀.K ∧ ρ = { ρ₀ with K := K } ∧ (¬ Form.fewer → K = ρ₀.K) := by
  unfold served at h
  split at h
  · obtain ⟨ρ₀, m, h⟩ := List.mem_flatMap.1 h
    obtain ⟨K, a, b, e⟩ := Row.mem_fewer.1 h
    exact ⟨ρ₀, m, K, a, b, e, fun n => absurd ‹_› n⟩
  · exact ⟨ρ, h, ρ.K, (allowed_sizes ρ (listed_rows h)).2.1, le_rfl, rfl, fun _ => rfl⟩
theorem served_rows {ρ : Row} (h : ρ ∈ served) : ρ ∈ allowed :=
  let ⟨ρ₀, m, K, a, b, e, _⟩ := served_from h; mem_allowed.2 ⟨ρ₀, listed_rows m, K, a, b, e⟩
theorem served_cases {ρ : Row} (h : ρ ∈ served) :
    (Form.mode = .flags ∧ ρ.dist = .uniform) ∨ (Form.mode ≠ .flags ∧ True ∧ (Form.mode = .wanted → 3 ≤ ρ.t)) := by
  obtain ⟨ρ₀, m, K, -, -, rfl, -⟩ := served_from h
  obtain ⟨a, b⟩ | ⟨a, -, b⟩ := listed_cases m
  exacts [.inl ⟨a, (by decide +kernel : ∀ ρ ∈ flagRows, ρ.dist = .uniform) ρ₀ b⟩, .inr ⟨a, trivial, b⟩]
theorem flags_uniform {ρ : Row} (h : ρ ∈ served) (e : Form.mode = .flags) : ρ.dist = .uniform := by
  obtain ⟨-, h⟩ | ⟨n, -⟩ := served_cases h
  exacts [h, absurd e n]
theorem attempt_length (ρ : Row) : ((attempts ρ).elim [] Encoding.le16).length = if Form.fewer then 2 else 0 := by
  unfold attempts; split <;> rfl
theorem pre_length : pre.length ≤ 15 := by unfold pre; split <;> decide
end Rime.Mldsa87.MaskedForm.Tie
