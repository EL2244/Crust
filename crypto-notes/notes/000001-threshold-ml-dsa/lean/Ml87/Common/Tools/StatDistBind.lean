import Ml87.Common.Tools.StatDist
-- A copy of `Common.Tools.StatDistBind` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Statistical distance under maps and sequences of draws -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ δ : Type}

/-- Two steps: the distance of the first, plus the mean distance of the second. -/
theorem excess_bind_le_mean (p p' : PMF β) (f f' : β → PMF γ) :
    excess (p.bind f) (p'.bind f') ≤ excess p p' + mean p fun b => excess (f b) (f' b) :=
  excess_le_of_means fun φ h => by
    rw [mean_bind, mean_bind]
    calc mean p (fun b => mean (f b) φ) ≤ mean p fun b => mean (f' b) φ + excess (f b) (f' b) :=
          mean_mono _ fun b _ => mean_le_add_excess _ _ h
      _ ≤ _ := by
          rw [mean_add, add_comm (excess p p'), ← add_assoc, add_right_comm]
          exact add_le_add_left (mean_le_add_excess p p' fun b => mean_le_one _ h) _
theorem excess_bind_le_add (p p' : PMF β) {f f' : β → PMF γ} {ε : ℝ≥0∞} (h : ∀ b ∈ p.support, excess (f b) (f' b) ≤ ε) :
    excess (p.bind f) (p'.bind f') ≤ excess p p' + ε :=
  (excess_bind_le_mean ..).trans (add_le_add_right (mean_le p h) _)
/-- Data processing. -/
theorem excess_bind_left (p p' : PMF β) (f : β → PMF γ) : excess (p.bind f) (p'.bind f) ≤ excess p p' := by
  simpa using excess_bind_le_add p p' (f := f) (f' := f) (ε := 0) fun _ _ => by simp
theorem excess_map (p p' : PMF β) (f : β → γ) : excess (p.map f) (p'.map f) ≤ excess p p' := excess_bind_left p p' _
theorem each_cons {n : ℕ} (p : Fin (n + 1) → PMF β) : each (n + 1) p =
    (p 0).bind fun b => (each n fun i => p i.succ).map (Fin.cons (α := fun _ => β) b) := rfl
theorem excess_each : ∀ (n : ℕ) (p p' : Fin n → PMF β), excess (each n p) (each n p') ≤ ∑ i, excess (p i) (p' i)
  | 0, _, _ => (excess_self _).le.trans zero_le
  | n + 1, p, p' => by
    rw [each_cons, each_cons, Fin.sum_univ_succ]
    exact excess_bind_le_add _ _ fun b _ => (excess_map ..).trans (excess_each n _ _)
/-! ## The same in real numbers -/
theorem statDist_bind_left (p p' : PMF β) (f : β → PMF γ) : statDist (p.bind f) (p'.bind f) ≤ statDist p p' :=
  statDist_eq_excess p p' ▸ statDist_le_toReal (excess_ne_top _ _) (excess_bind_left p p' f)
end Common
