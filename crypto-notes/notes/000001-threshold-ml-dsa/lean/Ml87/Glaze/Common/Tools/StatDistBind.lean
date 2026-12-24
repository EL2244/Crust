import Ml87.Glaze.Common.Tools.StatDist
-- A copy of `Common.Tools.StatDistBind`, cut to what is used here, with no constant changed.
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
theorem excess_bind_right (p : PMF β) (f f' : β → PMF γ) :
    excess (p.bind f) (p.bind f') ≤ mean p fun b => excess (f b) (f' b) := by simpa using excess_bind_le_mean p p f f'
theorem each_cons {n : ℕ} (p : Fin (n + 1) → PMF β) : each (n + 1) p =
    (p 0).bind fun b => (each n fun i => p i.succ).map (Fin.cons (α := fun _ => β) b) := rfl
/-! ## The same in real numbers -/
theorem statDist_bind_left (p p' : PMF β) (f : β → PMF γ) : statDist (p.bind f) (p'.bind f) ≤ statDist p p' :=
  statDist_eq_excess p p' ▸ statDist_le_toReal (excess_ne_top _ _) (excess_bind_left p p' f)
theorem statDist_map (p p' : PMF β) (f : β → γ) : statDist (p.map f) (p'.map f) ≤ statDist p p' := statDist_bind_left p p' _
theorem statDist_bind_le_add (p p' : PMF β) {f f' : β → PMF γ} {ε : ℝ} (h : ∀ b ∈ p.support, statDist (f b) (f' b) ≤ ε) :
    statDist (p.bind f) (p'.bind f') ≤ statDist p p' + ε := by
  obtain ⟨b, hb⟩ := p.support_nonempty
  have e : 0 ≤ ε := (statDist_nonneg _ _).trans (h b hb)
  rw [statDist_le_iff (add_nonneg (statDist_nonneg _ _) e), ENNReal.ofReal_add (statDist_nonneg _ _) e, ofReal_statDist]
  exact excess_bind_le_add p p' fun b hb => excess_le_ofReal (h b hb)
theorem statDist_bind_right (p : PMF β) {f f' : β → PMF γ} {ε : ℝ} (h : ∀ b ∈ p.support, statDist (f b) (f' b) ≤ ε) :
    statDist (p.bind f) (p.bind f') ≤ ε := by simpa using statDist_bind_le_add p p h
end Common
