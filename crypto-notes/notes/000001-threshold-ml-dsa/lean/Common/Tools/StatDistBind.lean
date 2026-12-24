import Common.Tools.StatDist
/-! # Statistical distance under maps, sequences of draws, products and couplings -/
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
/-- Steps that agree outside a bad event differ by at most its probability. -/
theorem excess_bind_of_bad (p : PMF β) {f f' : β → PMF γ} (bad : Set β) (h : ∀ b ∈ p.support, b ∉ bad → f b = f' b) :
    excess (p.bind f) (p.bind f') ≤ p.toOuterMeasure bad := by
  rw [← mean_ind_set]
  refine (excess_bind_right ..).trans (mean_mono _ fun b hb => ?_)
  by_cases c : b ∈ bad
  · simpa [ind, c] using excess_le_one _ _
  · simp [h b hb c]
/-- The coupling bound: two functions of one draw lie as far apart as the probability that they differ. -/
theorem excess_map_map (p : PMF β) (f g : β → γ) : excess (p.map f) (p.map g) ≤ p.toOuterMeasure {b | f b ≠ g b} :=
  excess_bind_of_bad p _ fun b _ hb => by simpa using congrArg PMF.pure (not_not.1 hb)
theorem excess_le_of_coupling (c : PMF (β × β)) : excess (c.map Prod.fst) (c.map Prod.snd) ≤ c.toOuterMeasure {x | x.1 ≠ x.2} :=
  excess_map_map c _ _
/-- A one-to-one map keeps the distance. -/
theorem excess_map_injective (p p' : PMF β) {f : β → γ} (hf : Injective f) : excess (p.map f) (p'.map f) = excess p p' := by
  refine le_antisymm (excess_map ..) ?_
  rcases isEmpty_or_nonempty β with e | _
  · simp [excess]
  have := excess_map (p.map f) (p'.map f) (invFun f)
  rwa [PMF.map_comp, PMF.map_comp, invFun_comp hf, PMF.map_id, PMF.map_id] at this
theorem each_cons {n : ℕ} (p : Fin (n + 1) → PMF β) : each (n + 1) p =
    (p 0).bind fun b => (each n fun i => p i.succ).map (Fin.cons (α := fun _ => β) b) := rfl
theorem excess_each : ∀ (n : ℕ) (p p' : Fin n → PMF β), excess (each n p) (each n p') ≤ ∑ i, excess (p i) (p' i)
  | 0, _, _ => (excess_self _).le.trans zero_le
  | n + 1, p, p' => by
    rw [each_cons, each_cons, Fin.sum_univ_succ]
    exact excess_bind_le_add _ _ fun b _ => (excess_map ..).trans (excess_each n _ _)
/-- A chain of `N` steps. -/
theorem excess_chain (p : ℕ → PMF β) : ∀ N, excess (p 0) (p N) ≤ ∑ i ∈ range N, excess (p i) (p (i + 1))
  | 0 => by simp
  | N + 1 => by rw [sum_range_succ]; exact (excess_triangle _ (p N) _).trans (add_le_add_left (excess_chain p N) _)

/-! ## The same in real numbers -/
theorem statDist_bind_left (p p' : PMF β) (f : β → PMF γ) : statDist (p.bind f) (p'.bind f) ≤ statDist p p' :=
  statDist_eq_excess p p' ▸ statDist_le_toReal (excess_ne_top _ _) (excess_bind_left p p' f)
theorem statDist_map (p p' : PMF β) (f : β → γ) : statDist (p.map f) (p'.map f) ≤ statDist p p' := statDist_bind_left p p' _
theorem statDist_map_injective (p p' : PMF β) {f : β → γ} (hf : Injective f) :
    statDist (p.map f) (p'.map f) = statDist p p' := by
  rw [statDist_eq_excess, statDist_eq_excess, excess_map_injective p p' hf]
theorem statDist_bind_le_add (p p' : PMF β) {f f' : β → PMF γ} {ε : ℝ} (h : ∀ b ∈ p.support, statDist (f b) (f' b) ≤ ε) :
    statDist (p.bind f) (p'.bind f') ≤ statDist p p' + ε := by
  obtain ⟨b, hb⟩ := p.support_nonempty
  have e : 0 ≤ ε := (statDist_nonneg _ _).trans (h b hb)
  rw [statDist_le_iff (add_nonneg (statDist_nonneg _ _) e), ENNReal.ofReal_add (statDist_nonneg _ _) e, ofReal_statDist]
  exact excess_bind_le_add p p' fun b hb => excess_le_ofReal (h b hb)
theorem statDist_bind_right (p : PMF β) {f f' : β → PMF γ} {ε : ℝ} (h : ∀ b ∈ p.support, statDist (f b) (f' b) ≤ ε) :
    statDist (p.bind f) (p.bind f') ≤ ε := by simpa using statDist_bind_le_add p p h
theorem statDist_bind_le_mean (p : PMF β) (f f' : β → PMF γ) :
    statDist (p.bind f) (p.bind f') ≤ (mean p fun b => .ofReal (statDist (f b) (f' b))).toReal := by
  simp only [ofReal_statDist]
  exact statDist_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one p fun _ => excess_le_one _ _))
    (excess_bind_right ..)
theorem statDist_bind_of_bad (p : PMF β) {f f' : β → PMF γ} (bad : Set β) (h : ∀ b ∈ p.support, b ∉ bad → f b = f' b) :
    statDist (p.bind f) (p.bind f') ≤ (p.toOuterMeasure bad).toReal :=
  statDist_le_toReal (event_ne_top _ _) (excess_bind_of_bad p bad h)
theorem statDist_map_map (p : PMF β) (f g : β → γ) :
    statDist (p.map f) (p.map g) ≤ (p.toOuterMeasure {b | f b ≠ g b}).toReal :=
  statDist_le_toReal (event_ne_top _ _) (excess_map_map p f g)
theorem statDist_each (n : ℕ) (p p' : Fin n → PMF β) : statDist (each n p) (each n p') ≤ ∑ i, statDist (p i) (p' i) := by
  simp only [statDist_eq_excess (p _), ← ENNReal.toReal_sum fun i _ => excess_ne_top (p i) (p' i)]
  exact statDist_le_toReal (ENNReal.sum_ne_top.2 fun _ _ => excess_ne_top _ _) (excess_each n p p')
/-- Independent pairs. -/
theorem statDist_pair (p p' : PMF β) (r r' : PMF γ) :
    statDist (p.bind fun a => r.map (a, ·)) (p'.bind fun a => r'.map (a, ·)) ≤ statDist p p' + statDist r r' :=
  statDist_bind_le_add p p' fun _ _ => statDist_map ..
theorem indep₂_eq (p1 : Fin (5 * 256) → PMF ℤ) (p2 : Fin (6 * 256) → PMF ℤ) :
    indep₂ p1 p2 = (each _ p1).bind fun a => (each _ p2).map (a, ·) := rfl
theorem statDist_indep₂ (p1 p1' : Fin (5 * 256) → PMF ℤ) (p2 p2' : Fin (6 * 256) → PMF ℤ) :
    statDist (indep₂ p1 p2) (indep₂ p1' p2') ≤ ∑ i, statDist (p1 i) (p1' i) + ∑ i, statDist (p2 i) (p2' i) :=
  (statDist_pair ..).trans (add_le_add (statDist_each ..) (statDist_each ..))
theorem statDist_conv [Add β] (p p' r r' : PMF β) : statDist (conv p r) (conv p' r') ≤ statDist p p' + statDist r r' :=
  statDist_bind_le_add p p' fun _ _ => statDist_bind_left ..
theorem statDist_chain (p : ℕ → PMF β) : ∀ N, statDist (p 0) (p N) ≤ ∑ i ∈ range N, statDist (p i) (p (i + 1))
  | 0 => by simp
  | N + 1 => by rw [sum_range_succ]; exact (statDist_triangle _ (p N) _).trans (add_le_add_left (statDist_chain p N) _)
/-- A mixture lies no farther from `r` than its parts do. -/
theorem statDist_bind_const (p : PMF β) {f : β → PMF γ} {r : PMF γ} {ε : ℝ} (h : ∀ b ∈ p.support, statDist (f b) r ≤ ε) :
    statDist (p.bind f) r ≤ ε := by
  simpa only [PMF.bind_const] using statDist_bind_right p (f' := fun _ => r) h
end Common
