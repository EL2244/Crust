import Ml87.Glaze.Common.Tools.Coupled
-- A copy of `Common.Tools.OracleTable`, cut to what is used here, with no constant changed.
/-! # Random oracles drawn as they are read -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

/-- The host of random oracles with the distributions `ν`. -/
abbrev ro (ν : (z : Z) → PMF (V z)) : (z : Z) → Tab V → PMF (V z × Tab V) := (Env.random ν).answer
namespace Tab
/-- The points at which the table holds a value. -/
def dom (T : Tab V) : Set Z := {z | T z ≠ none}
/-- The number of points at which the table holds a value. -/
def size (T : Tab V) : ℕ∞ := (dom T).encard
theorem dom_update (T : Tab V) (z : Z) (v : V z) : dom (update T z (some v)) = insert z (dom T) := by
  ext y; by_cases h : y = z
  · subst h; simp [dom]
  · simp [dom, h]
theorem size_update_le (T : Tab V) (z : Z) (v : V z) : size (update T z (some v)) ≤ size T + 1 := by
  rw [size, dom_update]; exact Set.encard_insert_le _ _
end Tab
variable (ν : (z : Z) → PMF (V z))
theorem ro_some {z : Z} {T : Tab V} {v : V z} (h : T z = some v) : ro ν z T = .pure (v, T) := by
  simp [ro, Env.random, h]
theorem ro_none {z : Z} {T : Tab V} (h : T z = none) : ro ν z T = (ν z).map fun v => (v, update T z (some v)) := by
  simp [ro, Env.random, h]
theorem mem_ro {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    r.2 = update T z (some r.1) ∧ (∀ v, T z = some v → r.1 = v) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, PMF.mem_support_map_iff] at hr; obtain ⟨v, -, rfl⟩ := hr; simp
  · rw [ro_some ν h, PMF.mem_support_pure_iff] at hr; subst hr
    refine ⟨?_, fun w e => by simp_all⟩
    funext y; by_cases e : y = z
    · subst e; simp [h]
    · simp [update_of_ne e]
theorem ro_size {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) : Tab.size r.2 ≤ Tab.size T + 1 := by
  rw [(mem_ro ν hr).1]; exact Tab.size_update_le _ _ _
/-- The table grows by at most one point a call. -/
theorem ro_table_grows {o : Z → Bool} {p : Prog Z V α} {n : ℕ} (hp : Law.Calls o p n) (ho : ∀ z, o z) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, Tab.size r.2 ≤ Tab.size T + n := by
  have := lawWith_grows (h := ro ν) (μ := Tab.size) (k := 1) (fun x s r hr => by simpa [ho x] using ro_size ν hr) hp T
  simpa using this

/-! ## Early sampling -/
/-- **Early sampling.** The value at a point that the table lacks may be drawn before the run, for any test of the end
that does not read the table at that point. -/
theorem ro_early (z₀ : Z) (p : Prog Z V α) (T : Tab V) (h₀ : T z₀ = none) {φ : α × Tab V → ℝ≥0∞}
    (hφ : ∀ a T' (w : Option (V z₀)), φ (a, update T' z₀ w) = φ (a, T')) :
    mean (lawWith (ro ν) p T) φ = mean (ν z₀) fun v => mean (lawWith (ro ν) p (update T z₀ (some v))) φ := by
  induction p generalizing T with
  | ret a =>
    simp only [lawWith, mean_pure]
    rw [show (fun v => φ (a, update T z₀ (some v))) = fun _ => φ (a, T) from funext fun v => hφ a T _, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b T h₀)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    by_cases hx : x = z₀
    · subst hx
      rw [ro_none ν h₀, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some ν (by simp : update T x (some v) x = some v), mean_pure]
    · have e : ∀ v : V z₀, update T z₀ (some v) x = T x := fun v => update_of_ne hx _ _
      rcases h : T x with _ | w
      · rw [ro_none ν h, mean_map]
        simp only [fun v => ro_none ν ((e v).trans h), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w (update T x (some w)) (by rw [update_of_ne (Ne.symm hx)]; exact h₀)]
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]
      · rw [ro_some ν h, mean_pure, ih w T h₀]
        refine congrArg _ (funext fun v => ?_)
        rw [ro_some ν ((e v).trans h), mean_pure]

end Common
