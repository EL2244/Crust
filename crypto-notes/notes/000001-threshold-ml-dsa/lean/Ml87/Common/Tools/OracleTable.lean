import Ml87.Common.Tools.Coupled
-- A copy of `Common.Tools.OracleTable` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Random oracles drawn as they are read -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

/-- The host of random oracles with the distributions `ν`. -/
abbrev ro (ν : (z : Z) → PMF (V z)) : (z : Z) → Tab V → PMF (V z × Tab V) := (Env.random ν).answer
namespace Tab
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
