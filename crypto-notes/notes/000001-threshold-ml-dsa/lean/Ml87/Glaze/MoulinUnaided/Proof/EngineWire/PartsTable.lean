import Ml87.Glaze.MoulinUnaided.Statement.ByParts
import Ml87.Glaze.Common.Channels.Proof.Par
-- A copy of `MoulinUnaided.Proof.EngineWire.PartsTable`, cut to what is used here, with no constant changed.
/-! # Tables by parts -/
noncomputable section
namespace MoulinUnaided.EngineWire.Parts
open Common Common.Channels Classical Function
open scoped ENNReal
variable {Λ : Shape} {α : Type}

def filled (x : Λ.X) (t : Known Λ) (v : Λ.V x) : Known Λ := update t x fun i => some ((t x i).getD ((Λ.σ x).e v i))
theorem Split.Fair.mean {V : Type} {σ : Split V} {μ : PMF V} (h : σ.Fair μ) (i) (g : V → ℝ≥0∞) :
    mean μ g = mean (σ.β i) fun b => mean μ fun v => g (σ.e.symm (update (σ.e v) i b)) := by
  conv_lhs => rw [h i]
  simp only [mean_bind, mean_map]
theorem early (h : ∀ x, (Λ.σ x).Fair (Λ.μ x)) (x : Λ.X) (A : Prog (Call Λ) (Call.Ans Λ) α) (F : α → ℝ≥0∞) (t : Known Λ) :
    mean (Λ.μ x) (fun v => mean (lawWith byParts A (filled x t v)) fun r => F r.1) = mean (lawWith byParts A t) fun r => F r.1 := by
  have := kernel_eq byParts byParts (fun t => (Λ.μ x).map (filled x t)) (fun _ => True) (fun c t _ => ⟨fun F => ?_, fun _ _ => trivial⟩) A F
    (t := t) trivial
  · rwa [mean_map] at this
  simp only [mean_map]
  cases c with
  | part y i =>
    simp only [byParts, mean_map]
    by_cases e : y = x
    · subst e
      simp only [filled, update_self, update_idem, Option.elim_some, mean_pure]
      rcases k : t y i with _ | b
      · rw [(h y).mean i, Option.elim_none]
        refine mean_congr _ fun b _ => mean_congr _ fun v _ => ?_
        simp only [Equiv.apply_symm_apply, update_self, Option.getD_none]
        congr 3; funext j
        by_cases c : j = i
        · subst c; simp
        · simp [c]
      · simp only [Option.elim_some, mean_pure, Option.getD_some]
        refine mean_congr _ fun v _ => ?_
        congr 3; funext j
        by_cases c : j = i
        · subst c; simp
        · simp [c]
    · simp only [filled, update_of_ne e, update_of_ne (Ne.symm e)]
      rw [mean_comm]
      exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => by rw [update_comm e]
  | whole y =>
    simp only [byParts, mean_map]
    by_cases e : y = x
    · subst e
      simp only [filled, update_self, update_idem, Option.getD_some, mean_const]
    · simp only [filled, update_of_ne e, update_of_ne (Ne.symm e)]
      rw [mean_comm]
      exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => by rw [update_comm e]
  | set y w =>
    simp only [byParts, mean_pure]
    by_cases e : y = x
    · subst e
      simp only [filled, update_self, update_idem, Option.getD_some, mean_const]
    · simp only [filled, update_of_ne (Ne.symm e)]
      exact mean_congr _ fun _ _ => by rw [update_comm e]
def spread (T : Wholes Λ) : Known Λ := fun x i => (T x).map ((Λ.σ x).e · i)
theorem spread_update (T : Wholes Λ) (x v) : spread (update T x (some v)) = update (spread T) x fun i => some ((Λ.σ x).e v i) := by
  funext y
  by_cases e : y = x
  · subst e; funext i; simp [spread]
  · funext i; simp [spread, e]
theorem means (h : ∀ x, (Λ.σ x).Fair (Λ.μ x)) (A : Prog (Call Λ) (Call.Ans Λ) α) (F : α → ℝ≥0∞) (T : Wholes Λ) :
    mean (lawWith byParts A (spread T)) (fun r => F r.1) = mean (lawWith atOnce A T) fun r => F r.1 := by
  induction A generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw p k ih => simp only [lawWith, mean_bind, ih]
  | ask c k ih =>
    simp only [lawWith, mean_bind]
    cases c with
    | part x i =>
      simp only [byParts, atOnce, mean_map, ← ih, spread_update]
      rcases e : T x with _ | v
      · have n (j) : spread T x j = none := by simp [spread, e]
        rw [n, Option.elim_none, Option.elim_none, (h x).mean i]
        refine mean_congr _ fun b _ => ?_
        rw [← early h x]
        refine mean_congr _ fun v _ => ?_
        simp only [filled, update_self, update_idem, Equiv.apply_symm_apply]
        congr 3; funext j
        by_cases c : j = i
        · subst c; simp
        · simp [c, n]
      · have n (j) : spread T x j = some ((Λ.σ x).e v j) := by simp [spread, e]
        rw [n, Option.elim_some, Option.elim_some, mean_pure, mean_pure]
        congr 3; funext j
        by_cases c : j = i
        · subst c; simp
        · simp [c, n]
    | whole x =>
      simp only [byParts, atOnce, mean_map, ← ih, spread_update]
      rcases e : T x with _ | v
      · have n (j) : spread T x j = none := by simp [spread, e]
        simp only [n, Option.getD_none, Option.elim_none, Equiv.symm_apply_apply]
      · have n (j) : spread T x j = some ((Λ.σ x).e v j) := by simp [spread, e]
        simp only [n, Option.getD_some, Option.elim_some, Equiv.symm_apply_apply, mean_const, mean_pure]
    | set x v => simp only [byParts, atOnce, mean_pure, ← ih, spread_update]
theorem claim : Claim := fun Λ α A h => ext_mean fun F => by
  rw [mean_map, mean_map]; exact means h A F fun _ => none
end MoulinUnaided.EngineWire.Parts
