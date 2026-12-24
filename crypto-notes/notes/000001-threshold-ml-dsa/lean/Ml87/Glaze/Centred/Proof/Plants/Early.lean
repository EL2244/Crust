import Ml87.Glaze.Centred.Proof.Plants.Safe
-- A copy of `Glaze.Centred.Proof.Plants.Early` at the constants of ML-DSA-87.
/-! # Reads that may come early -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)} {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}

section
variable {Z : Type} {V : Z → Type} (ν : (x : Z) → PMF (V x))
theorem ro_again (y : Z) (T : Tab V) : ∀ r ∈ (ro ν y T).support, ro ν y r.2 = .pure r := fun r hr => ro_some _ (by rw [(mem_ro ν hr).1, update_self])
/-- A read commutes with a program on the same oracles. -/
theorem ro_comm (y : Z) (p : Prog Z V α) (T : Tab V) (φ : α × Tab V → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun a => mean (ro ν y a.2) fun r => φ (a.1, r.2)) = mean (ro ν y T) fun r => mean (lawWith (ro ν) p r.2) φ := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw l f ih => simp only [lawWith, mean_bind, ih]; exact mean_comm ..
  | ask x f ih =>
    simp only [lawWith, mean_bind, ih]
    by_cases c : x = y
    · subst c
      exact (mean_congr _ fun r hr => by rw [ro_again ν x T r hr, mean_pure]).trans (mean_congr _ fun r hr => by rw [ro_again ν x T r hr, mean_pure]).symm
    rcases e : T x with _ | v <;> rcases e' : T y with _ | w
    · simp only [ro_none _ e, ro_none _ e', mean_map, ro_none _ ((update_of_ne c ..).trans e), ro_none _ ((update_of_ne (Ne.symm c) ..).trans e'), update_comm c]
      exact mean_comm ..
    · simp only [ro_none _ e, ro_some _ e', mean_map, mean_pure, ro_some _ ((update_of_ne (Ne.symm c) ..).trans e')]
    · simp only [ro_some _ e, ro_none _ e', mean_map, mean_pure, ro_some _ ((update_of_ne c ..).trans e)]
    · simp only [ro_some _ e, ro_some _ e', mean_pure]
end
theorem step_early (y : Low π Γ R₀) (hy : ¬ (y matches .pub (.coin ..) | .pub (.commit ..))) (x : Chan π Γ) (b : Notes π Γ.ρ) (T) (φ : x.Ans × Safe π Γ R₀ → ℝ≥0∞) :
    mean (step C k z u x (b, T)) (fun a => mean (ro Low.law y a.2.2) fun r => φ (a.1, a.2.1, r.2)) = mean (ro Low.law y T) fun r => mean (step C k z u x (b, r.2)) φ := by
  cases x with
  | peek =>
    simp only [step, mean_pure]
    refine mean_congr _ fun r hr => congrArg (fun t => φ (t, b, r.2)) (funext fun p => ?_)
    rw [(mem_ro _ hr).1]
    by_cases d : Low.pub p = y
    · subst d; cases p <;> first | rfl | exact (hy rfl).elim
    · unfold shown; rw [update_of_ne d]
  | put m w =>
    simp only [step, mean_pure]
    have off (v p) (d : p ≠ y) : written w (update T y v) p = written w T p := by cases p <;> simp only [written, update_of_ne d]
    rcases e : T y with _ | v
    · rcases e' : written w T y with _ | v
      · simp only [ro_none _ e, ro_none _ e', mean_map]
        refine congrArg _ (funext fun a => congrArg (fun t => φ ((), b, t)) (funext fun p => ?_))
        by_cases d : p = y
        · subst d; cases p <;> simp_all [written]
        · rw [update_of_ne d, off _ _ d]
      · simp only [ro_none _ e, ro_some _ e', mean_map, mean_pure]
        refine (mean_const ..).symm.trans (congrArg _ (funext fun a => congrArg (fun t => φ ((), b, t)) (funext fun p => ?_)))
        by_cases d : p = y
        · subst d; cases p <;> simp_all [written]
        · rw [off _ _ d]
    · obtain ⟨v', e'⟩ : ∃ v', written w T y = some v' := by cases y <;> simp only [written, e, Option.or_some] <;> exact ⟨_, rfl⟩
      simp only [ro_some _ e, ro_some _ e', mean_pure]
  | _ => simp only [step, mean_map]; exact ro_comm _ y _ T fun a : (_ × Notes π Γ.ρ) × _ => φ (a.1.1, a.1.2, a.2)
/-- **A point that no call shows may be read early.** -/
theorem read_early {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ)) (y : Low π Γ R₀) (hy : ¬ (y matches .pub (.coin ..) | .pub (.commit ..)))
    (p : Prog (Sub π Γ E) (Sub.Ans RE) α) (V : Bool → ℝ≥0∞) (F : α → ℝ≥0∞) (b : Notes π Γ.ρ) (T) (s : σ) :
    val (world C k z u H) V p (F ·.1) ((b, T), s) = mean (ro Low.law y T) fun r => val (world C k z u H) V p (F ·.1) ((b, r.2), s) := by
  induction p generalizing b T s with
  | ret a => simp only [val_ret, mean_const]
  | draw l f ih => simp only [val_draw]; rw [mean_comm]; exact congrArg _ (funext fun a => ih a b T s)
  | ask x f ih =>
    simp only [val_ask]
    rcases x with x | x | v
    · simp only [world]; split
      · simp only [mean_map, Sum.elim_inr]
        rw [← step_early y hy x b T fun a => val (world C k z u H) V (f a.1) (F ·.1) (a.2, s)]
        exact congrArg _ (funext fun a => ih a.1 a.2.1 a.2.2 s)
      · simp only [mean_const]
    · simp only [world, mean_map, Sum.elim_inr]
      rw [mean_comm]; exact congrArg _ (funext fun a => ih a.1 b T a.2)
    · simp only [world, mean_const]

end Glaze.Game.Generated.Plants
