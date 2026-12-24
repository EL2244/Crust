import Ml87.Glaze.Centred.Proof.Plants.Plan
import Ml87.Glaze.Centred.Game.Proof.Generated.PickNoise
import Ml87.Glaze.Common.Tools.Product
import Ml87.Glaze.Centred.Common.Potential
-- A copy of `Glaze.Centred.Proof.Plants.FoldsDraws` at the constants of ML-DSA-87.
/-! # The draws of the deals and of the stock -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Folding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type} (C : Finset (Party Γ.ρ))

theorem indep_total {ι β : Type} [Fintype ι] [AddCommMonoid β] (p : PMF β) (S : Finset ι) (g : β → ℝ≥0∞) :
    mean (indep fun _ : ι => p) (fun ψ => g (∑ l ∈ S, ψ l)) = mean (Pick.total #S p) g := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [Pick.total_zero]
  | insert j S hj ih =>
    rw [card_insert_of_notMem hj, Pick.total_succ, Pick.mean_conv, indep_update _ j]
    simp only [mean_bind, mean_map, sum_insert hj, update_self, ← ih]
    rw [mean_comm]
    refine mean_congr _ fun a _ => mean_congr _ fun y _ => ?_
    rw [sum_congr rfl fun l hl => update_of_ne (ne_of_mem_of_not_mem hl hj) a y]
theorem fullDraw_fst : (fullDraw C).map (·.1) = drawing (summed Γ.ρ #Cᶜ) := ext_mean fun g => by
  simp only [fullDraw, drawing, summed, mean_bind', mean_pure', mean_map]
  refine mean_congr _ fun a _ => mean_congr _ fun d _ => ?_
  rw [mean_comm]
  exact (indep_total (ownNoise Γ.ρ) Cᶜ fun y => mean (Common.unif (PairKeys Γ.ρ)) fun K =>
    g (a, ⟨d.piece, update d.estimate ∅ (if Γ.ρ.α₀ = none then 0 else ∑ U, d.piece U + y)⟩, K)).trans (mean_map ..)
theorem draws_eq (R : ℕ) : (each R fun _ => fullDraw C).map (fun X r => (X r).1) = draws C R := by
  rw [draws, ← fullDraw_fst, ← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map]
theorem law_seq (c : Prog Empty Nil α) (f : α → Prog Empty Nil β) : Env.closed.law (c >>= f) = (Env.closed.law c).bind fun a => Env.closed.law (f a) := by
  induction c with
  | ret a => rw [show Env.closed.law (.ret a) = _ from Env.law_pure _ a, PMF.pure_bind]; rfl
  | draw l k ih =>
    exact (Env.law_sample_seq _ l fun b => k b >>= f).trans ((congrArg _ (funext ih)).trans ((PMF.bind_bind ..).symm.trans (congrArg (PMF.bind · _) (Env.law_sample_seq _ l k).symm)))
  | ask x => exact x.elim
theorem mean_closed {Q σ : Type} {V : Q → Type} (h : (x : Q) → σ → PMF (V x × σ)) (c : Prog Empty Nil α) (s : σ) (φ) :
    mean (lawWith h (closed c) s) φ = mean (Env.closed.law c) fun a => φ (a, s) := by
  induction c with
  | ret a => rw [show Env.closed.law (.ret a) = _ from Env.law_pure _ a, mean_pure]; exact mean_pure ..
  | draw l k ih => rw [show Env.closed.law (.draw l k) = _ from Env.law_sample_seq _ l k, mean_bind]; exact (mean_bind ..).trans (congrArg _ (funext ih))
  | ask x => exact x.elim
/-- The uniform keys of the stock may be drawn again. -/
theorem mean_stock (f : Stock Γ π R₀ → ℝ≥0∞) :
    mean (Env.closed.law (stock Γ π R₀)) f = mean (Env.closed.law (stock Γ π R₀)) fun z => mean (Common.unif _) fun u => f { z with key := u } := by
  simp only [stock, law_seq, mean_bind, Env.law_pure, mean_pure, Env.law_sample, mean_const]

end Glaze.Game.Generated.Plants.Folding
