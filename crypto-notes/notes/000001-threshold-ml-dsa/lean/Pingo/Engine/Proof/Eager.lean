import Pingo.Engine.Proof.IdealEager
/-! The ideal world, with the fair bits of all coins drawn at the start, as an equation. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- The first state of the ideal world, for the hidden bits `b`. -/
def Both.first (b : G.Dg → G.Group → G.Bits) : Both G :=
  (⟨none, fun _ _ => .unused, fun _ _ => 0, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩⟩,
    ⟨b, none, fun _ _ => .unused, fun _ => none⟩, fun _ => none)

theorem ideal_mean {α : Type} (law : PMF ℤ) (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞) :
    mean ((G.ideal law).law A) g = mean (unif (G.Dg → G.Group → G.Bits)) fun b =>
      mean (lawWith (host fun _ => Subgaussian.pi fun _ => law) A (Both.first b)) fun r => g r.1 := by
  rw [Env.mean_law, show (G.ideal law).answer = host fun _ => Subgaussian.pi fun _ => law from
    funext fun c => funext fun t => ideal_answer law c t]
  refine (mean_map _ _ _).trans ((mean_bind _ _ _).trans (mean_congr _ fun b _ => ?_))
  exact (mean_map _ _ _).trans (mean_pure _ _)

theorem ideal_eq_eager {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    (G.ideal G.circ.law).law A = (unif (G.Dg → G.Group → G.Bits)).bind fun b => (unif (Fairs G)).bind fun r =>
      (lawWith (host (eager r)) A (Both.first b)).map Prod.fst := by
  refine (statDist_eq_zero.1 (le_antisymm ((statDist_le_iff le_rfl).2 ?_) (statDist_nonneg _ _))).symm
  refine excess_le_of_means fun g hg => ?_
  rw [ENNReal.ofReal_zero, add_zero, ideal_mean]
  simp only [mean_bind, mean_map, ← val_true]
  exact mean_mono _ fun b _ => eager_le A hg _ fun _ => rfl

end Pingo.Engine.Proof
