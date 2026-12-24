import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndPlantLawRoute
import Rime.Mldsa87.Proof.EndPlantLawTv
open Rime.Constants
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
theorem tv_entLaw (G : Given) (hφ : 0 ≤ O.φ ∧ O.φ ≤ 1) (a : Place ρ T) (h : Fit O a.2.1) :
    tv (lateLaw O a) (openLaw O a) ≤ .ofReal (ρ.K * O.farSum) := tv_laws O a h
theorem lazy_entRoute (b : Bool) (a : Place ρ T) : lazy (Deep.law O) (entRoute O b a) (fun _ => none) = entLaw O b a :=
  lazy_route_ent O b a
theorem halt_mix (S : Fin ρ.K → Prop) (l : Prop) :
    ((each ρ.K fun _ => coin O.φ).bind fun f' => (each ρ.K fun _ => coin O.φ).map fun fl =>
      decide (l ∧ ∃ k, if S k then fl k = true else f' k = true)) =
    (each ρ.K fun _ => coin O.φ).map fun f => decide (l ∧ ∃ k, f k = true) := by
  refine Eq.trans ?_ (congrArg (PMF.map _) (each_mix (coin O.φ) S))
  rw [PMF.map_bind]
  refine congrArg _ (funext fun f' => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun fl => decide_eq_decide.2 (and_congr_right fun _ => exists_congr fun k => ?_))
  by_cases h : S k <;> simp only [h, if_true, if_false]
end Rime.Mldsa87.Ideal
