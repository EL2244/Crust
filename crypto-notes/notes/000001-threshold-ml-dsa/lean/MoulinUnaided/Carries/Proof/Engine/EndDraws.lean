import Moulin.Proof.Engine.EndDraws
import MoulinUnaided.Carries.Proof.Engine.EndThrough
import MoulinUnaided.Carries.Proof.Model.Rules
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type} {κ : Dist → ℝ≥0∞} {m : Bool} {b b' : ℝ≥0∞}

variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop)
def afterC (μ : Crs G → Trapdoor G → Mode F) (s : Crs G) (k : F.I) : Mid F (α × World G) :=
  trapdoor >>= fun π => runsC ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k
def chanceByC (δ : Bool → Dist → PMF ℤ) (ent : Bool) (μ : Crs G → Trapdoor G → Mode F) : ℝ≥0∞ :=
  mean (stringP G) fun s => pays U H δ ent (afterC ρ 𝒜 μ s) (hits U event)
theorem chanceBy_leC (δ ent μ) : chanceByC H ρ 𝒜 U event δ ent μ ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (hits_le U event)
theorem planted_eqC (μ : Crs G → Trapdoor G → Mode F) :
    plantedC H ρ 𝒜 U event μ = (chanceByC H ρ 𝒜 U event (fun e l => l.pmf e) true μ).toReal := by
  unfold plantedC PrM chanceByC
  rw [lawM_true, lawM_string]
  congr 2; funext s
  exact (lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans (mean_play U _ _)

theorem draws_ofC (hc : CountsC) (hb : Built) : DrawsC := by
  intro G F α H ρ 𝒜 U event _ i
  have rel (s : Crs G) (k : F.I) : Rel price false (fun _ _ => True) (.ofReal (2 ^ (-75.791 : ℝ)))
      (afterC ρ 𝒜 (fun s π => hybridC ρ s π i none false) s k)
      (afterC ρ 𝒜 (fun s π => hybridC ρ s π i (some fun D => D.partyC) false) s k) := by
    refine (quiet_all trapdoor _).bind fun π b h => ?_
    have e (s : Crs G) : hybridC (F := F) ρ s π i (some fun D => D.partyC) false =
        { hybridC ρ s π i none false with exact := fun c => c < i ∨ c = i } := by
      simp only [hybridC, Option.isSome_some, and_true, Option.filter_none, Option.getD_none]
      congr 1; funext c; by_cases c = i <;> simp [Option.filter, *]
    beta_reduce; rw [e]
    refine (throughC price false G F α ρ _ (hybridC ρ _ π i none false) (fun c => c < i ∨ c = i) {i} (total price) 𝒜 k
      (fun c _ => ?_) (fun _ _ _ _ _ => quiet_all _) fun c t j => hc price G _ j).more (by simpa [h] using hb.2)
    by_cases c = i <;> simp [hybridC, *]
  rw [gameAtC, gameAtC, planted_eqC, planted_eqC, ← ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (chanceBy_leC ..))) ?_
  unfold chanceByC pays
  rw [← mean_mul]; refine mean_mono _ fun s _ => ?_
  rw [← mean_mul]; refine mean_mono _ fun r _ => ?_
  have := (rel s r.1).factor (H := H) (U := U) (δ := fun e l => l.pmf e) hb.1 ENNReal.ofReal_ne_top r.2 (hits U event)
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

theorem boxedAt_eqC : boxedAtC H ρ 𝒜 U event =
    (chanceByC H ρ 𝒜 U event (fun e l => l.pmf e) false fun s π => hybridC ρ s π ρ.nb none false).toReal := by
  have sim (i : F.I) (u : U.σ) (g : α × U.σ → ℝ≥0∞) : mean (distM H ((simC ρ 𝒜 i).serve (shut U) u)) g = mean (stringP G) fun s =>
      mean (ev (top H U (fun e l => l.pmf e) false) (afterC ρ 𝒜 (fun s π => hybridC ρ s π ρ.nb none false) s i) u)
        fun r => g (r.1.1, r.2) := by
    have e : Engine.simC ρ 𝒜 i = crs >>= fun s => Prod.fst <$> afterC ρ 𝒜 (fun s π => hybridC ρ s π ρ.nb none false) s i := by
      unfold Engine.simC afterC
      exact map_two crs trapdoor fun s π => runsC ρ (s.withTrapdoor π) (hybridC ρ (s.withTrapdoor π) π ρ.nb none false) 𝒜 i
    rw [lawM_shut, e, ev_bind, Has.string u, PMF.bind_map, mean_bind]
    exact congrArg (mean _) (funext fun s => by rw [Function.comp_apply, ev_map, mean_map])
  unfold boxedAtC PrM chanceByC
  exact congrArg ENNReal.toReal (boxed_of H U event _ _ _ _ sim)
theorem endsC : EndsC := by
  intro G F α H ρ 𝒜 U event _
  rw [gameAtC, planted_eqC, boxedAt_eqC]
  unfold chanceByC pays afterC
  refine congrArg _ (congrArg _ (funext fun s => congrArg _ (funext fun r => congrArg (mean · _) ?_)))
  rw [ev_bind, ev_bind, Has.plant U _ _ _, Has.plant U _ _ _, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun π => ?_)
  refine (throughC 0 true G F α ρ _ (hybridC ρ _ π ρ.nb none false)
    (hybridC (F := F) ρ (s.withTrapdoor π) π ρ.nb none false).exact (range ρ.nb) ⊤ 𝒜 r.1 (fun c hc => ?_)
    (fun u c a v hc => ?_) fun c t j => le_top).shut r.2
  · simp [hybridC, hc]
  · simp only [hybridC, hc, true_or, if_true, World.finalCall]
    split
    · split
      exacts [.inTop _, .pure _]
    · exact .pure _
end Moulin.Engine.End
