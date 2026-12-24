import Moulin.Proof.Engine.EndRows
import MoulinUnaided.Carries.Proof.Engine.EndDraws
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.End
open Classical Finset Function
open _root_.Common (each gauss)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β γ : Type} {a b : ℕ}

attribute [local irreducible] eltP familyP

variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F α) (U : Upper F) (event : α → U.σ → Prop)
def onStringC (s : Crs G) : ℝ≥0∞ := pays U H (fun e l => l.pmf e) true (runsC ρ s (realC ρ s) 𝒜) (hits U event)
def upToC (n : ℕ) : ℝ≥0∞ := mean (stringP G) fun s => mean (plantP G (gauss 3.2 0)) fun π =>
  onStringC H ρ 𝒜 U event (s.withTrapdoor π n)
theorem toPlant_eqC (n A b) : distM H (toPlantC ρ 𝒜 U event n A b) true = mean (stringP G) fun s =>
    mean (plantP G (gauss 3.2 0)) fun π =>
      onStringC H ρ 𝒜 U event (put n b (({ s with Ae := fun e i => A i e } : Crs G).withTrapdoor π n)) := by
  rw [toPlantC, lawM_true, lawM_string]
  congr 1; funext s
  refine (congrArg (distM H · true) (by rfl)).trans ((lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans
    ((mean_play U _ _).trans ((pays_plant H U _ _).trans (congrArg _ (funext fun π => ?_)))))
  rw [onStringC]; rfl
theorem lwe_eqC {n : ℕ} (hn : n < 32 * G.n) : lwe H 16 Q0 6 6 (toPlantC ρ 𝒜 U event n) =
    |(upToC H ρ 𝒜 U event (n + 1)).toReal - (upToC H ρ 𝒜 U event n).toReal| := by
  obtain ⟨c, g, rfl⟩ : ∃ (c : Party G) (g : Fin 32), n = 32 * c.val + g.val :=
    ⟨⟨n / 32, by omega⟩, ⟨n % 32, by omega⟩, by dsimp only; omega⟩
  have row : distM H (each 6 fun _ => elt 16 (below Q0)) = rowP entryP := (Has.each fun _ => (Has.below _).elt _).lawM
  have mat : distM H (each 6 fun _ => each 6 fun _ => elt 16 (below Q0)) = each 6 fun _ => rowP entryP :=
    (Has.each fun _ => .each fun _ => (Has.below _).elt _).lawM
  have err : distM H (each 6 fun _ => elt 16 (Coin.call (Ask.gauss 3.2 0))) = rowP (eltP 16 (gauss 3.2 0)) :=
    (Has.each fun _ => (Has.gauss _ _).elt _).lawM
  simp only [lwe, PrM, lawM_true, row, mat, err, toPlant_eqC, upToC]
  congr 3
  · rw [← again_Ae]
    congr 1; funext A
    conv_rhs => enter [2, s]; rw [mean_plant _ c g]
    rw [mean_comm (stringP G)]
    congr 1; funext x
    rw [mean_comm (stringP G)]
    simp only [← planted_succ]
  · rw [← again_W c g, ← again_Ae]
    congr 1; funext A
    rw [mean_comm]
    simp only [put_planted]
theorem plantsC : PlantsC := by
  intro G F α H ρ 𝒜 U event _
  have first : chanceC H ρ U 𝒜 event = (upToC H ρ 𝒜 U event 0).toReal := by
    have (s : Crs G) (π : Trapdoor G) : s.withTrapdoor π 0 = s := by simp [Crs.withTrapdoor]
    simp only [upToC, this, mean_const]
    unfold chanceC PrM
    rw [lawM_true, lawM_string]
    congr 2; funext s
    exact (lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans (mean_play U _ _)
  have last : plantedC H ρ 𝒜 U event (fun s _ => realC ρ s) = (upToC H ρ 𝒜 U event (32 * G.n)).toReal := by
    rw [planted_eqC, chanceByC, upToC]
    refine congrArg (fun f => (mean (stringP G) f).toReal) (funext fun s => ?_)
    exact pays_plant H U _ _
  rw [first, last, ← sub_le_iff_le_add, ← sum_range_sub' fun n => (upToC H ρ 𝒜 U event n).toReal]
  refine sum_le_sum fun n hn => ?_
  rw [lwe_eqC H ρ 𝒜 U event (mem_range.1 hn), abs_sub_comm]
  exact le_abs_self _
end Moulin.Engine.End
