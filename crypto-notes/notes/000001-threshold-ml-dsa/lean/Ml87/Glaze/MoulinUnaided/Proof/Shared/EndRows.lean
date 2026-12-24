import Ml87.Glaze.Moulin.Proof.Engine.EndRows
import Ml87.Glaze.MoulinUnaided.Proof.Shared.EndDraws
-- A copy of `MoulinUnaided.Proof.Shared.EndRows`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.End
open Classical Finset Function
open Moulin.Engine.End
open _root_.Common (each gauss)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type} (ν : Naming G)
variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F ν α) (U : Upper F) (event : α → U.σ → Prop)
attribute [local irreducible] eltP familyP

def onString (s : Crs ν.N) : ℝ≥0∞ := pays U H (fun e l => l.pmf e) true (runs ν ρ s (real ρ) 𝒜) (hits U event)
def upTo (n : ℕ) : ℝ≥0∞ := mean (stringP ν.N) fun s => mean (plantP ν.N (gauss 3.2 0)) fun π =>
  onString ν H ρ 𝒜 U event (s.withTrapdoor π n)
theorem pays_planting (p : Trapdoor ν.N → F.I → Mid F β) (g : β × U.σ → ℝ≥0∞) :
    pays U H (fun e l => l.pmf e) true (fun k => trapdoors ν >>= fun π => p π k) g =
      mean (plantP ν.N (gauss 3.2 0)) fun π => pays U H (fun e l => l.pmf e) true (p π) g := by
  unfold pays
  rw [mean_comm]
  simp only [ev_bind, has_planting ν H U _ _ _, mean_bind, mean_map]
  rfl
theorem toPlant_eq (n A b) : distM H (toPlant ν ρ 𝒜 U event n A b) true = mean (stringP ν.N) fun s =>
    mean (plantP ν.N (gauss 3.2 0)) fun π =>
      onString ν H ρ 𝒜 U event (put n b (({ s with Ae := fun e i => A i e } : Crs ν.N).withTrapdoor π n)) := by
  rw [toPlant, lawM_true, lawM_string]
  congr 1; funext s
  refine (congrArg (distM H · true) (by rfl)).trans ((lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans
    ((mean_play U _ _).trans ((pays_planting ν H U _ _).trans (congrArg _ (funext fun π => ?_)))))
  rw [onString]; rfl
theorem lwe_eq {n : ℕ} (hn : n < 32 * ν.N.n) : lwe H 16 Q0 6 6 (toPlant ν ρ 𝒜 U event n) =
    |(upTo ν H ρ 𝒜 U event (n + 1)).toReal - (upTo ν H ρ 𝒜 U event n).toReal| := by
  obtain ⟨c, g, rfl⟩ : ∃ (c : Party ν.N) (g : Fin 32), n = 32 * c.val + g.val :=
    ⟨⟨n / 32, by omega⟩, ⟨n % 32, by omega⟩, by dsimp only; omega⟩
  have row : distM H (each 6 fun _ => elt 16 (below Q0)) = rowP entryP := (Has.each fun _ => (Has.below _).elt _).lawM
  have mat : distM H (each 6 fun _ => each 6 fun _ => elt 16 (below Q0)) = each 6 fun _ => rowP entryP :=
    (Has.each fun _ => .each fun _ => (Has.below _).elt _).lawM
  have err : distM H (each 6 fun _ => elt 16 (Coin.call (Ask.gauss 3.2 0))) = rowP (eltP 16 (gauss 3.2 0)) :=
    (Has.each fun _ => (Has.gauss _ _).elt _).lawM
  simp only [lwe, PrM, lawM_true, row, mat, err, toPlant_eq, upTo]
  congr 3
  · rw [← again_Ae]
    congr 1; funext A
    conv_rhs => enter [2, s]; rw [mean_plant _ c g]
    rw [mean_comm (stringP ν.N)]
    congr 1; funext x
    rw [mean_comm (stringP ν.N)]
    simp only [← planted_succ]
  · rw [← again_W c g, ← again_Ae]
    congr 1; funext A
    rw [mean_comm]
    simp only [put_planted]
theorem plants_at : chance ν H ρ 𝒜 U event ≤ ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlant ν ρ 𝒜 U event n) +
    planted ν H ρ 𝒜 U event fun _ _ => real ρ := by
  have first : chance ν H ρ 𝒜 U event = (upTo ν H ρ 𝒜 U event 0).toReal := by
    have (s : Crs ν.N) (π : Trapdoor ν.N) : s.withTrapdoor π 0 = s := by simp [Crs.withTrapdoor]
    simp only [upTo, this, mean_const]
    unfold chance PrM
    rw [lawM_true, lawM_string]
    congr 2; funext s
    exact (lawM_decide _ fun y : (α × World G) × U.σ => event y.1.1 y.2).trans (mean_play U _ _)
  have last : planted ν H ρ 𝒜 U event (fun _ _ => real ρ) = (upTo ν H ρ 𝒜 U event (32 * ν.N.n)).toReal := by
    rw [planted_eq, chanceBy, upTo]
    refine congrArg (fun f => (mean (stringP ν.N) f).toReal) (funext fun s => ?_)
    exact pays_planting ν H U _ _
  rw [first, last, ← sub_le_iff_le_add, ← sum_range_sub' fun n => (upTo ν H ρ 𝒜 U event n).toReal]
  refine sum_le_sum fun n hn => ?_
  rw [lwe_eq ν H ρ 𝒜 U event (mem_range.1 hn), abs_sub_comm]
  exact le_abs_self _
theorem plants : Plants := fun _ _ _ ν H ρ 𝒜 U event _ => plants_at ν H ρ 𝒜 U event
end MoulinUnaided.Engine.Shared.End
