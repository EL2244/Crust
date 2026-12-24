import Rime.Mldsa87.Proof.EndPlantFairCount
import Rime.Mldsa87.Proof.EndPlantFairFr
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
theorem fair_claimOf (G : Given) (ω : Whole) (tk : Fin T) (d : Data ρ) :
    Plant.Fair (Prod.fst : Pt ρ → Dig) (ρ.K / 2 ^ 535 : ℝ) (claimOf ω tk d) := claimOf_fair G ω tk d
theorem plant_gains (G : Given) (hK : 1 ≤ ρ.K) (real guard : Bool) (w : Win) (B : Caller ρ T) (v : Gains) (N : ℕ)
    (hv : v.Bounds Call.isOra B) (hN : Sends Call.isOra B N) :
    (v.under (· + 1) (mine ρ N)).Bounds (fun c => !c matches .open ..) ((toPlant T O real guard w).run B) ∧
    Law.Calls (· matches .open ..) ((toPlant T O real guard w).run B ()) T := by
  obtain ⟨pass, sends, -⟩ := G.tools.passes _ _ _ _ _ _ _ _ (toPlant T O real guard w) Call.isOra (!isOpen ·) (· + 1)
    (profile_plant O real guard w)
  have own := (G.tools.owns _ _ _ _ _ _ _ _ (toPlant T O real guard w) Call.isOra (onBelow (!isOpen ·)) B N hN).1 _ _
    (steps_plant O hK real guard w)
  have own' := (G.tools.owns _ _ _ _ _ _ _ _ (toPlant T O real guard w) Call.isOra (onBelow (!!isOpen ·)) B N hN).2.1 _ _
    (budget_plant O hK real guard w N)
  have ne : Nonempty (toPlant T O real guard w).σ := (inferInstance : Nonempty (Whole × State ρ T))
  constructor
  · have := pass ne B v (mine ρ N) own hv
    convert this using 2; rename_i c; cases c <;> rfl
  · convert sends B T own' () using 1; funext c; cases c <;> rfl
theorem entries_gains (G : Given) (hK : 1 ≤ ρ.K) (real guard : Bool) (w : Win) (B : Caller ρ T) (v : Gains) (g : More)
    (N : ℕ) (hv : v.Bounds Call.isOra B) (hg : g.Bounds Call.isOra B) (hN : Sends Call.isOra B N) :
    (v.under (· + 1) (mine ρ N)).Bounds (fun _ => true) ((toEntries T O real guard w).run B) ∧
    (g.under (· + 1) (mine ρ N)).Bounds (fun _ => true) ((toEntries T O real guard w).run B) := by
  have own := (G.tools.owns _ _ _ _ _ _ _ _ (toEntries T O real guard w) Call.isOra (onBelow fun _ => true) B N hN).1 _ _
    (steps_ent O hK real guard w)
  have ne : Nonempty (toEntries T O real guard w).σ := (inferInstance : Nonempty (Whole × State ρ T))
  exact ⟨(G.tools.passes _ _ _ _ _ _ _ _ (toEntries T O real guard w) Call.isOra (fun _ => true) (· + 1)
      (profile_ent O real guard w)).1 ne B v (mine ρ N) own hv,
    (G.kit.passes _ _ _ _ _ _ _ _ (toEntries T O real guard w) Call.isOra (fun _ => true) (· + 1) B g (mine ρ N)
      (profile_ent O real guard w) ne own).1 hg⟩
end Rime.Mldsa87.Ideal
