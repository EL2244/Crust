import KeyMoves.Proof.EnginePlan
import KeyMoves.Proof.EngineMailCells
import MoulinTables.Proof.Engine.Normal

/-! # One family of oracles, or one table for the moves and one for each working key -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Run.Normal (keeps_inl keeps_inr mean_aside)
open MoulinCores (coupled_maps)

theorem rightNormal : RightNormal := fun T D C g π Q key H A => by
  let first (w : Serving D g) : ((π.at' w).envMail Q key H).σ := ((π.at' w).firstMail, fun _ => none)
  have S : MoulinCores.Sim (fun (a : π.Mails × Common.Tab π.ZV) (b : Common.Tab (fun _ : Pos T => Val T) × ((w : Serving D g) → Option ((π.at' w).envMail Q key H).σ)) =>
      (∀ z, a.2 (.inl z) = b.1 z) ∧ ∀ w, a.1 w = ((b.2 w).getD (first w)).1 ∧ ∀ z, a.2 (.inr ⟨w, z⟩) = ((b.2 w).getD (first w)).2 z)
      (under (ro π.ν) (π.mails Q key H)) (under (sideBy fun w => (π.at' w).envMail Q key H) (keeps fun _ : Pos T => unif (Val T))) := by
    rintro (⟨w, x⟩ | z) ⟨s, Tb⟩ ⟨Tp, σ⟩ ⟨a, b⟩ <;> dsimp only at a b
    · have e : (σ w).elim ((π.at' w).envMail Q key H).start PMF.pure = PMF.pure ((σ w).getD (first w)) := by cases σ w <;> rfl
      rw [keeps_inl]
      simp only [under, Plan.mails, sideBy, e, PMF.pure_bind, lawWith_map, PMF.map_comp, (b w).1]
      refine Coupled.map ((Cells.embed π.ν (fun z => .inr ⟨w, z⟩) (fun _ _ e => by simpa using e) _ (b w).2).mono (fun r r' d => ?_) le_rfl le_rfl)
      obtain ⟨d₁, d₂, d₃⟩ := d
      refine ⟨congrArg Prod.fst d₁, fun z => (d₃ _ (by nofun)).trans (a z), fun w' => ?_⟩
      by_cases c : w' = w
      · subst c
        simp only [comp_apply, update_self, Option.getD_some]
        exact ⟨congrArg Prod.snd d₁, d₂⟩
      · simp only [comp_apply, update_of_ne, c, ne_eq, not_false_eq_true]
        exact ⟨(b w').1, fun z => (d₃ _ fun _ e => c (by cases e; rfl)).trans ((b w').2 z)⟩
    · rw [keeps_inr]
      simp only [under, Plan.mails, Plan.atPos, lawWith_map, lawWith_call, PMF.map_comp]
      refine Coupled.map ?_
      rcases c : Tp z with _ | v
      · rw [ro_none _ ((a z).trans c), ro_none _ c]
        refine coupled_maps _ fun v _ => ⟨rfl, fun y => ?_, fun w => ⟨(b w).1, fun y => (Cells.tab_ne Tb (by nofun) _).trans ((b w).2 y)⟩⟩
        by_cases d : y = z
        · subst d; simp only [comp_apply, update_self]
        · exact (Cells.tab_ne Tb (by simpa using d) _).trans ((a y).trans (Cells.tab_ne Tp d _).symm)
      · rw [ro_some _ ((a z).trans c), ro_some _ c]
        exact Coupled.pure ⟨rfl, a, b⟩
  rw [many, Plan.outer, mean_aside, ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, Plan.onRight, mean_lawWith_map, mean_lawWith_serve]
  refine Cells.mean_le (S.run _ (s := (fun w => (π.at' w).firstMail, fun _ => none)) (t := (fun _ => none, fun _ => none))
    ⟨fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩) rfl rfl (fun _ => ind_le_one _) fun a b e => le_of_eq ?_
  dsimp only
  rw [e.1]
  refine congrArg (fun s => ind (Plan.win key H b.1 s)) (funext fun w => ?_)
  rw [(e.2.2 w).1]
  cases b.2.2 w <;> rfl

end KeyMoves.OnEngine
