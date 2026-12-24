import MoulinHelped.LateNames.Main
import MoulinHelped.LateNames.More.Statement
/-! # The shape of the forger and of the finder -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open MoulinMajority
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common
open Common.Hop (tools)
variable {G : Setup}
theorem run_trimL (all) (A : Adversary G Win) : (keptLate G all).run A = (simulatorLate G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, keptLate, e, bind_map_left]
  rfl
theorem leads_trimL (all) : ShapedAbove (keptLate G all) Move.isOra IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨⟨ans, r⟩, Inv, a, b⟩ := profilesLate G
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem fwL (all) : Forwards (keptLate G all) Move.isOra IdealSigner.Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem shapesL (G : Setup) (κ) (all) : let C := G.caps
    Shape (forgingAll G all κ) (fun _ => true) (fun A => forger C (innerLate G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written C ·.2.2.2) ∧
    Shape (findingAll G all κ) (fun _ => true) (fun A => finder C (innerLate G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Moulin.Proof.Chain.Written C ·.2.2.2) := by
  refine ⟨⟨fun A => ?_, ?_, ?_, ?_⟩, fun A => ?_, ?_, ?_, ?_⟩
  · simp only [forgingAll, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimL]
    exact funext fun i => (forger_eq ..).symm
  · exact joined κ (leads_trimL all) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (L := keptLate G all) (fwL all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
  · simp only [findingAll, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimL]; rfl
  · exact joined κ (leads_trimL all) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact Forwards.comp (L := keptLate G all) (fwL all) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
end MoulinHelped.KeyOnly
