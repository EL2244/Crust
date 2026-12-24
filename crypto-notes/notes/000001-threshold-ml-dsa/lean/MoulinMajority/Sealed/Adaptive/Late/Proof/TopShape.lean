import MoulinMajority.Sealed.Adaptive.Late.Proof.Plan
import MoulinMajority.Adaptive.Proof.LightSigner
/-! # The forger, the finder and the second reduction as single layers, with late names -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common
open Common.Hop (tools)
open Moulin.Proof.Chain (Written)
open MoulinMajority.KeyOnly (kinds kinds_comp none_kind flat_ora ans_kind leads_for leads_low made_solver passes_one passes_core passes_sis
  coreFor solverFor solver forger_eq)
variable {G : Setup}

theorem run_trimmed (all : Bool) (A : Attacker G Win) : (trimmedFallsLate G all).run A = (simulatorFallsLate G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmedFallsLate, e, bind_map_left]
  rfl
theorem leads_late (prof : ProfilesLate) (all : Bool) :
    ShapedAbove (trimmedFallsLate G all) Act.isOra IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨⟨ans, r⟩, Inv, a, b⟩ := prof G
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem passes_late (all : Bool) : KeyOnly.Forwards (trimmedFallsLate G all) Act.isOra IdealSigner.Call.isOra := fun x s h => by
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem forger_of (prof : ProfilesLate) : ForgerIsAlgorithm := fun G all κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  refine Hop.Shaped.reduction (L := forgingFallsLate G all κ)
    (joinedFalls κ (leads_late prof all) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
      (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) small_falls (Hop.small_const Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (passes_late all) (.comp (passes_one _ κ)
      (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))), le_rfl⟩))
  simp only [forgingFallsLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]
  exact funext fun i => (forger_eq ..).symm
theorem finder_of (prof : ProfilesLate) : FinderIsAlgorithm := fun G κ => by
  refine Hop.Shaped.reduction (L := findingFallsLate G κ)
    (joinedFalls κ (leads_late prof true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) small_falls (Hop.small_const Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (passes_late true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _))), le_rfl⟩))
  simp only [findingFallsLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]; rfl
theorem signer_of (prof : ProfilesLate) : SignerIsAlgorithm := fun G κ pre => by
  refine signs_counted (L := findingFallsLate G κ)
    (joinedFalls κ (leads_late prof true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
    (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
    (KeyOnly.Forwards.comp (passes_late true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))) pre fun A => ?_
  simp only [findingFallsLate, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmed]; rfl
end MoulinMajority.Adaptive.Late
