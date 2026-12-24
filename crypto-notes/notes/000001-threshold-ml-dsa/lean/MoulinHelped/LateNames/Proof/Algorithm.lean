import MoulinHelped.LateNames.Proof.KeyOnly
/-! # The forger as one layer -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.KeyOnly
open MoulinMajority
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common
open Common.Hop (tools)
variable {G : Setup}

def trimmedLate (G : Setup) := ({ simulatorLate G with last := fun o z => (simulatorLate G).last (trim false o) z } : Layer ..)
theorem run_trimmedLate (A : Adversary G Win) : (trimmedLate G).run A = (simulatorLate G).run fun i => trim false <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmedLate, e, bind_map_left]
  rfl
theorem leads_trimmedLate : ShapedAbove (trimmedLate G) Move.isOra IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨⟨ans, r⟩, Inv, a, b⟩ := profilesLate G
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem run_forgingLate (κ) (A : Adversary G Win) : forger G.caps (innerLate G false κ A) = (forgingLate G κ).run A := by
  rw [show forgingLate G κ = (trimmedLate G).comp ((oneKey G.caps κ).comp ((coreFor G.caps).comp (solverFor G.caps fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩)))) from rfl]
  simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedLate]
  exact funext fun i => (forger_eq ..).symm
theorem algorithmLate : LateNames.ForgerIsAlgorithm := fun G κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨sm, -⟩ := shapes G κ
  have fw : Forwards (trimmedLate G) Move.isOra IdealSigner.Call.isOra := fun x s h => by
    rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
  refine Hop.Shaped.reduction (L := forgingLate G κ)
    (joined κ leads_trimmedLate (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out)
    (.inr (.inr ⟨Forwards.comp fw (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))), le_rfl⟩))
  exact run_forgingLate κ A
end MoulinHelped.KeyOnly
