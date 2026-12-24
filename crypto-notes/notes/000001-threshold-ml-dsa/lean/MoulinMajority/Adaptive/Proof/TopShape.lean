import MoulinMajority.Adaptive.Proof.TopPlan
import MoulinMajority.Adaptive.Further
import MoulinMajority.Proof.Forms
/-! # The forger and the finder as single layers -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common
open Common.Hop (tools)
open Moulin.Proof.Chain (Written)
open MoulinMajority.KeyOnly (kinds kinds_comp none_kind flat_ora ans_kind leads_for leads_low made_solver passes_one passes_core passes_sis
  coreFor solverFor solver forger_eq)
variable {G : Setup}

theorem run_trimmedFalls (all : Bool) (A : Attacker G Win) : (trimmedFalls G all).run A = (simulatorFalls G).run fun i => trim all <$> A i := by
  funext i
  have e {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → β) (s : σ) :
      (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
    induction p generalizing s with
    | ret => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => exact (bind_congr (x := h x s) fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind ..).symm
  simp only [Layer.run, trimmedFalls, e, bind_map_left]
  rfl
theorem leads_falls (prof : ProfilesFalls) (all : Bool) :
    ShapedAbove (trimmedFalls G all) Act.isOra IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  obtain ⟨⟨ans, r⟩, Inv, a, b⟩ := prof G
  exact ⟨ans, Inv, ⟨r.host, r.weigh⟩, ⟨a.first, a.host, fun o => a.last _⟩, ⟨b.first, b.host, fun o => b.last _⟩, fun _ _ => trivial, False.elim⟩
theorem joinedFalls {I' Q' β : Type} {R' : Q' → Type} {J J' : Type} {L : Layer Unit (Act.Reply (G := G)) Win Unit IdealSigner.Call.Reply Box.Output}
    {M : Layer Unit IdealSigner.Call.Reply Box.Output J Reduction.Ask.Reply Chain.Claim} {N : Layer J Reduction.Ask.Reply Chain.Claim I' R' β}
    {o' d d' c} (κ : ℕ) (a : ShapedAbove L Act.isOra IdealSigner.Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False)
    (b : ShapedAbove M IdealSigner.Call.isOra Reduction.Ask.isOra d (fun _ : J' => True) (max · 1) 0 1 1 False)
    (e : Hop.Shaped N Reduction.Ask.isOra o' d' (Written G.caps) c 18 1 False) (hc : ∀ k, c k ≤ max k 1) (h1 : c 1 ≤ 1) :
    Hop.Shaped (L.comp ((oneKey G.caps κ).comp (M.comp N))) Act.isOra o' (fun s => ((), (), d s.2.2.1, d' s.2.2.2)) (Written G.caps ·.2.2.2)
      (max · 1) 4522 1 False :=
  Chain.widen ((Hop.Shaped.comp'' tools Hop.lasts le_rfl a (.comp'' tools Hop.lasts le_rfl (leads_one False _ κ) (.comp'' tools Hop.lasts le_rfl b e))).mono
    (by simp only [id]; omega) fun _ d => d.2.2.2) fun k => by have := hc k; simp only [id]; omega
theorem passes_falls (all : Bool) : KeyOnly.Forwards (trimmedFalls G all) Act.isOra IdealSigner.Call.isOra := fun x s h => by
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem small_falls : Small Act.isOra (Act.Reply (G := G)) := by
  refine Hop.small_of_kinds kinds (fun β h => ?_) fun x h => ?_
  · simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> infer_instance
  · rcases x with (_ | _ | _ | _ | (z | _ | _ | _)) | _ <;> first | exact ans_kind z | cases h
theorem forger_of (prof : ProfilesFalls) : ForgerIsAlgorithm := fun G all κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  refine Hop.Shaped.reduction (L := forgingFalls G all κ)
    (joinedFalls κ (leads_falls prof all) (leads_for _) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2))
      (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) small_falls (Hop.small_const Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (passes_falls all) (.comp (passes_one _ κ)
      (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _))), le_rfl⟩))
  simp only [forgingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]
  exact funext fun i => (forger_eq ..).symm
theorem finder_of (prof : ProfilesFalls) : FinderIsAlgorithm := fun G κ => by
  refine Hop.Shaped.reduction (L := findingFalls G κ)
    (joinedFalls κ (leads_falls prof true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
    (fun A => ?_) rfl (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))) small_falls (Hop.small_const Out)
    (.inr (.inr ⟨KeyOnly.Forwards.comp (passes_falls true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _))), le_rfl⟩))
  simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
end MoulinMajority.Adaptive
