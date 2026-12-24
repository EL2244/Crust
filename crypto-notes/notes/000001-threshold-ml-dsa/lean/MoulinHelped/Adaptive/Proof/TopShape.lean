import MoulinHelped.Adaptive.Proof.TopReserve
import MoulinHelped.Adaptive.Further
import MoulinMajority.Proof.Forms
/-! # The forger and the finder as single layers -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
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
theorem joinedFalls (prof : ProfilesFalls) (all : Bool) {I' Q' β : Type} {R' : Q' → Type} {J J' : Type}
    {M : Layer Unit IdealSigner.Call.Reply Box.Output J Reduction.Ask.Reply Chain.Claim} {N : Layer J Reduction.Ask.Reply Chain.Claim I' R' β}
    {o' d d' c} (κ : ℕ) (b : ShapedAbove M IdealSigner.Call.isOra Reduction.Ask.isOra d (fun _ : J' => True) (max · 1) 0 1 1 False)
    (e : Hop.Shaped N Reduction.Ask.isOra o' d' (Written G.caps) c 18 1 False) (hc : ∀ k, c k ≤ max k 1) :
    let L := (trimmedFalls G all).comp ((oneKey G.caps κ).comp (M.comp N))
    ∃ ans Inv φ, L.Reads Act.isOra o' (fun s => ((), (), d s.2.2.1, d' s.2.2.2)) ans (max · 1) ∧
      Reserve L Act.isOra (Sum.elim o' fun _ => true) Inv φ 4522 4522 ∧ ∀ s, Inv s → Written G.caps (d' s.2.2.2) := by
  obtain ⟨⟨ans, r⟩, Inv, φ, φ', u, v⟩ := prof G
  have h1 := hc 1
  obtain ⟨ans', Inv', r', st, f, -⟩ := Chain.widen (c' := (max · 1)) ((Hop.Shaped.comp'' tools Hop.lasts le_rfl (leads_one False G.caps κ)
    (.comp'' tools Hop.lasts le_rfl b e)).mono (w' := 106) (fits' := fun d => Written G.caps d.2.2) (by omega) fun _ d => d.2.2)
    fun k => by have := hc k; have := hc (c k); simp only [id]; omega
  have r₀ : (trimmedFalls G all).Reads Act.isOra IdealSigner.Call.isOra (fun _ => ()) ans id := ⟨r.host, r.weigh⟩
  have u₀ : Reserve (trimmedFalls G all) Act.isOra (Sum.elim IdealSigner.Call.isOra fun _ => true) Inv φ 1 1025 :=
    ⟨u.first, u.host, fun o => u.last _⟩
  have v₀ : Reserve (trimmedFalls G all) Act.isOra (onBelow (!IdealSigner.Call.isOra ·)) Inv φ' 0 32 := ⟨v.first, v.host, fun o => v.last _⟩
  exact ⟨_, _, _, Made.reads_comp r₀ r', (u₀.comp (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r').1 v₀ st).mono (by norm_num) (by norm_num),
    fun s hs => f _ hs.2⟩
theorem passes_falls (all : Bool) : KeyOnly.Forwards (trimmedFalls G all) Act.isOra IdealSigner.Call.isOra := fun x s h => by
  rcases x with (_ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _)) | _ <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem small_falls : Small Act.isOra (Act.Reply (G := G)) := by
  refine Hop.small_of_kinds kinds (fun β h => ?_) fun x h => ?_
  · simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> infer_instance
  · rcases x with (_ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _)) | _ <;> first | exact ans_kind z | cases h
theorem forger_of (prof : ProfilesFalls) : ForgerIsAlgorithm := fun G all κ => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  obtain ⟨ans, Inv, φ, r, s, f⟩ := joinedFalls prof all κ (leads_for G.caps) (made_solver (I' := (Shared.Gauss.Key × Mat) × Vec 6 Fq) G.caps
    (fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩)) (·.1) (·.1.2) (·.2)) fun _ => le_max_left ..
  have e : forgerFalls G all κ = (forgingFalls G all κ).run := funext fun A => by
    simp only [forgingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]
    exact funext fun i => (forger_eq ..).symm
  rw [e]
  exact ⟨ans, Reserve.reduction (L := forgingFalls G all κ) r s le_rfl f (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
    small_falls (Hop.small_const Out) (KeyOnly.Forwards.comp (passes_falls all) (.comp (passes_one _ κ)
      (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))) le_rfl⟩
theorem finder_of (prof : ProfilesFalls) : FinderIsAlgorithm := fun G κ => by
  obtain ⟨ans, Inv, φ, r, s, f⟩ := joinedFalls prof true κ (leads_low G.caps) (made_solver (I' := Mat × Vec 6 Fq) G.caps
    (fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0) (·.1) (·.1) (·.2)) fun _ => le_max_left ..
  have e : (fun A => KeyOnly.finder G.caps (seenFrom G true κ A)) = (findingFalls G κ).run := funext fun A => by
    simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
  rw [e]
  exact ⟨ans, Reserve.reduction (L := findingFalls G κ) r s le_rfl f (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
    small_falls (Hop.small_const Out) (KeyOnly.Forwards.comp (passes_falls true) (.comp (passes_one _ κ)
      (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))) le_rfl⟩
end MoulinHelped.Adaptive
