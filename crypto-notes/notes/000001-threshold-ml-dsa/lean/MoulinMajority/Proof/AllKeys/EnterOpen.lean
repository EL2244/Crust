import MoulinMajority.Proof.AllKeys.EnterStep
open Common.Hop Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure avg_le_avg)
open Moulin.Proof.OneKey (spot spotted Cells fixed_sample' avg_le_maps avg_bind' key_range passes_of_bits opened_live fixed_below_ask)
open scoped ENNReal
variable (C : Caps)

theorem fixed_ret_serve {Q Z σ α : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z)
    (H : (x : Q) → σ → Prog Z V (R x × σ)) (a : α) (s : σ) : fixed g ((Prog.ret a : Prog Q R α).serve H s) = PMF.pure (a, s) := rfl

theorem opens_mem (G : (z : Ora) → z.Ans) (l : List KeyState) (κ : ℕ) (a : (Call.under κ .publish).Reply × List KeyState)
    (ha : a ∈ (fixed G (IdealSigner.answer C (step C) (.under κ .publish) l)).support) :
    a = (none, l) ∨ ∃ (k : KeyState) (ω : Omega) (qm : Moulin.Proof.Quotient), l[κ]? = some k ∧ k.shown = none ∧
      a = (some (bits k.cls.row k.s, opened (G (.a (rhoOf ω))) k.s qm), l.set κ { k with
        shown := some (qm, opened (G (.a (rhoOf ω))) k.s qm),
        live := if Lives (bits k.cls.row k.s) (opened (G (.a (rhoOf ω))) k.s qm) then
          some (⟨rhoOf ω, G (.a (rhoOf ω)), high (Moulin.Proof.reduced (opened (G (.a (rhoOf ω))) k.s qm))⟩,
            Moulin.Proof.reduced (opened (G (.a (rhoOf ω))) k.s qm)) else none }) := by
  simp only [IdealSigner.answer] at ha
  rcases e : l[κ]? with _ | k
  · rw [e, fixed_pure, PMF.mem_support_pure_iff] at ha
    exact .inl ha
  rw [e] at ha
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  simp only [step] at ha
  rcases e0 : List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rcases shown with _ | sh <;>
    simp only [e0, fixed_map, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff] at ha
  all_goals first | exact .inl ha | skip
  simp only [fixed_bind, fixed_one, fixed_sample', fixed_pure, PMF.pure_bind, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨_, ⟨qm, -, rfl⟩, rfl⟩ := ha
  exact .inr ⟨_, ω, qm, rfl, rfl, rfl⟩

theorem step_opens (g : (z : Ora ⊕ Bytes) → Cells z) (κ : ℕ) (l : List KeyState) (t : (toKeys C).σ × Store)
    (h : Rel l t) : StepLe C g (.under κ .publish) l t := by
  intro F F' zero hF
  change (Call.under κ .publish).Reply × (List KeyState × List ℕ × Bool) × Store → ℝ≥0∞ at F'
  obtain ⟨⟨l', js, bad⟩, ks, cov⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := rel_form h
  have hf : Fits l (l.map untried) js false ks fun _ => none := h
  rw [show boxHost C (.under κ .publish) l = IdealSigner.answer C (step C) (.under κ .publish) l from rfl]
  show _ ≤ avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((toKeys C).host (.under κ .publish)
    (l.map untried, js, false)).serve (Hop.under Ora.Ans (reply C fun _ => .real)) (ks, fun _ => none))) F'
  simp only [toKeys]
  have n1 : ∀ κ' u, Call.under κ .publish ≠ .under κ' (.use u) := by intro _ _ e; cases e
  have n2 : ∀ z, Call.under κ .publish ≠ .ora z := by intro _ e; cases e
  rw [answer_untried C _ n1, serve_seq, fixed_map, fixed_bind, fixed_side, fixed_map, PMF.map_comp,
    fixed_answer_table C (fun z => g (.inl z)) (seen g) (fun _ => rfl) (fun _ _ => rfl) _ n2 n1]
  simp only [avg_map, avg_bind']
  refine avg_le_avg fun a ha => ?_
  rcases opens_mem C (seen g) l κ a ha with rfl | ⟨k, ω, qm, hk, hsh, rfl⟩
  · simp only [Function.comp_apply, fixed_ret_serve, avg_pure]
    exact hF _ _ _ h
  · have mk := List.mem_of_getElem? hk
    have hs : InRange k.s := hf.range k mk
    have hl0 : k.live = none := by
      rcases e : k.live with _ | x
      · rfl
      · have := hf.shown k mk (by simp [e]); rw [hsh] at this; cases this
    have n : κ ∉ js := fun m => by
      obtain ⟨kk, k', -, hk', hm⟩ := hf.at_of_mem m
      rw [hk] at hk'; cases hk'; rw [hm.live] at hl0; cases hl0
    simp only [Function.comp_apply, List.getElem?_map, Fits.get_set hk, Option.map_some, untried]
    by_cases hL : Lives (bits k.cls.row k.s) (opened (seen g (Ora.a (rhoOf ω))) k.s qm)
    · simp only [hL, if_true]
      rw [fixed_below_ask]
      simp only [reply, fixed_pure, PMF.pure_map, avg_pure, Function.comp_apply]
      have hP : Moulin.Proof.Passes k.cls.row k.s := passes_of_bits k.cls hs hL.1
      obtain ⟨φ, hφ, -⟩ := opened_live (seen g (Ora.a (rhoOf ω))) hs
      have hT := (hφ qm hL.2).1
      by_cases hG : Good k.cls (seen g (Ora.a (rhoOf ω)))
      · simp only [hP, hG, and_self, if_true]
        refine hF _ _ _ (Fits.join hf hk n rfl rfl rfl (kk := ⟨k.cls, rhoOf ω, seen g (Ora.a (rhoOf ω)), k.s, ⟨[], []⟩⟩)
          ?_ rfl rfl rfl rfl hG)
        simp only [Kept.pk, Kept.T, hT]
      · refine le_of_eq_of_le (zero _ ?_) zero_le
        exact ⟨κ, _, _, Fits.get_set hk, rfl, rfl, hG⟩
    · simp only [hL, if_false, fixed_ret_serve, avg_pure, Function.comp_apply]
      refine hF _ _ _ ?_
      exact Fits.set hf hk rfl rfl rfl (fun m => absurd m n) (fun _ => rfl) (by intro e; cases e)
end MoulinMajority.AllKeys
