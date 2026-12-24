import Moulin.Proof.Engine.RunInv
import MoulinUnaided.Carries.Proof.Engine.RunInvStep
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β : Type} {ρ : Rules G} {s : Crs G} {μ : Mode F}
theorem World.Sane.movesC {x : Move F} {w w' : World G} (h : w.Sane ρ) (hm : MovesC ρ s μ x w w') : w'.Sane ρ := by
  cases hm with
  | stay => exact h
  | start hs => exact h.started hs _ _
  | @reply _ c a e k r held off g v y ha hw hA h4 =>
    have hv : v.Sane ρ := by
      split_ifs at h4
      · exact h.fourth h4
      · rw [h4.2]; exact h
    have e := (fourth_if h4).1
    exact hv.replied (e ▸ ha) hw (e ▸ hA.1) _ _
  | refuse ha | audit ha => exact h.drop ha
  | four _ _ _ h4 => exact h.fourth h4
  | pass ha h1 h2 =>
    refine ⟨h.length, h.seat, h.cap, h.nonce, h.kept, fun c hc => ?_, h.tags⟩
    obtain rfl | hc := List.mem_cons.1 hc
    · exact ⟨_, ha, h1, h2⟩
    · exact h.passed c hc
variable (ρ s μ) in
inductive ReachC : World G → Prop
  | empty (h : ρ.Ok) : ReachC .empty
  | step {x w w'} : ReachC w → MovesC ρ s μ x w w' → ReachC w'
theorem ReachC.ok {w : World G} (h : ReachC ρ s μ w) : ρ.Ok := by
  induction h with
  | empty h => exact h
  | step _ _ ih => exact ih
theorem ReachC.sane {w : World G} (h : ReachC ρ s μ w) : w.Sane ρ := by
  induction h with
  | empty => exact sane_empty
  | step _ hm ih => exact ih.movesC hm

variable {H : Bytes → Out} {U : Upper F} {φ φ' : Payoff U α}
theorem earns_monoC {I : World G → Prop} (hI : ∀ x w w', I w → MovesC ρ s μ x w w' → I w')
    (h : ∀ f w u, I w → φ f w u ≤ φ' f w u) (A : Att F α) {w} (hw : I w) (u) :
    earnsC H U ρ s μ φ A w u ≤ earnsC H U ρ s μ φ' A w u := by
  induction A generalizing w u with
  | ret f => rw [earns_retC, earns_retC]; exact h f w u hw
  | coin n k ih => rw [earns_coinC, earns_coinC]; exact mean_mono _ fun i _ => ih i hw u
  | ask x K ih => rw [earns_askC, earns_askC]; exact mean_mono _ fun r hr => ih _ (hI x w _ hw (moves_of_lawC hr)) _
theorem earns_leC {I : World G → Prop} (hI : ∀ x w w', I w → MovesC ρ s μ x w w' → I w') {c : ℝ≥0∞}
    (h : ∀ f w u, I w → φ f w u ≤ c) (A : Att F α) {w} (hw : I w) (u) : earnsC H U ρ s μ φ A w u ≤ c :=
  (earns_monoC (φ' := fun _ _ _ => c) hI h A hw u).trans (mean_const _ c).le
theorem earns_coupleC {μ' : Mode F} {Lost : World G → Prop} {T : World G → U.σ → World G → U.σ → Prop}
    (hL : ∀ x w w', Lost w → MovesC ρ s μ x w w' → Lost w') (h0 : ∀ f w u, Lost w → φ f w u = 0)
    (hφ : ∀ f w u w' u', T w u w' u' → φ f w u ≤ φ' f w' u')
    (hT : ∀ x w u w' u', T w u w' u' → ∀ g g' : x.Reply → World G → U.σ → ℝ≥0∞,
      (∀ r v t v' t', T v t v' t' → g r v t ≤ g' r v' t') → (∀ r v t, Lost v → g r v t = 0) →
      mean (lawMoveC H U ρ s μ x w u) (fun r => g r.1.1 r.1.2 r.2) ≤
        mean (lawMoveC H U ρ s μ' x w' u') fun r => g' r.1.1 r.1.2 r.2)
    (A : Att F α) {w u w' u'} (h : T w u w' u') : earnsC H U ρ s μ φ A w u ≤ earnsC H U ρ s μ' φ' A w' u' := by
  induction A generalizing w u w' u' with
  | ret f => rw [earns_retC, earns_retC]; exact hφ f w u w' u' h
  | coin n k ih => rw [earns_coinC, earns_coinC]; exact mean_mono _ fun i _ => ih i h
  | ask x K ih =>
    rw [earns_askC, earns_askC]
    exact hT x w u w' u' h (fun r v t => earnsC H U ρ s μ φ (K r) v t) (fun r v t => earnsC H U ρ s μ' φ' (K r) v t)
      (fun r _ _ _ _ h => ih r h) fun r v t hv => le_zero_iff.1 (earns_leC hL (fun f w u h => (h0 f w u h).le) _ hv t)
end Moulin.Engine
