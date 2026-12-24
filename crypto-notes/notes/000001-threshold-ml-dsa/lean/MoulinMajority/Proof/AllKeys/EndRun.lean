import MoulinMajority.Proof.AllKeys.EndOpen
import MoulinMajority.Proof.AllKeys.EndUse
open Shared.Gauss
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {α β : Type} (C : Caps) (G : (z : Box.Ora ⊕ Bytes) → OnBytes.Cells z)

theorem step_le (x : IdealSigner.Call) (s : LeftS) (t : RightS) (F : x.Reply × LeftS → ℝ≥0∞) (F' : x.Reply × RightS → ℝ≥0∞)
    (h : Fits s t) (zero : ∀ r, Lost r.2 → F r = 0) (hF : ∀ r s' t', Fits s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed G (hostL C x s)) F ≤ avg (fixed (rightOf G) (hostR C x t)) F' := by
  obtain ⟨⟨l, js, fl⟩, ks, cov⟩ := s
  obtain ⟨⟨ss, cov'⟩, l'⟩ := t
  obtain ⟨h1, h2, h3, hf⟩ := h
  dsimp only at h1 h2 h3 hf
  subst h1 h2 h3
  rcases x with (y | rho | ⟨rid, ω⟩) | cls | ⟨κ, y⟩
  · rw [hostL_h, hostR_h]; exact OneKey.avg_le_maps _ _ hF fun a _ => ⟨rfl, rfl, rfl, rfl, hf⟩
  · rw [hostL_a, hostR_a, avg_pure, avg_pure]; exact hF _ _ _ ⟨rfl, rfl, rfl, hf⟩
  · rw [hostL_tie, hostR_tie, avg_pure, avg_pure]; exact hF _ _ _ ⟨rfl, rfl, rfl, hf⟩
  · exact step_key C G cls hf F F' hF
  · cases y with
    | publish => exact step_opens C G κ hf F F' zero hF
    | use u => exact step_use C G κ u hf F F' hF
    | seed j =>
      rcases j with _ | j
      · exact step_omega C G κ hf F F' hF
      · exact step_moves C G κ _ (by simp) (fun _ => by simp) (by simp) hf F F' hF
    | mask j rid => exact step_moves C G κ _ (by simp) (fun _ => by simp) (by simp) hf F F' hF
    | sums j => exact step_moves C G κ _ (by simp) (fun _ => by simp) (by simp) hf F F' hF

theorem leaves_serve {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    {P : γ → Prop} {p : Prog Q R γ} (hp : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Core.leaves_any _ fun r => ih r.1 (hp r.1) r.2
theorem leaves_fmap {Q : Type} {R : Q → Type} {f : α → β} {P : β → Prop} {p : Prog Q R α} (hp : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := by
  induction p with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_true {Q : Type} {R : Q → Type} {c : Prop} (hc : c) (p : Prog Q R α) : Leaves (fun _ => c) p := by
  induction p with
  | ret a => exact hc
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem toKeys_flag (x : IdealSigner.Call) (s : Up) (h : s.2.2 = true) : Leaves (fun r : x.Reply × Up => r.2.2.2 = true)
    ((toKeys C).host x s : Prog (Ask ⊕ Box.Ora) (Two Ask.Reply Box.Ora.Ans) (x.Reply × Up)) := by
  have any (p : Box.X (x.Reply × List KeyState)) : Leaves (fun r : x.Reply × Up => r.2.2.2 = true)
      ((fun r => (r.1, r.2, s.2)) <$> side p : Prog (Ask ⊕ Box.Ora) (Two Ask.Reply Box.Ora.Ans) (x.Reply × Up)) :=
    leaves_fmap (leaves_true h _)
  rcases x with (y | rho | ⟨rid, ω⟩) | cls | ⟨κ, y⟩
  · exact fun _ => h
  · exact fun _ => h
  · exact fun _ => h
  · exact any _
  · cases y with
    | use u =>
      exact Core.leaves_ite (fun _ _ => h) (fun _ => h)
    | publish =>
      refine Core.leaves_any _ fun r => ?_
      split
      · intro b; cases b; exacts [rfl, h]
      · exact h
    | _ => exact any _
theorem stay (x : IdealSigner.Call) (s : LeftS) (h : Lost s) : ∀ r ∈ (fixed G (hostL C x s)).support, Lost r.2 :=
  fun r hr => Core.support_fixed G (E := fun r : x.Reply × LeftS => Lost r.2) (leaves_fmap (leaves_serve _ (toKeys_flag C x s.1 h) s.2)) r hr
end MoulinMajority.AllKeys.End
