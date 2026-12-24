import RobustTables.Proof.Chain.Shown.Plan
import RobustTables.Proof.Run.Join

/-! # The run for `u` with `e_u` shown early: the step for one key, from its parts -/
noncomputable section
namespace RobustTables.Shown
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open RobustTables.Run (ToolsHop base mean_closed price_ge)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
variable {U : Sets p.Party p.f}

theorem hosts_of (hop : ToolsHop Y C U) (counts : Counts Y C U) (fold : FoldTrue Y C U) (inner : Run.Inner Y C U) (feigned : FoldBlank Y C U)
    (fit : Run.Fit Y C U) (N : ℕ) (key : Key) {α β : Type} (g : Run.Base X β) (t : β) (P : Y.Player C α) {h h' m : ℕ} (calls : P.Calls h h' m)
    (F : α × X.State × β → ℝ≥0∞) (le : ∀ r, F r ≤ 1) :
    mean (lawWith g (shownRan U N key P) t) (fun r => if r.1.2.2.2.1 then 1 else F (r.1.1, r.1.2.1, r.2)) ≤
      mean (lawWith g (played C U.1 N key (unshown U P)) t) (fun r => F (r.1.1, r.1.2, r.2)) + .ofReal (Y.price C h' m) := by
  obtain ⟨c₁, c₂⟩ := counts _ α N key g P t h h' m calls
  have h₁ := hop fit _ _ _ _ g _ t _ (fun r => if r.1.2.2.2.1 then 1 else F (r.1.1, r.1.2.1, r.2)) c₂ fun r => by split_ifs; exacts [le_rfl, le _]
  have h₂ := fold _ α N key g P t F le
  have h₃ := inner fit _ _ _ (fun r => F (r.1, r.2.1)) c₁ fun _ => le _
  have h₄ := congrArg (mean · F) (feigned _ α N key g P t)
  simp only [mean_map] at h₄
  rw [shownRan, lawWith_sample_seq]
  simp only [lawWith_sample_seq]
  refine h₁.trans ((add_le_add_left ((le_of_eq (mean_congr _ fun r _ => ?_)).trans (h₂.trans h₃)) _).trans ?_)
  · by_cases a : r.2.2.Foul <;> simp [a]
  · rw [add_assoc]
    exact add_le_add h₄.le (price_ge fit.least h' m)

theorem step_of (hop : ToolsHop Y C U) (counts : Counts Y C U) (fold : FoldTrue Y C U) (inner : Run.Inner Y C U) (feigned : FoldBlank Y C U)
    (fit : Run.Fit Y C U) (N : ℕ) (ν : Shares → PMF Pair) (key : Key) {α : Type} (P : Y.Player C α) (test : X.Test α) (E : Firm.Hashing) {h h' m : ℕ}
    (calls : P.Calls h h' m) :
    E.Pr (do let r ← closed ν (shownRan U N key P); pure ((← test r.1 r.2.1.2.1.toCore r.2.1.2.2) ∨ r.2.2.2.1)) ≤
      E.Pr (do let r ← closed ν (played C U.1 N key (unshown U P)); test r.1 r.2.2.1.toCore r.2.2.2) + Y.price C h' m := by
  have pos : 0 ≤ Y.price C h' m := by unfold price; positivity
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos ?_
  rw [E.law_true, E.law_true, ← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq, mean_closed, mean_closed]
  refine le_trans (mean_mono _ fun r _ => ?_) (hosts_of hop counts fold inner feigned fit N key (base ν E) _ P calls
    (fun r => mean (lawWith E.answer (test r.1 r.2.1.2.1.toCore r.2.1.2.2) r.2.2.2.2.2) fun y => ind y.1) fun _ => mean_ind_le_one _ _)
  split_ifs with b
  · exact mean_ind_le_one _ _
  · rw [mean_lawWith_seq]
    exact mean_mono _ fun y _ => by rw [mean_lawWith_pure]; exact ind_mono fun k => k.resolve_right b

end RobustTables.Shown
