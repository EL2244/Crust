import RobustTables.Proof.After.TablesTurn

/-! # From fixed tables to random ones -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p}

instance (z : Table X.R) : Countable z.Val := by
  rcases z with (_ | _) | l | _ | _
  · infer_instance
  · infer_instance
  · cases l <;> infer_instance
  · infer_instance
  · infer_instance
theorem midRun_eq {β : Type} (C C' : Finset p.Party) (Q ν key) (A : X.MidPlayer β) :
    midRun C C' Q ν key A = aside Table.law (aside After.law (A.serve (midHost C C' Q ν key) ({}, {}, {}))) := by
  unfold midRun
  congr 3
theorem lowRun_eq {β : Type} (C C' : Finset p.Party) (Q ν key) (A : X.LowPlayer β) :
    lowRun C' (moveWith ν C C' Q key) key A = aside Table.law (A.serve (lowHost C C' Q ν key) ({}, {}, {})) := by
  unfold lowRun
  congr 2
theorem after_eq {β : Type} (C C' : Finset p.Party) (A : X.MidPlayer β) :
    after C C' A = Prod.fst <$> aside After.law (aside cellLaw (A.serve (afterHost C C') ({}, fun _ _ => 0))) := by
  unfold after
  congr 4

theorem fixes : Fixes := fun p X C C' Q ν key β A test E h => by
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  rw [mean_lawWith_seq, mean_lawWith_seq, midRun_eq, lowRun_eq]
  refine aside_le _ _ _ _ _ _ _ _ _ fun γ => ?_
  rw [mean_lawWith_serve, after_eq, mean_lawWith_map]
  refine turn_le C C' γ _ _ _ _ _ _ _ _ (fun _ => mean_ind_le_one _ _) fun α c => ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]
  have := h γ α c e (fun r => mean (lawWith E.answer (test r.1 r.2.1.2.1.toCore r.2.1.2.2) r.2.2) fun r => ind r.1)
    (fun r => mean (lawWith E.answer (test r.1 r.2.2.1.2.1 r.2.2.1.2.2) r.2.2.2) fun r => ind r.1) (fun _ => mean_ind_le_one _ _)
    fun r r' ⟨a, _, b⟩ => by rw [a, b]
  rwa [one_mul, add_zero] at this

end RobustTables.After
