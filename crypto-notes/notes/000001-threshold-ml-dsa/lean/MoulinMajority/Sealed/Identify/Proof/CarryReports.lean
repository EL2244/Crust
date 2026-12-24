import MoulinMajority.Sessions.Proof.Base
/-! # Reports are never taken back -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Approvals.Core MoulinMajority.Linking.Mch
open MoulinMajority.Approvals (Does)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G}

theorem settle_told (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : At o (s.reports ⊆ ·.2.reports) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle]; cases s.runs[c]?
    · exact at_pure (List.Subset.refl _)
    refine at_bind (P := (s.reports ⊆ ·.2.reports)) ?_ fun r u => (ih r.1 r.2).mono fun _ v => List.Subset.trans u v
    cases x <;> first | exact at_map (at_any fun _ => List.Subset.refl _) | exact at_pure (List.Subset.refl _) | exact at_pure (List.subset_cons_self ..)
  | send f k => rw [State.settle]; cases s.runs[c]? <;> exact at_pure (List.Subset.refl _)
  | done | fail => exact at_pure (List.Subset.refl _)
theorem enter_told (e : Entry G) (s : State G) : At o (s.reports ⊆ ·.2.reports) (State.enter realHooks e s) := by
  unfold State.enter; dsimp only
  split
  · exact at_bind (at_true _) fun _ _ => settle_told _ _ _
  all_goals exact settle_told _ _ _
theorem early_told (w : World G) (s : State G) (c : ℕ) (a : PrepRun G) (q) : At o (fun y => s.reports ⊆ y.2.reports) (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure (List.Subset.refl _)
  | send m k => exact at_pure (List.Subset.refl _)
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure (List.Subset.refl _)
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.2 = s) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      · exact at_pure rfl
      · exact at_map (at_map (at_pure rfl))
    · obtain rfl : s' = s := u
      exact at_map (enter_told _ _)
theorem told_step (x : Move G) {y} (d : Does o x z y z') : z.2.reports ⊆ z'.2.reports := by
  obtain ⟨w, s⟩ := z
  cases x with
  | look => exact does_at (U := fun r => s.reports ⊆ r.2.reports) d (at_pure (List.Subset.refl _))
  | abort e =>
    refine does_at (U := fun r => s.reports ⊆ r.2.reports) d ?_
    rw [answer_stop]
    cases w.runs[e]? <;> exact at_pure (List.Subset.refl _)
  | start j t =>
    refine does_at (U := fun r => s.reports ⊆ r.2.reports) d ?_
    rw [answer_start]
    refine at_then o (at_pure (P := (·.2 = s)) rfl) fun b s' u => ?_
    cases u
    split_ifs <;> exact at_pure (List.Subset.refl _)
  | reply e r p =>
    refine does_at (U := fun r => s.reports ⊆ r.2.reports) d ?_
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact at_pure (List.Subset.refl _)
    rcases ha : w.runs[e]? with _ | a
    · simp [World.hears, ha] at hh
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure (List.Subset.refl _)
    rw [answer_reply _ _ _ ha hh]
    refine at_then o (P := fun y => y.2 = s) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure rfl
      · dsimp only; split_ifs
        exacts [at_pure rfl, at_map (at_map (at_any fun _ => rfl))]
    obtain rfl : s₁ = s := u
    refine at_then o (P := fun y => y.2 = s₁) ?_ fun dv s₂ u => ?_
    · split_ifs
      exacts [at_map (at_any fun _ => rfl), at_pure rfl]
    obtain rfl : s₂ = s₁ := u
    exact early_told _ _ _ _ _
  | online x =>
    refine (does_after (U := fun r => s.reports ⊆ r.2.reports) d ?_).2
    cases x with
    | ora => exact at_map (at_any fun _ => List.Subset.refl _)
    | look => exact at_pure (List.Subset.refl _)
    | sign e ts m =>
      rcases ha : s.runs[e]? with _ | a
      · simp only [State.answer, ha]; exact at_pure (List.Subset.refl _)
      rcases hr : a.result with _ | _ | pool <;> simp only [State.answer, ha, hr]
      · exact at_pure (List.Subset.refl _)
      · exact at_pure (List.Subset.refl _)
      split_ifs
      all_goals first | exact at_pure (List.Subset.refl _) | exact settle_told _ _ _
    | next e r p =>
      rcases ha : s.runs[e]? with _ | a
      · simp only [State.answer, ha]; exact at_pure (List.Subset.refl _)
      rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
      exacts [at_pure (List.Subset.refl _), at_pure (List.Subset.refl _), settle_told _ _ _]
end MoulinMajority.Sealed.Identify
