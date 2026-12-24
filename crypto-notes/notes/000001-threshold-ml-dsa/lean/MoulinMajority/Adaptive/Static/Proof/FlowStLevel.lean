-- Counterpart under static corruption: `MoulinMajority.Proof.FlowStLevel`.
import MoulinMajority.Adaptive.Static.Proof.FlowStStage
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {β : Type} {P : Plan} {t : Task G}
attribute [local simp] PartySteps.st_fly_after_cons PartySteps.st_done_after PartySteps.st_fail_after PartySteps.st_after_nil PartySteps.stShape_fly' PartySteps.stShape_fail' PartySteps.stShape_done'

theorem walk_reach' (p : Program Affine β) (n : Bool → ℕ) (seen : List OpenedRelation) (γ : List (Got G)) :
    walk p n seen (γ.map (·.1)) = (reach p n seen γ).bind fun x => x.getLeft?.map fun y => (y.1, y.2.1, y.2.2.map (·.1)) := by
  induction γ generalizing p n seen with
  | nil => cases p <;> rfl
  | cons g γ ih =>
    cases p with
    | done b => rfl
    | fail => rfl
    | step c k => exact ih _ _ _

theorem stage_lock {γ : List (Got G)} {e : Finset (Party G)} {κ : PrepResult G} (h : P.stage t γ = some (.inl (.lock e κ))) :
    e = t.parties ∪ t.receivers ∧ ∀ g, P.stage t (γ ++ [g]) = some (.inr κ) := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, γ⟩⟩
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  simp only [Plan.stage, List.cons_append] at h ⊢
  by_cases hn : t.receivers = ∅
  · simp only [if_pos hn] at h ⊢
    rcases γ with _ | ⟨g₃, γ⟩
    · simp [Plan.engineStage] at h
    simp only [Plan.engineStage, List.cons_append] at h ⊢
    by_cases hs : P.Squared t g₃.1
    · simp only [if_pos hs] at h ⊢
      rcases e' : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩
      · rw [e'] at h; simp at h
      · rw [e'] at h
        obtain ⟨⟨g₄, g₅, g₆, g₇, g₈, g₉, rfl, hok⟩, rfl, rfl⟩ := checkStage_lock h
        refine ⟨by simp [hn], fun g => ?_⟩
        rw [reach_append_inl e']
        simp only [List.cons_append, List.nil_append, checkStage_long, if_pos hok]
        simp
      · rw [e'] at h; simp at h
    · simp [if_neg hs] at h
  · simp only [if_neg hn] at h ⊢
    rcases γ with _ | ⟨g, γ⟩
    · simp only [if_true, Option.some.injEq, Sum.inl.injEq, Stage.lock.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp at h

theorem stage_done' {γ : List (Got G)} {κ : PrepResult G} (h : P.stage t γ = some (.inr κ)) :
    ∃ n echo, n < γ.length ∧ P.stage t (γ.take n) = some (.inl (.lock echo κ)) := by
  rcases γ with _ | ⟨g₁, _ | ⟨g₂, γ⟩⟩
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  by_cases hn : t.receivers = ∅
  · simp only [Plan.stage, if_pos hn] at h
    rcases γ with _ | ⟨g₃, γ⟩
    · simp [Plan.engineStage] at h
    simp only [Plan.engineStage] at h
    by_cases hs : P.Squared t g₃.1
    · simp only [if_pos hs] at h
      rcases e' : reach (P.program (signsOf g₃.1.sum) (candidateOf t g₃.1)) P.start (squares P g₃.1) γ with _ | ⟨⟨out, seen, γ'⟩⟩ | ⟨⟨c, cur, s⟩⟩
      · rw [e'] at h; simp at h
      · rw [e'] at h
        obtain ⟨g₄, g₅, g₆, g₇, g₈, g₉, γ₃, rfl, hne, hok, rfl⟩ := checkStage_inr h
        have hl := reach_length e'
        have h3 : γ₃.length ≠ 0 := by simpa using hne
        refine ⟨γ.length - (γ₃.length + 6) + 6 + 3, t.parties, by simp only [List.length_cons] at hl ⊢; omega, ?_⟩
        simp only [List.take_succ_cons, Plan.stage, if_pos hn, Plan.engineStage, if_pos hs]
        rw [reach_take_inl e' _ (by simp)]
        simp only [List.length_cons, Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero, checkStage_long, if_pos hok]
        simp
      · rw [e'] at h; simp at h
    · simp [if_neg hs] at h
  · simp only [Plan.stage, if_neg hn] at h
    rcases γ with _ | ⟨g, γ⟩
    · simp at h
    · simp only [reduceCtorEq, if_false, Option.some.injEq, Sum.inr.injEq] at h
      subst h
      refine ⟨2, t.parties ∪ t.receivers, by simp, ?_⟩
      simp [Plan.stage, if_neg hn]
end MoulinMajority.Adaptive
