-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.StayWalk`.
import MoulinMajority.Adaptive.Static.Proof.FlowBase
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
variable {G : Setup}

theorem Stop.walk_more {β : Type} (p : Program Affine β) : ∀ (n : Bool → ℕ) (seen : List OpenedRelation) (γ δ : List (Broadcast G))
    (b : β) (l : List OpenedRelation) (γ' : List (Broadcast G)), walk p n seen γ = some (b, l, γ') →
    walk p n seen (γ ++ δ) = some (b, l, γ' ++ δ) := by
  induction p with
  | done b =>
    intro n seen γ δ b' l γ' h
    simp only [walk, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | fail => intro n seen γ δ b l γ' h; cases γ <;> simp [walk] at h
  | step c k ih =>
    intro n seen γ δ b l γ' h
    cases γ with
    | nil => simp [walk] at h
    | cons r γ =>
      simp only [walk, List.cons_append] at h ⊢
      exact ih _ _ _ _ _ _ _ _ h
theorem Stop.trace_append {P : Plan} {d : Transcript G} (xs : List (Broadcast G)) {o : Outputs Affine} {l : List OpenedRelation}
    {γ : List (Broadcast G)} (h : P.trace d = some (o, l, γ)) :
    P.trace ⟨d.task, xs ++ d.past⟩ = some (o, l, γ ++ xs.reverse) := by
  unfold Plan.trace at h ⊢
  dsimp only at h ⊢
  split_ifs at h with h3
  have h3' : 3 ≤ (xs ++ d.past).length := by simp only [List.length_append]; omega
  rw [if_pos h3']
  have er : (⟨d.task, xs ++ d.past⟩ : Transcript G).reply 3 = d.reply 3 := by
    simp only [Transcript.reply, List.reverse_append]
    rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse]; omega)]
  have ed : (xs ++ d.past).reverse.drop 3 = d.past.reverse.drop 3 ++ xs.reverse := by
    rw [List.reverse_append, List.drop_append_of_le_length (by simp only [List.length_reverse]; omega)]
  rw [er, ed]
  exact Stop.walk_more _ _ _ _ _ _ _ _ h
theorem Stop.rid_append {d : Transcript G} (xs : List (Broadcast G)) (h : d.past ≠ []) :
    (⟨d.task, xs ++ d.past⟩ : Transcript G).sid = d.sid := by
  simp only [Transcript.sid, List.getLast?_append_of_ne_nil _ h]
end MoulinMajority.Adaptive
