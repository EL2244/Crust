import LowerBounds.Cheaters.Statement.Private
import LowerBounds.Cheaters.Proof.Links
/-! # Proofs on private answers and lost state -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

theorem answerOnALink_holds : AnswerOnALink := by
  intro ι St Msg Out P init n c i hci Answer hsend K
  refine ⟨by simp [cut, hci], fun s₀ t j a ha => ?_, fun J => ?_⟩
  · by_cases hj : j = c
    · simp [sent, cut, Code.omit, K, hj] at ha
    · exact hsend _ j a hj (by simpa [sent, cut, Code.omit, K, hj] using ha)
  · have heq : ∀ s₀, handed (cut P K (· = i)) s₀ n = handed (cut P K (· = c)) s₀ n := fun s₀ =>
      (cutSame_holds ι St Msg Out P K _ _ (fun a b h => Or.inl h.1) (fun a b h => Or.inr h.2) s₀ n).2
    simp only [names, heq]

theorem states_feign {ι St Msg Out : Type} (P : ι → Code ι St Msg Out) (i : ι) (wipe : St → St)
    (cue : (ι → Option Msg) → Prop) (s₀ : ι → St) (t : ℕ) :
    states (Function.update P i ((P i).feign wipe cue)) s₀ t = restarted P i wipe (fun _ => cue) s₀ t := by
  have send : ∀ j, (Function.update P i ((P i).feign wipe cue) j).send = (P j).send := fun j => by
    by_cases h : j = i
    · rw [h, Function.update_self]; rfl
    · rw [Function.update_of_ne h]
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    simp only [states, restarted, ih, send]
    by_cases h : k = i
    · subst h; simp [Code.feign]
    · simp [h]

theorem lostState_holds : LostState := by
  intro ι St Msg Out P init n i wipe J ε h cue
  refine le_trans (le_of_eq ?_) (h fun _ => cue)
  refine mean_congr _ fun s₀ _ => congrArg (fun u => J u (some i)) (funext fun k => ?_)
  rw [handed, states_feign]
  by_cases hk : k = i
  · rw [hk, Function.update_self]; rfl
  · rw [Function.update_of_ne hk]

end LowerBounds.Cheaters
