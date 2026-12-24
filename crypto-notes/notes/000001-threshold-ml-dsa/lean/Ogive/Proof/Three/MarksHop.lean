import Ogive.Proof.Three.MarksOnce
import Ogive.Proof.Three.OrderLevel
import Ogive.Proof.Three.TidyShapeStep
/-! # Further checks from an invariant of the books -/
noncomputable section
namespace Ogive.Three.Proof.MarksStep
open Classical Finset Function Common Three.Front OrderStep
variable {Γ : Setting} {v : Way}

theorem hop_next (td : Tidies) {l : ℕ} (one : 1 ≤ v.level) (J : Books Γ → Extra Γ → Prop) (first : J .start .start)
    (keep : ∀ a x₀ x r β e β' e', J β e → Tidy v β e → Once β e → Pre β e x → Next v a x₀ β e x r β' e' → e'.Fine → J β' e')
    (allow : ∀ x β e, J β e → Tidy v β e → Once β e → (Allowed β e v.level x ↔ Allowed β e l x)) (B : Caller Γ) :
    (vaultGame Γ v).chance B = (vaultGame Γ { v with level := l }).chance B := by
  refine hop_level (fun β e => e.Fine → Tidy v β e ∧ Once β e ∧ J β e) (fun _ => ⟨(td Γ v).1, Once.start, first⟩) (fun a x₀ x β e h => ?_)
    (fun x β e h f => allow x β e (h f).2.2 (h f).1 (h f).2.1) B
  by_cases f : e.Fine
  · obtain ⟨t, o, j⟩ := h f
    refine lv_mono (lv_and (((td Γ v).2 a x₀ x β e).2 one t) (lv_answer v a x₀ x β e)) fun y hy f' => ?_
    obtain ⟨-, ok, n⟩ := hy.2 f'
    exact ⟨hy.1 f', o.next t (ok.1 one) n f', keep _ _ _ _ _ _ _ _ j t o (ok.1 one) n f'⟩
  · rw [((td Γ v).2 a x₀ x β e).1 f]; exact h
end Ogive.Three.Proof.MarksStep
