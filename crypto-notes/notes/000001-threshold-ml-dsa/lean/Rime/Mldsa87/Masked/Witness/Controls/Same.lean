import Rime.Mldsa87.Masked.Witness.Controls.Spec
import Rime.Mldsa87.Witness.Live.CtlSpec
import Shared.Games.Base.MeanRime
namespace Rime.Mldsa87.MaskedForm.Ctl
open Classical
theorem same : Same := fun ρ W g a => by
  funext r x s
  rcases s with ⟨o, _ | ⟨k, _ | c⟩⟩ <;> cases x <;> first | rfl | simp [M.stepWith, Masked.step, Switch.all]
theorem hosts : Hosts := fun G T C' => by funext x s; cases x <;> rfl
theorem sharp : Sharp := by
  rintro G T B ⟨C', -, tb, -, y, -, l, s, l₁, s₁, l₁', s₁', l₂, s₂, -, g₁, g₁', ⟨rfl, rfl⟩, g₂, n, sent, -, no⟩
  rw [hosts G T C'] at g₁' g₂
  cases g₁; cases g₁'
  obtain ⟨⟨x, r⟩, hx⟩ := List.exists_mem_of_ne_nil _ n
  have a := sent _ (List.mem_append_right _ hx); have b := (no _ _ g₂ rfl).1 _ hx
  cases x <;> first | exact a.elim | exact absurd (Eq.trans (Eq.symm a) b) (by decide)
variable {G : Setting} {T : Signer G}
theorem answerBy_eq (st : Step T) (C' : PieceSet G) : answerBy st C' = Mldsa87.Ctl.answerBy st C' := by funext x s; cases x <;> rfl
theorem sent_eq (b : Bool) : Sent (T := T) b = Mldsa87.Ctl.Sent b := by funext ⟨x, r⟩; cases x <;> rfl
theorem control_of_big {st : Step T} {lead : Lead} {B} (h : Mldsa87.Ctl.Control T st (lead matches .equal) B) : Control T st lead B := by
  obtain ⟨C', hC, tb, ht, y, hy, l, s, l₁, s₁, s₁', l₂, s₂, g, g₁, g₁', e, g₂, n, sent, b, no⟩ := h
  rw [← answerBy_eq] at g₁' g₂
  rw [← sent_eq] at sent
  simp only [← sent_eq] at no
  refine ⟨C', hC, tb, ht, y, hy, l, s, l₁, s₁, l₁, s₁', l₂, s₂, g, g₁, g₁', ?_, g₂, n, fun x hx => sent x ?_, b, no⟩
  · cases lead
    exacts [⟨e rfl, e rfl⟩, rfl]
  · simp only [List.mem_append] at hx ⊢; tauto
end Rime.Mldsa87.MaskedForm.Ctl
