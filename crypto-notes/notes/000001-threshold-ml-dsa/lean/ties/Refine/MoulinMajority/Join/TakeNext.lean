import Refine.MoulinMajority.Join.RulesEnds
noncomputable section
namespace Refine.Moulin
open Classical Shared.Games Moulin.Proof Common
variable {α : Type} (X : Tables)

theorem next_of_exec (p : Prog Query Query.Ans α) (l : Line) (a : α) (l' : Line) (_ : l.past = [])
    (h : exec X p l = (.ok a, l')) : next X p l = .done a l' := by
  unfold exec at h
  rcases e : next X p l with ⟨b, l₁⟩ | _ <;> rw [e] at h <;> cases h
  rfl
theorem ends_of_exec {p : Prog Query Query.Ans α} {l : Line} {a : α} {l' : Line} (hl : l.past = [])
    (h : exec X p l = (.ok a, l')) : Ends X p l a l' := ⟨h, next_of_exec X p l a l' hl h⟩
theorem ends_of_next {p : Prog Query Query.Ans α} {l : Line} {a : α} {l' : Line} (h : next X p l = .done a l') : Ends X p l a l' :=
  ⟨by unfold exec; rw [h], h⟩
end Refine.Moulin
