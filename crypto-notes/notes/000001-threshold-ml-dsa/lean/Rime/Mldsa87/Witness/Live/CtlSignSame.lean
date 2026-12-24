import Rime.Mldsa87.Witness.Live.CtlSpec
import Shared.Games.Base.MeanRime
namespace Rime.Mldsa87.Ctl
open Classical
theorem same : Same := fun ρ W g a => by
  funext r x s
  rcases s with ⟨o, _ | ⟨k, _ | c⟩⟩ <;> cases x <;> first | rfl | (simp [stepWith, Stamped.step, Switch.all] <;> rfl)
theorem hosts : Hosts := fun G T C' => by funext x s; cases x <;> rfl
theorem sharp : Sharp := by
  rintro G T B ⟨C', -, tb, -, y, -, l, s, l₁, s₁, s₁', l₂, s₂, -, g₁, g₁', e, g₂, n, sent, -, no⟩
  rw [hosts G T C'] at g₁' g₂
  obtain rfl := e rfl
  cases g₁; cases g₁'
  obtain ⟨⟨x, r⟩, hx⟩ := List.exists_mem_of_ne_nil _ n
  have a := sent _ (List.mem_append_right _ hx); have b := (no _ _ g₂ rfl).1 _ hx
  cases x <;> first | exact a.elim | exact absurd (Eq.trans (Eq.symm a) b) (by decide)
end Rime.Mldsa87.Ctl
