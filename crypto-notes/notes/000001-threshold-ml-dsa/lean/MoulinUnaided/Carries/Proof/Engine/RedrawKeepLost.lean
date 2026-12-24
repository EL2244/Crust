import Moulin.Proof.Engine.RedrawKeepLost
import MoulinUnaided.Carries.Proof.Engine.RunInvGrow
open Shared.Circuit
noncomputable section
namespace Moulin.Engine.Redraw.Keep
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {i : ℕ} {u u' : Secrets}

variable {β : Type} {w w' : World G} {μ : Mode F} {x : Move F}
theorem lost_movesC (hm : MovesC ρ s μ x w w') (hl : Lost ρ i u u' w) : Lost ρ i u u' w' := by
  rw [lost_iff] at hl ⊢
  obtain ⟨c, a, ha, h⟩ := hl
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  by_cases ht : x.Touches c
  swap
  · exact ⟨c, a, hm.other ht ha, h⟩
  cases hm with
  | stay => exact ⟨c, a, ha, h⟩
  | @reply _ c' a' e k r held off g w'' y ha' hw _ h4 hy =>
    cases ht
    cases ha.symm.trans ha'
    obtain ⟨e1, -, -, -⟩ := fourth_if h4
    obtain ⟨b, hb, hg⟩ := gone_after h hw w'' r off hy (w := w'') (by rw [e1]; exact lt)
    exact ⟨c, b, hb, hg⟩
  | @refuse _ c' a' r held off ha' _ =>
    cases ht
    cases ha.symm.trans ha'
    exact ⟨c, _, List.getElem?_set_self lt, gone_drop h⟩
  | @audit _ c' a' ha' _ =>
    cases ht
    cases ha.symm.trans ha'
    exact ⟨c, _, List.getElem?_set_self lt, gone_drop h⟩
  | start => cases ht
  | four => cases ht
  | pass => cases ht
end Moulin.Engine.Redraw.Keep
