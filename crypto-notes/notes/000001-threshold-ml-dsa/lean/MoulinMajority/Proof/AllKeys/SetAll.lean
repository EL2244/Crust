import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.AllKeys.SetCount
open Common.Hop
namespace MoulinMajority.AllKeys
open Moulin.Proof.Chain (eCell)
open MoulinMajority.AllKeys.SetMany in
theorem sets : Sets := fun C B v bounds => by
  have := Moulin.Proof.Chain.SetAt.near (m := C.opens) (ε := eCell) (new := false) (f := begins) (h := hostAll C) (l := closeAll)
    tools Ask.isOra (leftAll C) (34 * C.opens + 7) (by unfold eCell; positivity) (fun x s hx => ?_) (fun y hy => ?_)
    (host_counts C) (close_counts C) B v bounds
  · rw [AllKeys.SetMany.chance_eq C false tools, AllKeys.SetMany.chance_eq C (!false) tools] at this; exact this
  · cases x with
    | f y => exact ⟨y, id, rfl⟩
    | join => cases hx
    | use => cases hx
  · rw [begins, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simp only [leftAll]
    omega
end MoulinMajority.AllKeys
