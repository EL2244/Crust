import Refine.AllLive.Witness.Calls
import Refine.AllLive.Statement.Asked
import Refine.AllLive.Proof.Params
/-! # The input of the hash of a dealing, and an adversary that calls it -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Common

theorem framed : Framed := fun r hr r' hr' s s' ek ek' e => by
  rw [List.append_assoc, List.append_assoc] at e
  have k := List.append_inj (peel e).2 (rfl : (rowName r).length = (rowName r').length)
  obtain rfl := rowName_inj hr hr' k.1
  exact ⟨(peel e).1, rfl, heq_of_eq (each_inj k.2)⟩
theorem askerCounts : AskerCounts := fun Y => by
  refine ⟨fun _ => .ask (.inl (0, 0)) fun v => .ask (.inr (.inr (.deal fun _ => Aeneas.Std.alloc.vec.Vec.new _))) fun _ => .ret (bs v, [], []),
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ h => absurd h.1 (Nat.not_succ_le_zero 0),
    fun d => ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun d d' e => ?_⟩
  have := congrFun e fun _ => none
  injection this with _ k
  have := congrFun k Said.away
  injection this with k
  exact List.ofFn_injective (Prod.ext_iff.1 k).1
end AllLive.Tie.Witness
