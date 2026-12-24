import Sylvanite.Proof.Defs.Math.Ind.HolderLaws
import Sylvanite.Proof.Defs.Lemmas.Math.Ind.Tie
/-! The fields of `Held.forget`. -/
namespace Sylvanite.Ind.Holder
open Final Final.Model Final.Scheme Privacy Function
open Sylvanite.Comp hiding pure
variable {lim : ℕ}
section
variable {α κ : Type} (s : Held α κ)
@[simp] theorem forget_phase (c) : s.forget.phase c = (s.phase c).forget := rfl
@[simp] theorem forget_counted : s.forget.counted = s.counted := rfl
@[simp] theorem forget_pinned : s.forget.pinned = s.pinned := rfl
@[simp] theorem forget_keys (r) : s.forget.keys r = (s.keys r).map fun _ => () := rfl
@[simp] theorem forget_room (lim c) : s.forget.room lim c = s.room lim c := rfl
end

end Sylvanite.Ind.Holder
