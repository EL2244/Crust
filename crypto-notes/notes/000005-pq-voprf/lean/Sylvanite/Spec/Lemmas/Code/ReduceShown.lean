import Sylvanite.Spec.Cost.Shown
import Sylvanite.Spec.Lemmas.Code.ReduceLayer
/-! The values of `copied` on the empty list and of `Leak.Bound.words` on single events. -/
open ENNReal Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model _root_.Sylvanite.Comp Privacy Impl
open Leak (Shown pubs)

@[simp] theorem copied_nil : copied [] = 0 := rfl
@[simp] theorem words_op : Leak.Bound.words .op = 1 := rfl
@[simp] theorem words_call : Leak.Bound.words .call = 1 := rfl
@[simp] theorem words_ret : Leak.Bound.words .ret = 1 := rfl
@[simp] theorem words_arm (i) : Leak.Bound.words (.arm i) = 1 := rfl
@[simp] theorem words_see (i) : Leak.Bound.words (.see i) = 1 := rfl
@[simp] theorem words_alloc (i) : Leak.Bound.words (.alloc i) = 1 := rfl

end Sylvanite.Cost
