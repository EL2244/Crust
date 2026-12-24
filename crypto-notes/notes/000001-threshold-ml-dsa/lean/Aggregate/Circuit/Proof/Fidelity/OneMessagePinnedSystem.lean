import Aggregate.Circuit.Statement.Fidelity.OneMessage
import Aggregate.Circuit.Statement.Fidelity.OneMessagePinned
import Aggregate.Circuit.Statement.Fidelity.StackMeaning

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessagePinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Fidelity.Tie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fidelity.Pinned (Rest opened)
open Aggregate.Iop.Fields (K E4)

noncomputable def made (nm : Shown.sorts.Dig) (y : All.Circuit) (x : Row) (L : Terms) : OneMessage.System Rest :=
  { pinned := ⟨nm, y.S.mu, y.S.m, y.cz, y.c.n, y.k, Stack.keyOf L,
      univ.filter fun k => ClaimFold.zOf y.S.mu y.S.m y.cz k = none⟩
    kind := kind x, levels := y.height, verify := All.verifyRing ops Q.limb y 0
    ran := fun X σ _ o => Top.runOf X embAlg σ (y.c.top false y.S) (opened σ) o.rest }

end Aggregate.Iop.Fidelity.OneMessagePinned
