import Aggregate.Circuit.Statement.Fidelity.BoolMeaning
import Aggregate.Circuit.Statement.Fidelity.OpeningMeaning
import Aggregate.Circuit.Statement.Fidelity.ParameterMeaning
/-! # Parts of the systems of the ring digest

This module defines parts of the systems of the ring digest (section 1 of specs/two-layer-variants.md):
the inner
proof's verifier as its list of steps (`steps`, `kind`),
the data that it hands on beside its claims (`Rest`),
the rows and caps that its opening gives (`opened`),
and the key of a system byte
as a digest (`names`). -/
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fields (K E4)

/-- The steps of the inner proof's verifier after its first message, for the size class `x`. `Top.innerSteps` builds them
from the top part `x.c.top true ⟨0, 0, 4⟩`, the row steps of the class's tables, one draw `drawE`, the steps
`BoolHalf.steps` for `x.c.n` and the opening's steps `Opening.steps`. No step reads the stack of tables, the bitmap or
the count s. -/
noncomputable def steps (x : Row) : List (Step K) :=
  Top.innerSteps limbs embAlg (x.c.top true ⟨0, 0, 4⟩)
    (Rows.machineSteps limbs embAlg (x.tabs.rm β ∅ 0)) [drawE limbs embAlg 1 first]
    (BoolHalf.steps limbs embAlg x.c.n) (Opening.steps limbs embAlg x.c.sched)

/-- The description of the inner proof's verifier for the size class `x`. It holds the size class `x.cls true`, the map
`Top.clearAt` from a pair of indices to the position of a digest word (or none), the steps `steps x` and the prefix
`x.c.descPre` of the shard's descriptor. -/
noncomputable def kind (x : Row) : Shown.Kind := ⟨x.cls true, Top.clearAt, steps x, x.c.descPre⟩

/-- The data that the inner proof's verifier hands on beside its claims, as a product of four parts. The first part, of
type `Top.Leaves Q (Opening.Out Q)`, is the verifier's output and includes the output of the opening. The others are a
value of type `Lc Q`, a list of such values, and a transcript state of type `Transcript.Tr Q`. -/
abbrev Rest : Type := Top.Leaves Q (Out Q) × Lc Q × List (Lc Q) × Transcript.Tr Q

/-- The rows that the opening of the inner proof opens, and the caps of its trees, read under the word assignment `σ`. The
first component reads each opening in `g.opened` with `Paths.Opn.read σ`. The second maps index 4 to the words of
`g.capA` and every other index to those of `g.capB`, each word read by `vk σ`. -/
noncomputable def opened (σ : ℕ → K) (g : Out Q) : List (Opening K) × (ℕ → List K) :=
  (g.opened.map (Opn.read σ), fun i => (if i = 4 then g.capA else g.capB).map (vk σ))

variable {Nw : ℕ} (F : KeyLists.Fixed Nw)

/-- The key that the fixed parts `F` give to system byte `b`, written as a digest. Word `i` of the digest is word `i` of
the key, read as an element of `K`. The number `b` is first reduced into the range of system bytes by `Fin.ofNat`. -/
noncomputable def names (b : ℕ) : Shown.sorts.Dig := fun i => word (F.key (Fin.ofNat _ b) i).val

end Aggregate.Iop.Fidelity.Pinned
