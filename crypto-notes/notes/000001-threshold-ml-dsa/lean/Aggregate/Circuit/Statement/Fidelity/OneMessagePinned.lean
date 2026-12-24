import Aggregate.Circuit.Statement.Fidelity.Pinned
/-! # The inner verifier of a size class, for one message

This module defines `kind`, the description of the inner verifier of a size class for one message. Its inner proofs have
the 2,928 digest words of the ring digest. The description holds the size class
with its constant words and its pad,
the map `Top.clearAt` to indices of digest words,
the verifier's steps
and the prefix of the descriptor. -/

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessagePinned

open Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter
open Aggregate.Iop.Fidelity.Shown (sorts)
open Aggregate.Iop.Fidelity.Pinned (steps Rest opened names)
open Aggregate.Iop.Fields (K E4)

/-- The description of the inner verifier for the size class of row `x`. Its first part is `x.cls false` with two fields
replaced: `before` is the key `x.c.vk`, the length word `x.said false + x.pad false + 2928`, the word 3 + 2^17 and the
words `par x.pins`, and `pad` is `x.pad false + 20`. Its other parts are the partial map `Top.clearAt` to indices of
digest words, the verifier's steps `steps x` and the descriptor prefix `x.c.descPre`. -/
noncomputable def kind (x : Row) : Shown.Kind :=
  ⟨{ x.cls false with
      before := x.c.vk ++ [x.said false + x.pad false + 2928] ++ (3 + 2 ^ 17) :: par x.pins
      pad := x.pad false + 20 }, Top.clearAt, steps x, x.c.descPre⟩

end Aggregate.Iop.Fidelity.OneMessagePinned
