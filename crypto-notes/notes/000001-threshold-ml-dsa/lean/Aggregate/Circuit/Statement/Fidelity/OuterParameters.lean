import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Outer.Statement.KeyLists
/-! # The outer relation on the statement that the verifier builds

This module gives three definitions for the
outer relation of section 8 of
specs/moraine-two-layer.md, on the statement
that the aggregate verifier builds in step 8
of section 9. `inK` reads words as elements
of the field K, `dimsOf` gives the dimensions
of the circuit of a system, and `digestFor`
gives the message digest of an entry, under
the salt taken from the header. -/
open Aggregate.Iop.KeyLists

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter

/-- `inK l` reads each word of `l` as an element of the field K, through `word`. Bit i of the word becomes the coefficient
of X^i. -/
noncomputable def inK (l : List Word) : List K := l.map fun w => word w.val

variable {Nw : ℕ} (F : Fixed Nw) (com : Words Nw) (b : Cls) (nm : (KeyLists.each F).Names)

/-- The dimensions of the outer circuit for system `b`. From the shape and parameters of `b` it takes the height `s.lc -
s.ln` of the tree of shards, the `2 ^ s.ln / 64` words of a bitmap, the count of inner proofs, and the statement word
`36 + 4 * nv b` at which the first inner proof's part starts (section 8 of specs/moraine-two-layer.md). The length `coms` of a shard's
commitment and the constants `pre` that precede it in the descriptor are free arguments. -/
noncomputable def dimsOf (coms : ℕ) (pre : List ℕ) : Dims :=
  let s := (KeyLists.each F).shape b
  ⟨s.lc - s.ln, 2 ^ s.ln / 64, (KeyLists.each F).k b, coms, 36 + 4 * nv b, pre⟩

/-- The message digest of entry `c`, as a list of words. It applies `F.dig`, under the salt `saltOf com` taken from the
header `com`, to the code of the entry's message list (section 7 of specs/moraine-two-layer.md, and step 7 of the verification in
section 9). -/
noncomputable def digestFor (c : ℕ) : List Word := List.ofFn (F.dig (saltOf com) (MessageClaim.code (nm c).2))

end Aggregate.Iop.Fidelity
