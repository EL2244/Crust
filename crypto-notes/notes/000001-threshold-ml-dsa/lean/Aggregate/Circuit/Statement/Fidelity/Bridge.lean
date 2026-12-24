import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Circuit.Statement.Fidelity.Limbs
import Aggregate.Circuit.Statement.Fidelity.Placement
import Aggregate.Outer.Statement.KeyLists
/-! # The free parts and the numbers of a system's outer circuit

This module defines `Circuit`, the parts of a system's outer
circuit that it leaves free:
the length of a key table's commitment, the constants before it in the descriptor,
the programs in the places of the inner verifiers and of the fold,
the recording over `E4`
and its placement.
It also defines `dims`, the numbers that the recorder
takes for a system. The recorder runs on the machine words `Q`, and `emb` reads them in `E4`. -/

open Aggregate.Iop.Fidelity Aggregate.Iop.Placement Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Fields

namespace Aggregate.Iop.FidelityBridge

/-- The parts of a system's outer circuit that this module leaves free. `coms` is the number of words of a key table's
commitment, `pre` lists the constants that precede them in the descriptor, `verify j` is the program in the place of
the verifier of inner proof `j`, and `fold` is the program in the place of the fold of claims. `rows` is the recording
of the built circuit over `E4`, and `place` is the placement that gives its variables their addresses in the witness. -/
structure Circuit where
  coms : ℕ
  pre : List ℕ
  verify : ℕ → M Q Unit
  fold : M Q Unit
  rows : Recorded E4
  place : Placement

variable {Nw : ℕ} (F : Fixed Nw) (b : Cls) (Z : Circuit)

/-- The numbers that the recorder takes for system `b`, where `s` is the shape of `b`. They are the height `s.lc - s.ln`
of the tree of shards, the 2^`s.ln` / 64 words of a bitmap, the count of inner proofs, the length `Z.coms` of a
commitment, the offset `36 + 4 * nv b`, and the constants `Z.pre`. The offset is the first statement word after the
accumulator, which starts at word 32 and takes 4 (NV + 1) words (section 8 of specs/moraine-two-layer.md). -/
noncomputable def dims : Dims :=
  let s := (wide F).shape b
  ⟨s.lc - s.ln, 2 ^ s.ln / 64, (wide F).k b, Z.coms, 36 + 4 * nv b, Z.pre⟩

end Aggregate.Iop.FidelityBridge
