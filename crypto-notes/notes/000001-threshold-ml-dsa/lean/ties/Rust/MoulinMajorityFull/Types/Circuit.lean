-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::circuit::Comparisons]
    Source: 'moulin/majority-full/src/circuit.rs' -/
structure circuit.Comparisons where
  lists : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire))

/-- [moulin_majority_full::circuit::Coin]
    Source: 'moulin/majority-full/src/circuit.rs' -/
structure circuit.Coin where
  numbers : Array program.Wires 12#usize
  noise : program.Wires
  candidates : Array program.Wires 2#usize
  pairs : alloc.vec.Vec program.Wires
  comparisons : circuit.Comparisons
  sets : Array (Array program.Wire 128#usize) 2#usize
  bounds : Std.Usize

/-- [moulin_majority_full::circuit::Block]
    Source: 'moulin/majority-full/src/circuit.rs' -/
structure circuit.Block where
  sg : program.Wires
  sums : Array program.Wires 3#usize
  product : program.Wires

/-- [moulin_majority_full::circuit::Signs]
    Source: 'moulin/majority-full/src/circuit.rs' -/
structure circuit.Signs where
  a : program.Wires
  inverses : program.Kept

end moulin_majority_full
