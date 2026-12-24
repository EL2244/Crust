-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.EngineSample
import Rust.MoulinMPC.Funs.RingInt192
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::long::params::OPENING_INTERVAL]
    Source: 'moulin/mpc/src/engine/long/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.params.OPENING_INTERVAL : Result engine.params.Interval := do
  let i ← ring.int192.I192.pow2 152#u32
  let i1 ← ring.int192.I192.mul_u64 i 9#u64
  let i2 ← ring.int192.I192.pow2 136#u32
  let i3 ← ring.int192.I192.mul_u64 i2 9#u64
  ok { size := i1, margin := i3 }

/-- [moulin_mpc::engine::long::params::SQUARES_BOUNDS]
    Source: 'moulin/mpc/src/engine/long/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.params.SQUARES_BOUNDS
  : Result (Array ring.int192.I192 3#usize) := do
  let i ← ring.int192.I192.pow2 133#u32
  let i1 ← ring.int192.I192.pow2 39#u32
  let i2 ← ring.int192.I192.mul_u64 i1 5#u64
  let i3 ← ring.int192.I192.pow2 42#u32
  let i4 ← ring.int192.I192.mul_u64 i3 3#u64
  ok (Array.make 3#usize [ i, i2, i4 ])

/-- [moulin_mpc::engine::long::params::PROJECTION_BITS]
    Source: 'moulin/mpc/src/engine/long/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.params.PROJECTION_BITS : Array Std.U32 3#usize :=
  Array.make 3#usize [ 68#u32, 22#u32, 23#u32 ]

/-- [moulin_mpc::engine::long::params::PRODUCT_MASK]
    Source: 'moulin/mpc/src/engine/long/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.params.PRODUCT_MASK : Result engine.params.Chain :=
  engine.sample.Chain.times 45#usize 2#u64

/-- [moulin_mpc::engine::long::params::OPENING_TAIL]
    Source: 'moulin/mpc/src/engine/long/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.params.OPENING_TAIL : Result engine.params.Chain :=
  engine.sample.Chain.times 51#usize 3#u64

/-- [moulin_mpc::engine::long::params::PROJECTION_MASKS]
    Source: 'moulin/mpc/src/engine/long/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.params.PROJECTION_MASKS
  : Result (Array engine.params.Chain 3#usize) := do
  let i ← ring.int192.I192.from_i64 187917426909946968#i64
  let c ← engine.sample.Chain.times 5#usize 3#u64
  let c1 ← engine.sample.Chain.plain 6#usize
  ok (Array.make 3#usize [ { draws := 22#usize, extra := i }, c, c1 ])

end moulin_mpc
