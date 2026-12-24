-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.EngineSample
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.RingMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::params::RANK]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.RANK : Std.Usize := 6#usize

/-- [moulin_mpc::engine::params::ESCROWED]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.ESCROWED : Result Std.Usize := do
  let i ← 2#usize * ring.N
  i / ring.ESCROW

/-- [moulin_mpc::engine::params::DIGITS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.DIGITS : Std.Usize := 8#usize

/-- [moulin_mpc::engine::params::LANES]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.LANES : Std.Usize := 3#usize

/-- [moulin_mpc::engine::params::LINKS_EACH]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.LINKS_EACH : Std.Usize := 4#usize

/-- [moulin_mpc::engine::params::LINKS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.LINKS : Result Std.Usize :=
  3#usize * engine.params.LINKS_EACH

/-- [moulin_mpc::engine::params::CLAIMS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.CLAIMS : Result Std.Usize := do
  let i ← engine.params.LANES * engine.params.DIGITS
  let i1 ← engine.params.LINKS
  i1 + i

/-- [moulin_mpc::engine::params::ROWS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.ROWS : Std.Usize := 256#usize

/-- [moulin_mpc::engine::params::YM]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.YM : Result Std.Usize := do
  let i ← 3#usize * engine.params.ROWS
  i / ring.BASE

/-- [moulin_mpc::engine::params::LOW]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.LOW : Result Std.Usize := do
  let i ← engine.params.YM
  let i1 ← engine.params.CLAIMS
  i + i1

/-- [moulin_mpc::engine::params::RESPONSE_BITS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.RESPONSE_BITS : Std.U32 := 14#u32

/-- [moulin_mpc::engine::params::MASK]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.MASK : Result engine.params.Chain :=
  engine.sample.Chain.plain 3#usize

/-- [moulin_mpc::engine::params::NOISE]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.NOISE : Result engine.params.Chain :=
  engine.sample.Chain.times 16#usize 3#u64

/-- [moulin_mpc::engine::params::LINK_MODULI]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.LINK_MODULI : Array ring.prime.Modulus 3#usize :=
  Array.make 3#usize [
    ring.prime.Modulus.Q1, ring.prime.Modulus.Q2, ring.prime.Modulus.Q3
    ]

/-- [moulin_mpc::engine::params::claim_modulus]:
    Source: 'moulin/mpc/src/engine/params.rs' -/
def _root_.moulin_mpc.engine.params.claim_modulus
  (c : Std.Usize) : Result ring.prime.Modulus := do
  let i ← engine.params.LINKS
  if c < i
  then
    let i1 ← c / engine.params.LINKS_EACH
    Array.index_usize engine.params.LINK_MODULI i1
  else ok ring.prime.Modulus.Q1

/-- [moulin_mpc::engine::params::times]:
    Source: 'moulin/mpc/src/engine/params.rs' -/
def _root_.moulin_mpc.engine.params.times
  (x : Std.U64) (k : Std.U32) : Result ring.int192.I192 := do
  let i ← ring.int192.I192.pow2 k
  ring.int192.I192.mul_u64 i x

/-- [moulin_mpc::engine::params::RESPONSE_BOUND]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.RESPONSE_BOUND : Result ring.int192.I192 :=
  engine.params.times 4600#u64 0#u32

/-- [moulin_mpc::engine::params::KEY_INTERVAL]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.KEY_INTERVAL : Result engine.params.Interval := do
  let i ← engine.params.times 3#u64 47#u32
  let i1 ← engine.params.times 17#u64 15#u32
  ok { size := i, margin := i1 }

/-- [moulin_mpc::engine::params::KEY_STEP_BOUND]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.KEY_STEP_BOUND : Result ring.int192.I192 :=
  engine.params.times 27#u64 38#u32

/-- [moulin_mpc::engine::params::THETA]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.THETA : Result ring.int192.I192 :=
  engine.params.times 1#u64 40#u32

/-- [moulin_mpc::engine::params::UPSILON]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.UPSILON : Result ring.int192.I192 :=
  engine.params.times 29#u64 54#u32

/-- [moulin_mpc::engine::params::KEY_RESPONSE_BOUND]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.KEY_RESPONSE_BOUND : Result ring.int192.I192 :=
  engine.params.times 27#u64 45#u32

/-- [moulin_mpc::engine::params::OPENING_BOUND]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.OPENING_BOUND : Result ring.int192.I192 :=
  engine.params.times 19#u64 151#u32

/-- [moulin_mpc::engine::params::RADIX]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.RADIX : Std.I64 := 45#i64

/-- [moulin_mpc::engine::params::KEY_MASK_CUT]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.KEY_MASK_CUT : Std.U32 := 47#u32

/-- [moulin_mpc::engine::params::KEY_MASK]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.KEY_MASK : Result engine.params.Chain :=
  engine.sample.Chain.times 15#usize 2#u64

/-- [moulin_mpc::engine::params::OPENING_INTERVAL]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.OPENING_INTERVAL : Result engine.params.Interval := do
  let i ← engine.params.times 9#u64 152#u32
  let i1 ← engine.params.times 15#u64 134#u32
  ok { size := i, margin := i1 }

/-- [moulin_mpc::engine::params::SQUARES_BOUNDS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.SQUARES_BOUNDS
  : Result (Array ring.int192.I192 3#usize) := do
  let i ← engine.params.times 17#u64 127#u32
  let i1 ← engine.params.times 5#u64 39#u32
  let i2 ← engine.params.times 3#u64 42#u32
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [moulin_mpc::engine::params::PROJECTION_BITS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.PROJECTION_BITS : Array Std.U32 3#usize :=
  Array.make 3#usize [ 67#u32, 22#u32, 23#u32 ]

/-- [moulin_mpc::engine::params::product_bits]:
    Source: 'moulin/mpc/src/engine/params.rs' -/
def _root_.moulin_mpc.engine.params.product_bits (parties1 : Std.Usize) : Result Std.U32 := do
  let i ← 15#usize * parties1
  let i1 ← core.num.Usize.ilog2 i
  let i2 ← 40#u32 + i1
  i2 + 1#u32

/-- [moulin_mpc::engine::params::KEY_CUT]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.engine.params.KEY_CUT : Std.U32 := 41#u32

/-- [moulin_mpc::engine::params::PRODUCT_MASK]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.PRODUCT_MASK : Result engine.params.Chain :=
  engine.sample.Chain.plain 45#usize

/-- [moulin_mpc::engine::params::KEY]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.KEY : Result engine.params.Chain :=
  engine.sample.Chain.times 13#usize 3#u64

/-- [moulin_mpc::engine::params::PROJECTION_MASKS]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.PROJECTION_MASKS
  : Result (Array engine.params.Chain 3#usize) := do
  let c ← engine.sample.Chain.times 21#usize 4#u64
  let c1 ← engine.sample.Chain.times 5#usize 3#u64
  let c2 ← engine.sample.Chain.plain 6#usize
  ok (Array.make 3#usize [ c, c1, c2 ])

/-- [moulin_mpc::engine::params::OPENING_TAIL]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.OPENING_TAIL : Result engine.params.Chain :=
  engine.sample.Chain.plain 51#usize

/-- [moulin_mpc::engine::params::{impl core::clone::Clone for moulin_mpc::engine::params::Chain}::clone]:
    Source: 'moulin/mpc/src/engine/params.rs' -/
def _root_.moulin_mpc.engine.params.Chain.Insts.CoreCloneClone.clone
  (self : engine.params.Chain) : Result engine.params.Chain := do
  ok self

/-- Trait implementation: [moulin_mpc::engine::params::{impl core::clone::Clone for moulin_mpc::engine::params::Chain}]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.params.Chain.Insts.CoreCloneClone : core.clone.Clone
  engine.params.Chain := {
  clone := engine.params.Chain.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::engine::params::{impl core::marker::Copy for moulin_mpc::engine::params::Chain}]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.params.Chain.Insts.CoreMarkerCopy : core.marker.Copy
  engine.params.Chain := {
  cloneInst := engine.params.Chain.Insts.CoreCloneClone
}

/-- [moulin_mpc::engine::params::WIDE]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.params.WIDE : Result engine.params.Chain :=
  engine.sample.Chain.plain 13#usize

/-- [moulin_mpc::engine::params::{impl core::clone::Clone for moulin_mpc::engine::params::Interval}::clone]:
    Source: 'moulin/mpc/src/engine/params.rs' -/
def _root_.moulin_mpc.engine.params.Interval.Insts.CoreCloneClone.clone
  (self : engine.params.Interval) : Result engine.params.Interval := do
  ok self

/-- Trait implementation: [moulin_mpc::engine::params::{impl core::clone::Clone for moulin_mpc::engine::params::Interval}]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.params.Interval.Insts.CoreCloneClone : core.clone.Clone
  engine.params.Interval := {
  clone := engine.params.Interval.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::engine::params::{impl core::marker::Copy for moulin_mpc::engine::params::Interval}]
    Source: 'moulin/mpc/src/engine/params.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.params.Interval.Insts.CoreMarkerCopy : core.marker.Copy
  engine.params.Interval := {
  cloneInst := engine.params.Interval.Insts.CoreCloneClone
}

end moulin_mpc
