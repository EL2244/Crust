-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRelay.Types
import Rust.SeedEngineRelay.Funs.Bundle
import Rust.SeedEngineRelay.Funs.Program
import Rust.SeedEngineRelay.Funs.RelayFirm
import Rust.SeedEngineRelay.Funs.RelaySealed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::relay::{seed_engine::relay::Sum}::new]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Sum.new
  (ring : program.Ring) (count : Std.Usize) : Result relay.Sum := do
  match ring with
  | program.Ring.Bit =>
    let i ← program.Ring.bytes program.Ring.Bit count
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    ok
      {
        bytes := v,
        values := (alloc.vec.Vec.new Std.U32),
        wide := (alloc.vec.Vec.new Std.U64)
      }
  | program.Ring.Residue =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := v,
        wide := (alloc.vec.Vec.new Std.U64)
      }
  | program.Ring.K =>
    let i ← program.Ring.bytes program.Ring.K count
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    ok
      {
        bytes := v,
        values := (alloc.vec.Vec.new Std.U32),
        wide := (alloc.vec.Vec.new Std.U64)
      }
  | program.Ring.F =>
    let i ← 11#usize * count
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := v,
        wide := (alloc.vec.Vec.new Std.U64)
      }
  | program.Ring.Z _ =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := (alloc.vec.Vec.new Std.U32),
        wide := v
      }
  | program.Ring.L _ =>
    let i ← 256#usize * count
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := (alloc.vec.Vec.new Std.U32),
        wide := v
      }
  | program.Ring.P =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := (alloc.vec.Vec.new Std.U32),
        wide := v
      }
  | program.Ring.Six =>
    let i ← 6#usize * count
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := (alloc.vec.Vec.new Std.U32),
        wide := v
      }
  | program.Ring.Short =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := v,
        wide := (alloc.vec.Vec.new Std.U64)
      }
  | program.Ring.P26 =>
    let i ← 26#usize * count
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := v,
        wide := (alloc.vec.Vec.new Std.U64)
      }
  | program.Ring.Large =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := (alloc.vec.Vec.new Std.U32),
        wide := v
      }
  | program.Ring.Large6 =>
    let i ← 6#usize * count
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    ok
      {
        bytes := (alloc.vec.Vec.new Std.U8),
        values := (alloc.vec.Vec.new Std.U32),
        wide := v
      }

/-- [seed_engine::relay::add_large]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_large_loop.body
  (values : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize values i
    let i3 ← large.add i1 i2
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_large]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_large_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (values : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => relay.add_large_loop.body values iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_large]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_large
  (sum : Slice Std.U64) (values : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len values
  relay.add_large_loop { start := 0#usize, «end» := i } sum values

/-- [seed_engine::relay::add_primes]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_primes_loop.body
  (values : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize values i
    let i3 ← prime.add i1 i2
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_primes]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_primes_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (values : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => relay.add_primes_loop.body values iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_primes]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_primes
  (sum : Slice Std.U64) (values : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len values
  relay.add_primes_loop { start := 0#usize, «end» := i } sum values

/-- [seed_engine::relay::add_short]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_short_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize values i
    let i3 ← fp.add i1 i2
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_short]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_short_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => relay.add_short_loop.body values iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_short]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_short
  (sum : Slice Std.U32) (values : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len values
  relay.add_short_loop { start := 0#usize, «end» := i } sum values

/-- [seed_engine::relay::add_numbers]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_numbers_loop.body
  (values : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize values i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_numbers]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_numbers_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U64)
  (values : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sum1) => relay.add_numbers_loop.body values iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_numbers]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_numbers
  (sum : Slice Std.U64) (values : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len values
  relay.add_numbers_loop { start := 0#usize, «end» := i } sum values

/-- [seed_engine::relay::add_residues]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_residues_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize values i
    let i3 ← mldsa.ring.add i1 i2
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_residues]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_residues_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => relay.add_residues_loop.body values iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_residues]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_residues
  (sum : Slice Std.U32) (values : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len values
  relay.add_residues_loop { start := 0#usize, «end» := i } sum values

/-- [seed_engine::relay::add_bytes]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_bytes_loop.body
  (part : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize part i
    let i2 ← Slice.index_usize sum i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_bytes]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U8)
  (part : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sum1) => relay.add_bytes_loop.body part iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_bytes]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_bytes
  (sum : Slice Std.U8) (part : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len part
  relay.add_bytes_loop { start := 0#usize, «end» := i } sum part

/-- [seed_engine::relay::add_bits]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_bits
  (sum : Slice Std.U8) (count : Std.Usize) (part : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U8))
  := do
  let b ← core.num.Usize.is_multiple_of count 8#usize
  if b
  then let sum1 ← relay.add_bytes sum part
       ok (core.result.Result.Ok (), sum1)
  else
    let i ← count / 8#usize
    let i1 ← Slice.index_usize part i
    let i2 ← count % 8#usize
    let i3 ← i1 >>> i2
    if i3 != 0#u8
    then ok (core.result.Result.Err Abort.Malformed, sum)
    else
      let sum1 ← relay.add_bytes sum part
      ok (core.result.Result.Ok (), sum1)

/-- [seed_engine::relay::{seed_engine::relay::Sum}::add]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Sum.add
  (self : relay.Sum) (ring : program.Ring) (count : Std.Usize)
  (part : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × relay.Sum)
  := do
  match ring with
  | program.Ring.Bit =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.bytes)
    let (r, s1) ← relay.add_bits s count part
    let v := deref_mut_back s1
    ok (r, { self with bytes := v })
  | program.Ring.Residue =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.values)
    let r ← wire.take_ring part false count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_residues s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with values := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      let v := deref_mut_back s
      ok (r1, { self with values := v })
  | program.Ring.K =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.bytes)
    let s1 ← relay.add_bytes s part
    let v := deref_mut_back s1
    ok (core.result.Result.Ok (), { self with bytes := v })
  | program.Ring.F =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.values)
    let r ← wire.take_ring part true count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_residues s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with values := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      let v := deref_mut_back s
      ok (r1, { self with values := v })
  | program.Ring.Z n =>
    let i := alloc.vec.Vec.len self.wide
    let r ← wire.take_wide part i n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.wide)
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_numbers s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with wide := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  | program.Ring.L n =>
    let i := alloc.vec.Vec.len self.wide
    let r ← wire.take_wide part i n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.wide)
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_numbers s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with wide := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  | program.Ring.P =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.wide)
    let r ← prime.take_ring part false count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_primes s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with wide := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      let v := deref_mut_back s
      ok (r1, { self with wide := v })
  | program.Ring.Six =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.wide)
    let r ← prime.take_ring part true count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_primes s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with wide := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      let v := deref_mut_back s
      ok (r1, { self with wide := v })
  | program.Ring.Short =>
    let i := alloc.vec.Vec.len self.values
    let r ← fp.take part i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.values)
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_short s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with values := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  | program.Ring.P26 =>
    let i := alloc.vec.Vec.len self.values
    let r ← fp.take part i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.values)
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_short s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with values := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  | program.Ring.Large =>
    let i := alloc.vec.Vec.len self.wide
    let r ← large.take part i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.wide)
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_large s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with wide := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  | program.Ring.Large6 =>
    let i := alloc.vec.Vec.len self.wide
    let r ← large.take part i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.wide)
      let s1 := alloc.vec.Vec.deref val
      let s2 ← relay.add_large s s1
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (), { self with wide := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [seed_engine::relay::{seed_engine::relay::Sum}::encode]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Sum.encode
  (self : relay.Sum) (ring : program.Ring) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match ring with
  | program.Ring.Bit => ok self.bytes
  | program.Ring.Residue =>
    let s := alloc.vec.Vec.deref self.values
    wire.put_ring (alloc.vec.Vec.new Std.U8) s false
  | program.Ring.K => ok self.bytes
  | program.Ring.F =>
    let s := alloc.vec.Vec.deref self.values
    wire.put_ring (alloc.vec.Vec.new Std.U8) s true
  | program.Ring.Z n =>
    let s := alloc.vec.Vec.deref self.wide
    wire.put_wide (alloc.vec.Vec.new Std.U8) s n
  | program.Ring.L n =>
    let s := alloc.vec.Vec.deref self.wide
    wire.put_wide (alloc.vec.Vec.new Std.U8) s n
  | program.Ring.P =>
    let s := alloc.vec.Vec.deref self.wide
    prime.put_ring (alloc.vec.Vec.new Std.U8) s false
  | program.Ring.Six =>
    let s := alloc.vec.Vec.deref self.wide
    prime.put_ring (alloc.vec.Vec.new Std.U8) s true
  | program.Ring.Short =>
    let s := alloc.vec.Vec.deref self.values
    wire.put_values (alloc.vec.Vec.new Std.U8) s 10#usize
  | program.Ring.P26 =>
    let s := alloc.vec.Vec.deref self.values
    wire.put_values (alloc.vec.Vec.new Std.U8) s 10#usize
  | program.Ring.Large =>
    let s := alloc.vec.Vec.deref self.wide
    wire.put_wide (alloc.vec.Vec.new Std.U8) s 49#usize
  | program.Ring.Large6 =>
    let s := alloc.vec.Vec.deref self.wide
    wire.put_wide (alloc.vec.Vec.new Std.U8) s 49#usize

/-- [seed_engine::relay::add_cells]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.add_cells_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values i
    let i2 ← Slice.index_usize sum i
    let i3 ← i2 + i1
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [seed_engine::relay::add_cells]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.add_cells_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (values : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => relay.add_cells_loop.body values iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::add_cells]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.add_cells
  (sum : Slice Std.U32) (voids : Slice Std.U64) («at» : Std.Usize)
  (cut : program.Cut) (part : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U32) × (Slice Std.U64))
  := do
  let i := Slice.len sum
  let groups ← i / cut.group
  let skip ← wire.bytes groups 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) part { «end» := skip }
  let r ← wire.take_bits s groups
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := skip }
    let i1 := Slice.len sum
    let r1 ← wire.take_values s1 i1 cut.bits
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 := alloc.vec.Vec.deref val
      let voids1 ← wire.copy_bits voids «at» s2 0#usize groups
      let i2 := Slice.len sum
      let sum1 ←
        relay.add_cells_loop { start := 0#usize, «end» := i2 } sum val1
      ok (core.result.Result.Ok (), sum1, voids1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, sum, voids)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, sum, voids)

/-- [seed_engine::relay::all_cells]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.all_cells_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.U32)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (groups : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U32) (voids : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U64)) (core.result.Result ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U64)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (sum, voids)))
  | some s =>
    let (j, _) ← Slice.index_usize parts s
    let (_, «at») ← Slice.index_usize parts s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut voids)
    let i4 ← s * groups
    let v ← Slice.index_usize messages j
    let i5 ← «at» + len
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i5 }
    let (r, s4, s5) ←
      relay.add_cells s1 s2 i4
        { group := i, bits := i1, kept := i2, offset := i3 } s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let voids1 := deref_mut_back1 s5
      let sum1 := deref_mut_back s4
      ok (cont (iter1, sum1, voids1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U64))
          (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [seed_engine::relay::all_cells]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.all_cells_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.U32) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (groups : Std.Usize)
  (len : Std.Usize) (sum : alloc.vec.Vec Std.U32)
  (voids : alloc.vec.Vec Std.U64) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U64)) Abort)
  := do
  loop
    (fun (iter1, sum1, voids1) => relay.all_cells_loop.body i i1 i2 i3 messages
      parts groups len iter1 sum1 voids1)
    (iter, sum, voids)

/-- [seed_engine::relay::all_cells]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.all_cells
  (step : program.Step) (cut : program.Cut)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) :
  Result (core.result.Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U64)) Abort)
  := do
  let groups ← step.count / cut.group
  let len ← program.Step.sent step
  let i ← cut.bits - cut.kept
  let i1 ← 1#u32 <<< i
  let i2 ← i1 >>> 1#i32
  let i3 ← cut.offset + i2
  let sum ← alloc.vec.from_elem core.clone.CloneU32 i3 step.count
  let i4 := Slice.len parts
  let i5 ← groups * i4
  let i6 ← core.num.Usize.div_ceil i5 64#usize
  let voids ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
  let i7 := Slice.len parts
  relay.all_cells_loop { start := 0#usize, «end» := i7 } cut.group cut.bits
    cut.kept cut.offset messages parts groups len sum voids

/-- [seed_engine::relay::round_cells]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.round_cells_loop.body
  (cut : program.Cut) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← cut.bits - cut.kept
    let i3 ← i1 >>> i2
    let i4 ← 1#u32 <<< cut.kept
    let i5 ← i4 - 1#u32
    let i6 ← lift (i3 &&& i5)
    let s ← Slice.update sum i i6
    ok (cont (iter1, s))

/-- [seed_engine::relay::round_cells]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.round_cells_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (cut : program.Cut) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => relay.round_cells_loop.body cut iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::round_cells]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.round_cells
  (sum : Slice Std.U32) (cut : program.Cut) : Result (Slice Std.U32) := do
  let i := Slice.len sum
  relay.round_cells_loop { start := 0#usize, «end» := i } sum cut

/-- [seed_engine::relay::pass_lists]: loop body 1:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.pass_lists_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (j : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some v =>
    if v != j
    then
      let (v1, index_mut_back) ← Slice.index_mut_usize replies v
      let v2 ← Slice.index_usize messages j
      let i ← «at» + len
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v2 { start := «at», «end» := i }
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let s1 := index_mut_back v3
      ok (cont (iter1, s1))
    else ok (cont (iter1, replies))

/-- [seed_engine::relay::pass_lists]: loop 1:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.pass_lists_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize) («at» : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => relay.pass_lists_loop0_loop0.body messages len j
      «at» iter1 replies1)
    (iter, replies)

/-- [seed_engine::relay::pass_lists]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.pass_lists_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (chain : mldsa.keccak.Xof)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof ×
    (Slice (alloc.vec.Vec Std.U8))) (mldsa.keccak.Xof × (Slice (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (chain, replies))
  | some s =>
    let (j, _) ← Slice.index_usize parts s
    let (_, «at») ← Slice.index_usize parts s
    let v ← Slice.index_usize messages j
    let i ← «at» + len
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i }
    let chain1 ← mldsa.keccak.Xof.absorb chain s1
    let i1 := Slice.len replies
    let replies1 ←
      relay.pass_lists_loop0_loop0 { start := 0#usize, «end» := i1 } messages
        len replies j «at»
    ok (cont (iter1, chain1, replies1))

/-- [seed_engine::relay::pass_lists]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.pass_lists_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (len : Std.Usize)
  (chain : mldsa.keccak.Xof) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (mldsa.keccak.Xof × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, chain1, replies1) => relay.pass_lists_loop0.body messages
      parts len iter1 chain1 replies1)
    (iter, chain, replies)

/-- [seed_engine::relay::pass_lists]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.pass_lists
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (len : Std.Usize)
  (chain : mldsa.keccak.Xof) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (mldsa.keccak.Xof × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len parts
  relay.pass_lists_loop0 { start := 0#usize, «end» := i } messages parts len
    chain replies

/-- [seed_engine::relay::summed]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.summed_loop.body
  (step : program.Step) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : relay.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Sum)
    (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let v ← relay.Sum.encode sum step.ring
    ok (done (core.result.Result.Ok v))
  | some s =>
    let (j, _) ← Slice.index_usize parts s
    let (_, «at») ← Slice.index_usize parts s
    let v ← Slice.index_usize messages j
    let i ← «at» + len
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i }
    let (r, sum1) ← relay.Sum.add sum step.ring step.count s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, sum1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [seed_engine::relay::summed]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.summed_loop
  (step : program.Step) (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (len : Std.Usize) (sum : relay.Sum) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, sum1) => relay.summed_loop.body step messages parts len iter1
      sum1)
    (iter, sum)

/-- [seed_engine::relay::summed]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.summed
  (step : program.Step) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let len ← program.Step.sent step
  let sum ← relay.Sum.new step.ring step.count
  let i := Slice.len parts
  relay.summed_loop step { start := 0#usize, «end» := i } messages parts len
    sum

/-- [seed_engine::relay::parts]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.parts_loop.body
  (step : program.Step) (targets : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize))) ((alloc.vec.Vec (Std.Usize ×
    Std.Usize)) × (Slice Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some j =>
    let i ← Slice.index_usize targets j
    let i1 ← step.senders >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let i3 ← Slice.index_usize «at» j
      let out1 ← alloc.vec.Vec.push out (j, i3)
      let i4 ← program.Step.sent step
      let i5 ← Slice.index_usize «at» j
      let i6 ← i5 + i4
      let s ← Slice.update «at» j i6
      ok (cont (iter1, s, out1))
    else ok (cont (iter1, «at», out))

/-- [seed_engine::relay::parts]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.parts_loop
  (iter : core.ops.range.Range Std.Usize) (step : program.Step)
  (targets : Slice Std.Usize) («at» : Slice Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Slice Std.Usize))
  := do
  loop
    (fun (iter1, at1, out1) => relay.parts_loop.body step targets iter1 at1
      out1)
    (iter, «at», out)

/-- [seed_engine::relay::parts]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.parts
  (step : program.Step) (targets : Slice Std.Usize) («at» : Slice Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Slice Std.Usize))
  := do
  let i := Slice.len targets
  relay.parts_loop { start := 0#usize, «end» := i } step targets «at»
    (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [seed_engine::relay::keep]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.keep
  (publics : Slice store.Data) (p : Option program.Public) (data : store.Data)
  :
  Result (Slice store.Data)
  := do
  match p with
  | none => ok publics
  | some p1 =>
    let (d, index_mut_back) ← Slice.index_mut_usize publics p1
    let publics1 := index_mut_back d
    Slice.update publics1 p1 data

/-- [seed_engine::relay::cut_reply]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.cut_reply
  (step : program.Step) (cut : program.Cut)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (round : relay.Round)
  (publics : Slice store.Data) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × relay.Round ×
    (Slice store.Data))
  := do
  let r ← relay.all_cells step cut messages parts
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (values, voids) := val
    let i ← step.count / cut.group
    let len ← wire.bytes i 1#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
    let s1 ← relay.round_cells s cut
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut round.replies)
    let (x, s3) ← relay.pass_lists messages parts len round.chain s2
    let values1 := deref_mut_back s1
    let s4 := alloc.vec.Vec.deref values1
    let bytes ← wire.put_values (alloc.vec.Vec.new Std.U8) s4 cut.kept
    let publics1 ← relay.keep publics step.voids (store.Data.Words voids)
    let publics2 ←
      relay.keep publics1 step.public (store.Data.Residues values1)
    let v := deref_mut_back1 s3
    ok (core.result.Result.Ok bytes, { round with chain := x, replies := v },
      publics2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, round, publics)

/-- [seed_engine::relay::opened_or_summed]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.opened_or_summed
  (step : program.Step) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (opened : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (alloc.vec.Vec
    Std.U8))
  := do
  let b := core.option.Option.is_some step.packed
  if b
  then
    let (v, opened1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) opened
    ok (core.result.Result.Ok v, opened1)
  else let r ← relay.summed step messages parts
       ok (r, opened)

/-- [seed_engine::relay::whole_reply]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.whole_reply
  (step : program.Step) (messages : Slice (alloc.vec.Vec Std.U8))
  (parts : Slice (Std.Usize × Std.Usize)) (opened : alloc.vec.Vec Std.U8)
  (publics : Slice store.Data) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (alloc.vec.Vec
    Std.U8) × (Slice store.Data))
  := do
  let (r, opened1) ← relay.opened_or_summed step messages parts opened
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b := core.option.Option.is_none step.mask
    if b
    then
      let s := alloc.vec.Vec.deref val
      let r1 ← store.Data.decode step.ring step.count s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let publics1 ← relay.keep publics step.public val1
        ok (core.result.Result.Ok val, opened1, publics1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, opened1, publics)
    else ok (core.result.Result.Ok val, opened1, publics)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, opened1, publics)

/-- [seed_engine::relay::pass_sum]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.pass_sum_loop.body
  (step : program.Step) (targets : Slice Std.Usize) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some v =>
    let i ← Slice.index_usize targets v
    let i1 ← program.Step.replied step i
    if i1 > 0#usize
    then
      let (v1, index_mut_back) ← Slice.index_mut_usize replies v
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 reply
      let s := index_mut_back v2
      ok (cont (iter1, s))
    else ok (cont (iter1, replies))

/-- [seed_engine::relay::pass_sum]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.pass_sum_loop
  (iter : core.ops.range.Range Std.Usize) (step : program.Step)
  (targets : Slice Std.Usize) (reply : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => relay.pass_sum_loop.body step targets reply iter1
      replies1)
    (iter, replies)

/-- [seed_engine::relay::pass_sum]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.pass_sum
  (step : program.Step) (targets : Slice Std.Usize) (reply : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len targets
  relay.pass_sum_loop { start := 0#usize, «end» := i } step targets reply
    replies

/-- [seed_engine::relay::{seed_engine::relay::Relay}::new]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (publics : alloc.vec.Vec store.Data)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done publics)
  | some _ =>
    let publics1 ← alloc.vec.Vec.push publics store.Data.None
    ok (cont (iter1, publics1))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::new]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.new_loop
  (iter : core.ops.range.Range Std.Usize) (publics : alloc.vec.Vec store.Data)
  :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, publics1) => relay.Relay.new_loop.body iter1 publics1)
    (iter, publics)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::new]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.new
  (plan : program.Plan) (rid : Array Std.U8 64#usize) :
  Result relay.Relay
  := do
  let i := alloc.vec.Vec.len plan.publics
  let publics := alloc.vec.Vec.with_capacity store.Data i
  let i1 := alloc.vec.Vec.len plan.publics
  let publics1 ← relay.Relay.new_loop { start := 0#usize, «end» := i1 } publics
  let v ← program.Plan.targets plan
  let d ← relay.firm.Desk.Insts.CoreDefaultDefault.default
  ok
    {
      plan,
      targets := v,
      g := rid,
      next := 0#usize,
      publics := publics1,
      desk := d,
      bare := false
    }

/-- [seed_engine::relay::{seed_engine::relay::Relay}::open]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.open
  (plan : program.Plan) (name1 : Array Std.U8 64#usize) :
  Result relay.Relay
  := do
  let out ← relay.Relay.new plan name1
  ok { out with next := 1#usize }

/-- [seed_engine::relay::{seed_engine::relay::Relay}::grow]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.grow_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let v1 ← alloc.vec.Vec.push v store.Data.None
    ok (cont (iter1, v1))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::grow]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.grow_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, v1) => relay.Relay.grow_loop.body iter1 v1)
    (iter, v)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::grow]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.grow
  (self : relay.Relay) (plan : program.Plan) :
  Result ((core.result.Result Unit Abort) × relay.Relay)
  := do
  if self.next = 0#usize
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let i ← program.Plan.impl.rounds self.plan
    let i1 ← i + 1#usize
    if self.next > i1
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let i2 ← self.next - 1#usize
      let b ← program.runs.Plan.extends plan self.plan i2
      if b
      then
        let i3 := alloc.vec.Vec.len self.publics
        let i4 := alloc.vec.Vec.len plan.publics
        let v ← relay.Relay.grow_loop { start := i3, «end» := i4 } self.publics
        ok (core.result.Result.Ok (), { self with plan, publics := v })
      else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::relay::toward_ring]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.toward_ring_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (ring : program.Ring) (v : Std.Usize) (each : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : relay.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Sum)
    (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let v1 ← relay.Sum.encode sum ring
    ok (done (core.result.Result.Ok v1))
  | some s =>
    let j ← Slice.index_usize senders s
    if j != v
    then
      let i ← lift (UScalar.cast_fromBool .Usize (j < v))
      let i1 ← v - i
      let i2 ← each * i1
      let «at» ← i2 + «from»
      let v1 ← Slice.index_usize messages j
      let i3 ← «at» + len
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := «at», «end» := i3 }
      let (r, sum1) ← relay.Sum.add sum ring 1#usize s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, sum1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (done r1)
    else ok (cont (iter1, sum))

/-- [seed_engine::relay::toward_ring]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.toward_ring_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (ring : program.Ring) (v : Std.Usize) (each : Std.Usize) («from» : Std.Usize)
  (sum : relay.Sum) (len : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, sum1) => relay.toward_ring_loop.body messages senders ring v
      each «from» len iter1 sum1)
    (iter, sum)

/-- [seed_engine::relay::toward_ring]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.toward_ring
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (ring : program.Ring) (v : Std.Usize) (each : Std.Usize) («from» : Std.Usize)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let sum ← relay.Sum.new ring 1#usize
  let len ← program.Ring.bytes ring 1#usize
  let i := Slice.len senders
  relay.toward_ring_loop { start := 0#usize, «end» := i } messages senders ring
    v each «from» sum len

/-- [seed_engine::relay::toward_one]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.toward_one_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (rings : Slice program.Ring) (v : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let r ← Slice.index_usize rings i
    let i1 := alloc.vec.Vec.len out
    let r1 ← relay.toward_ring messages senders r v each i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r2)

/-- [seed_engine::relay::toward_one]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.toward_one_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (rings : Slice program.Ring) (v : Std.Usize) (each : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, out1) => relay.toward_one_loop.body messages senders rings v
      each iter1 out1)
    (iter, out)

/-- [seed_engine::relay::toward_one]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.toward_one
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (rings : Slice program.Ring) (v : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let each ← program.Ring.elements rings
  let out := alloc.vec.Vec.with_capacity Std.U8 each
  let i := Slice.len rings
  relay.toward_one_loop { start := 0#usize, «end» := i } messages senders rings
    v each out

/-- [seed_engine::relay::toward_all]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.toward_all_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), out))
  | some v =>
    let r ← relay.toward_one messages senders rings v
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (v1, index_mut_back) ← Slice.index_mut_usize out v
      let s := alloc.vec.Vec.deref val
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let s1 := index_mut_back v2
      ok (cont (iter1, s1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, out))

/-- [seed_engine::relay::toward_all]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.toward_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (rings : Slice program.Ring) (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => relay.toward_all_loop.body messages senders rings
      iter1 out1)
    (iter, out)

/-- [seed_engine::relay::toward_all]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.toward_all
  (messages : Slice (alloc.vec.Vec Std.U8)) (senders : Slice Std.Usize)
  (rings : Slice program.Ring) (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len out
  relay.toward_all_loop { start := 0#usize, «end» := i } messages senders rings
    out

/-- [seed_engine::relay::{seed_engine::relay::Relay}::reply]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.reply
  (self : relay.Relay) (i : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (round : relay.Round) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × relay.Relay ×
    relay.Round)
  := do
  let i1 ← self.next - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds i1
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps i2
  let s := alloc.vec.Vec.deref self.targets
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut round.at)
  let (parts, s2) ← relay.parts step s s1
  match step.kind with
  | program.Kind.Input _ =>
    let s3 := alloc.vec.Vec.deref parts
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) round.opened i
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, v2, s5) ← relay.whole_reply step messages s3 v1 s4
    let v3 := deref_mut_back1 s5
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v2
    ok (r, { self with publics := v3 },
      { round with «at» := v4, opened := v5 })
  | program.Kind.Note _ =>
    let s3 := alloc.vec.Vec.deref parts
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) round.opened i
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, v2, s5) ← relay.whole_reply step messages s3 v1 s4
    let v3 := deref_mut_back1 s5
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v2
    ok (r, { self with publics := v3 },
      { round with «at» := v4, opened := v5 })
  | program.Kind.Kept =>
    let s3 := alloc.vec.Vec.deref parts
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) round.opened i
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, v2, s5) ← relay.whole_reply step messages s3 v1 s4
    let v3 := deref_mut_back1 s5
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v2
    ok (r, { self with publics := v3 },
      { round with «at» := v4, opened := v5 })
  | program.Kind.Open =>
    let s3 := alloc.vec.Vec.deref parts
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) round.opened i
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, v2, s5) ← relay.whole_reply step messages s3 v1 s4
    let v3 := deref_mut_back1 s5
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v2
    ok (r, { self with publics := v3 },
      { round with «at» := v4, opened := v5 })
  | program.Kind.Loose _ =>
    let s3 := alloc.vec.Vec.deref parts
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) round.opened i
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, v2, s5) ← relay.whole_reply step messages s3 v1 s4
    let v3 := deref_mut_back1 s5
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v2
    ok (r, { self with publics := v3 },
      { round with «at» := v4, opened := v5 })
  | program.Kind.Sum =>
    let s3 := alloc.vec.Vec.deref parts
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) round.opened i
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, v2, s5) ← relay.whole_reply step messages s3 v1 s4
    let v3 := deref_mut_back1 s5
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v2
    ok (r, { self with publics := v3 },
      { round with «at» := v4, opened := v5 })
  | program.Kind.Cut cut =>
    let s3 := alloc.vec.Vec.deref parts
    let v1 := deref_mut_back s2
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let (r, round1, s5) ←
      relay.cut_reply step cut messages s3 { round with «at» := v1 } s4
    let v2 := deref_mut_back1 s5
    ok (r, { self with publics := v2 }, round1)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::place]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.place
  (self : relay.Relay) (i : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (round : relay.Round) :
  Result ((core.result.Result Unit Abort) × relay.Relay × relay.Round)
  := do
  let (r, self1, round1) ← relay.Relay.reply self i messages round
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← self1.next - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self1.plan.rounds i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self1.plan.steps i2
    let (round2, k1) ←
      if step.unseen != 0#u32
      then
        do
        let (x, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            mldsa.keccak.Xof) round1.parts step.part
        let s := alloc.vec.Vec.deref val
        let x1 ← mldsa.keccak.Xof.absorb x s
        let v1 := index_mut_back x1
        ok ({ round1 with parts := v1 }, step.kind)
      else
        do
        let (k2, b) ←
          match step.kind with
          | program.Kind.Input _ => ok (step.kind, false)
          | program.Kind.Note _ => ok (step.kind, false)
          | program.Kind.Kept => ok (program.Kind.Kept, false)
          | program.Kind.Open => ok (program.Kind.Open, false)
          | program.Kind.Loose _ => ok (step.kind, true)
          | program.Kind.Sum => ok (program.Kind.Sum, false)
          | program.Kind.Cut _ => ok (step.kind, false)
        let r1 ←
          if b
          then ok round1
          else
            do
            let s := alloc.vec.Vec.deref val
            let x ← mldsa.keccak.Xof.absorb round1.chain s
            ok { round1 with chain := x }
        ok (r1, k2)
    let s := alloc.vec.Vec.deref self1.targets
    let s1 := alloc.vec.Vec.deref val
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut round2.replies)
    let s3 ← relay.pass_sum { step with kind := k1 } s s1 s2
    let v1 := deref_mut_back s3
    ok (core.result.Result.Ok (), self1, { round2 with replies := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self1, round1)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::all_places]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.all_places_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (round : relay.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Relay ×
    relay.Round) ((core.result.Result Unit Abort) × relay.Relay × relay.Round))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, round))
  | some i =>
    let (r, self1, round1) ← relay.Relay.place self i messages round
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, round1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1, round1))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::all_places]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.all_places_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (round : relay.Round) :
  Result ((core.result.Result Unit Abort) × relay.Relay × relay.Round)
  := do
  loop
    (fun (iter1, self1, round1) => relay.Relay.all_places_loop.body messages
      iter1 self1 round1)
    (iter, self, round)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::all_places]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.all_places
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (round : relay.Round) :
  Result ((core.result.Result Unit Abort) × relay.Relay × relay.Round)
  := do
  let i ← self.next - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds i
  let i1 := alloc.vec.Vec.len v
  relay.Relay.all_places_loop { start := 0#usize, «end» := i1 } self messages
    round

/-- [seed_engine::relay::{seed_engine::relay::Relay}::room]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.room_loop.body
  (self : relay.Relay) (p : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, replies))
  | some j =>
    let v1 ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i2 ← program.Plan.sent p self.next i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i4 ← program.Plan.replied p self.next i3
    let v2 := alloc.vec.Vec.with_capacity Std.U8 i4
    let replies1 ← alloc.vec.Vec.push replies v2
    ok (cont (iter1, good && (i = i2), replies1))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::room]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.room_loop
  (self : relay.Relay) (iter : core.ops.range.Range Std.Usize)
  (p : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (good : Bool)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, good1, replies1) => relay.Relay.room_loop.body self p v
      messages iter1 good1 replies1)
    (iter, good, replies)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::room]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.room
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let t := alloc.vec.Vec.len self.targets
  let replies := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
  let (good, replies1) ←
    relay.Relay.room_loop self { start := 0#usize, «end» := t } self.plan
      self.targets messages true replies
  if good
  then ok (core.result.Result.Ok replies1)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.places_loop0.body
  (a : Array Std.U8 64#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let x ← hash.part r a i
    let parts1 ← alloc.vec.Vec.push parts x
    ok (cont (iter1, parts1))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.places_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (r : Std.Usize) (parts : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, parts1) => relay.Relay.places_loop0.body a r iter1 parts1)
    (iter, parts)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop body 2:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.places_loop1_loop0.body
  (self : relay.Relay) (unseen : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (h : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (relay.Relay × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, v))
  | some v1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        unseen i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.targets v1
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u32)
    if i4 = 1#u32
    then
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v v1
      let s ← lift (Array.to_slice h)
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
      let v4 := index_mut_back v3
      ok (cont (iter1, v4))
    else ok (cont (iter1, v))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop 2:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.places_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (unseen : alloc.vec.Vec Std.U32) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (i : Std.Usize) (h : Array Std.U8 64#usize) :
  Result (relay.Relay × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v1) => relay.Relay.places_loop1_loop0.body self unseen i h
      iter1 v1)
    (iter, v)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop body 1:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.places_loop1.body
  (t : Std.Usize) (unseen : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (x : mldsa.keccak.Xof) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Relay ×
    mldsa.keccak.Xof × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (relay.Relay × mldsa.keccak.Xof × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x, v))
  | some i =>
    let (o1, v2) ← alloc.vec.Vec.pop Global v1
    match o1 with
    | none => ok (cont (iter1, self, x, v, v2))
    | some part =>
      let h ← mldsa.keccak.Xof.digest64 part
      let s ← lift (Array.to_slice h)
      let x1 ← mldsa.keccak.Xof.absorb x s
      let (self1, v3) ←
        relay.Relay.places_loop1_loop0 { start := 0#usize, «end» := t } self
          unseen v i h
      ok (cont (iter1, self1, x1, v3, v2))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop 1:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.places_loop1
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay) (t : Std.Usize)
  (unseen : alloc.vec.Vec Std.U32) (x : mldsa.keccak.Xof)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (relay.Relay × mldsa.keccak.Xof × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  loop
    (fun (iter1, self1, x1, v2, v3) => relay.Relay.places_loop1.body t unseen
      iter1 self1 x1 v2 v3)
    (iter, self, x, v, v1)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop body 3:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.places_loop2.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tails, all))
  | some j =>
    let v1 ← Slice.index_usize messages j
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let tails1 ← alloc.vec.Vec.push tails v2
    let all1 ← alloc.vec.Vec.push all j
    ok (cont (iter1, tails1, all1))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]: loop 3:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.places_loop2
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec Std.Usize)
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, tails1, all1) => relay.Relay.places_loop2.body messages v
      iter1 tails1 all1)
    (iter, tails, all)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::places]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.places
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    relay.Relay)
  := do
  let t := alloc.vec.Vec.len self.targets
  let r ← relay.Relay.room self messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plain, sums) ← relay.sealed.Relay.unseal self messages
    let i ← program.sealed.Plan.guards self.plan
    let messages1 ←
      if i = 0#u32
      then ok messages
      else
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
          (alloc.vec.Vec Std.U8)) plain ()
    let i1 ← program.Plan.bundled self.plan self.next
    let i2 ← program.Plan.ring_bundled self.plan self.next
    let first ← i1 - i2
    let all ← program.Plan.bundled self.plan self.next
    let i3 ← if all > 0#usize
             then ok t
             else ok 0#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (alloc.vec.Vec Std.U8))
        messages1 { «end» := i3 }
    let r1 ← bundle.open self.plan self.next s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val1)
      let (r2, s2) ← bundle.open_rings self.plan self.next messages1 first s1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let unseen ← program.parts.Plan.parts_in self.plan self.next
        let i4 := alloc.vec.Vec.len unseen
        let val2 := deref_mut_back s2
        let parts ←
          relay.Relay.places_loop0 { start := 0#usize, «end» := i4 } 
            self.g self.next (alloc.vec.Vec.new mldsa.keccak.Xof)
        let v ← alloc.vec.from_elem core.clone.CloneUsize all t
        let x ← hash.chain self.next self.g
        let (r3, self1, round) ←
          relay.Relay.all_places self messages1
            { «at» := v, chain := x, opened := val2, replies := val, parts }
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (s3, deref_mut_back1) ←
            lift (alloc.vec.Vec.deref_mut round.parts)
          let s4 ← lift (core.slice.Slice.reverse s3)
          let i5 := alloc.vec.Vec.len unseen
          let v1 := deref_mut_back1 s4
          let (self2, x1, v2) ←
            relay.Relay.places_loop1 { start := 0#usize, «end» := i5 } self1 t
              unseen round.chain round.replies v1
          let o ← program.runs.Plan.verdict_in self2.plan self.next
          let b := core.option.Option.is_some o
          if b
          then
            let rings ← program.runs.Plan.rings_in self2.plan self.next
            let tails := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
            let all1 := alloc.vec.Vec.with_capacity Std.Usize t
            let (tails1, all2) ←
              relay.Relay.places_loop2 { start := 0#usize, «end» := t }
                messages1 round.at tails all1
            let s5 := alloc.vec.Vec.deref tails1
            let s6 := alloc.vec.Vec.deref all2
            let s7 := alloc.vec.Vec.deref rings
            let (s8, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
            let (r4, s9) ← relay.toward_all s5 s6 s7 s8
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s10 := alloc.vec.Vec.deref sums
              let v3 := deref_mut_back2 s9
              let (s11, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
              let s12 ← relay.sealed.append s10 s11
              let (a, _) ← hash.close x1
              let v4 := deref_mut_back3 s12
              ok (core.result.Result.Ok v4, { self2 with g := a })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                  Abort) residual
              ok (r5, self2)
          else
            let s5 := alloc.vec.Vec.deref sums
            let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v2)
            let s7 ← relay.sealed.append s5 s6
            let (a, _) ← hash.close x1
            let v3 := deref_mut_back2 s7
            ok (core.result.Result.Ok v3, { self2 with g := a })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, self)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::senders]: loop body 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.Relay.senders_loop.body
  (v : alloc.vec.Vec Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (each : Std.Usize) (join : Bool) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (good : Bool)
  (senders : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Plan × Bool ×
    (alloc.vec.Vec Std.Usize)) (Bool × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, senders))
  | some j =>
    let (p1, sends) ←
      if join
      then ok (p, true)
      else
        do
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v j
        let i1 ← p.parties.preparers >>> i
        let i2 ← lift (i1 &&& 1#u32)
        ok (p, decide (i2 = 1#u32))
    let v1 ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v1
    let i1 ← lift (UScalar.cast_fromBool .Usize sends)
    let i2 ← i1 * each
    let i3 ← t - 1#usize
    let i4 ← i2 * i3
    if sends
    then
      let senders1 ← alloc.vec.Vec.push senders j
      ok (cont (iter1, p1, good && (i = i4), senders1))
    else ok (cont (iter1, p1, good && (i = i4), senders))

/-- [seed_engine::relay::{seed_engine::relay::Relay}::senders]: loop 0:
    Source: 'seed-engine/src/relay.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.Relay.senders_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (each : Std.Usize) (join : Bool) (t : Std.Usize) (good : Bool)
  (senders : alloc.vec.Vec Std.Usize) :
  Result (Bool × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, p1, good1, senders1) => relay.Relay.senders_loop.body v
      messages each join t iter1 p1 good1 senders1)
    (iter, p, good, senders)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::senders]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.senders
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (each : Std.Usize) (join : Bool) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let t := alloc.vec.Vec.len self.targets
  let senders := alloc.vec.Vec.with_capacity Std.Usize t
  let (good, senders1) ←
    relay.Relay.senders_loop { start := 0#usize, «end» := t } self.plan
      self.targets messages each join t true senders
  if good
  then ok (core.result.Result.Ok senders1)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::toward]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.toward
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (rings : Slice program.Ring) (join : Bool) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← program.Ring.elements rings
  let r ← relay.Relay.senders self messages i join
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := alloc.vec.Vec.len self.targets
    let out ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) i1
    let s := alloc.vec.Vec.deref val
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (r1, s2) ← relay.toward_all messages s rings s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let out1 := deref_mut_back s2
      ok (core.result.Result.Ok out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [seed_engine::relay::{seed_engine::relay::Relay}::round]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.round
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    relay.Relay)
  := do
  let i ← program.Plan.impl.rounds self.plan
  let «end» ← i + 1#usize
  let b ← program.firm.Plan.is_firm self.plan
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let i1 := Slice.len messages
    let i2 := alloc.vec.Vec.len self.targets
    if i1 != i2
    then ok (core.result.Result.Err Abort.Order, self)
    else
      if self.next > «end»
      then ok (core.result.Result.Err Abort.Order, self)
      else
        if self.plan.run
        then
          if self.next = 0#usize
          then ok (core.result.Result.Err Abort.Order, self)
          else
            if self.next = «end»
            then ok (core.result.Result.Err Abort.Order, self)
            else
              let (self1, out) ←
                if self.next = 0#usize
                then
                  do
                  let s ←
                    lift (Array.to_slice
                      (Array.make 1#usize [ program.Ring.K ]))
                  let out1 ←
                    relay.Relay.toward self messages s program.Plan.JOIN
                  ok (self, out1)
                else
                  do
                  let i3 ← program.Plan.impl.rounds self.plan
                  if self.next <= i3
                  then
                    let (out1, self2) ← relay.Relay.places self messages
                    ok (self2, out1)
                  else
                    let v ← program.Plan.rings self.plan
                    let s := alloc.vec.Vec.deref v
                    let out1 ←
                      relay.Relay.toward self messages s program.Plan.VERDICT
                    ok (self, out1)
              let b1 ← core.result.Result.is_ok out
              if b1
              then
                let i3 ← self1.next + 1#usize
                ok (out, { self1 with next := i3 })
              else ok (out, { self1 with next := core.num.Usize.MAX })
        else
          let (self1, out) ←
            if self.next = 0#usize
            then
              do
              let s ←
                lift (Array.to_slice (Array.make 1#usize [ program.Ring.K ]))
              let out1 ← relay.Relay.toward self messages s program.Plan.JOIN
              ok (self, out1)
            else
              do
              let i3 ← program.Plan.impl.rounds self.plan
              if self.next <= i3
              then
                let (out1, self2) ← relay.Relay.places self messages
                ok (self2, out1)
              else
                let v ← program.Plan.rings self.plan
                let s := alloc.vec.Vec.deref v
                let out1 ←
                  relay.Relay.toward self messages s program.Plan.VERDICT
                ok (self, out1)
          let b1 ← core.result.Result.is_ok out
          if b1
          then
            let i3 ← self1.next + 1#usize
            ok (out, { self1 with next := i3 })
          else ok (out, { self1 with next := core.num.Usize.MAX })

/-- [seed_engine::relay::{seed_engine::relay::Relay}::ended]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.ended (self : relay.Relay) : Result Bool := do
  let i ← program.Plan.impl.rounds self.plan
  let i1 ← i + 2#usize
  ok (self.next = i1)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::plan]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.impl.plan (self : relay.Relay) : Result program.Plan := do
  ok self.plan

/-- [seed_engine::relay::{seed_engine::relay::Relay}::digest]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.digest
  (self : relay.Relay) : Result (Array Std.U8 64#usize) := do
  ok self.g

/-- [seed_engine::relay::{seed_engine::relay::Relay}::publics]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.impl.publics
  (self : relay.Relay) : Result (Slice store.Data) := do
  ok (alloc.vec.Vec.deref self.publics)

/-- [seed_engine::relay::{seed_engine::relay::Relay}::public_bits]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.public_bits
  (self : relay.Relay) (p : program.Public) : Result (Slice Std.U64) := do
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.publics p
  store.Data.words d

/-- [seed_engine::relay::{seed_engine::relay::Relay}::public_wide]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.public_wide
  (self : relay.Relay) (p : program.Public) : Result (Slice Std.U64) := do
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.publics p
  store.Data.wide d

/-- [seed_engine::relay::{seed_engine::relay::Relay}::public_residues]:
    Source: 'seed-engine/src/relay.rs' -/
def _root_.seed_engine.relay.Relay.public_residues
  (self : relay.Relay) (p : program.Public) : Result (Slice Std.U32) := do
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.publics p
  store.Data.residues d

end seed_engine
