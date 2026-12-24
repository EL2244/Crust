-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.AggregateHashSrcFrame
import Rust.AggregateVerify.Funs.InnerHash
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OraclePlain
import Rust.AggregateVerify.Funs.OuterParams
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OraclePlain
import Rust.AggregateVerify.Types.OuterKeccakLayers
import Rust.AggregateVerify.Types.OuterRounds
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::block_word]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.block_word
  (self : outer.rounds.Rounds) (i : Std.Usize) : Result Std.U128 := do
  let i1 := Slice.len self.block
  if i < i1
  then
    let i2 ← Slice.index_usize self.block i
    ok (core.convert.num.FromU128U64.from i2)
  else ok 0#u128

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::word]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.word
  (self : outer.rounds.Rounds) : Result (Std.U64 × outer.rounds.Rounds) := do
  let (i, c) ← oracle.plain.Chain.squeeze self.chain
  ok (i, { self with chain := c })

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::nonce]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.nonce
  (self : outer.rounds.Rounds) (grind : Std.U32) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds)
  := do
  let width ← outer.params.nonce_width grind
  let i ← lift (UScalar.cast .Usize width)
  let i1 ← self.taken + i
  let i2 := Slice.len self.block
  let i3 ← 64#usize * i2
  if i1 > i3
  then
    ok (core.result.Result.Err base.Error.Encoding, { self with taken := i1 })
  else
    let i4 ← self.taken / 64#usize
    let i5 ← outer.rounds.Rounds.block_word { self with taken := i1 } i4
    let i6 ← self.taken / 64#usize
    let i7 ← i6 + 1#usize
    let i8 ← outer.rounds.Rounds.block_word { self with taken := i1 } i7
    let i9 ← i8 <<< 64#i32
    let both ← lift (i5 ||| i9)
    let i10 ← self.taken % 64#usize
    let i11 ← both >>> i10
    let i12 ← lift (UScalar.cast .U64 i11)
    let i13 ← 64#u32 - width
    let i14 ← core.num.U64.MAX >>> i13
    let nonce ← lift (i12 &&& i14)
    let c ← oracle.plain.Chain.absorb self.chain nonce
    let (i15, self1) ←
      outer.rounds.Rounds.word { self with chain := c, taken := i1 }
    let i16 ← Array.index_usize (Array.make 1#usize [ i15 ]) 0#usize
    let b ← inner_hash.passes i16 grind
    let r ← base.check b base.Check.Grinding
    ok (r, self1)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::pow]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.pow
  (self : outer.rounds.Rounds) (deg : Std.U32) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds)
  := do
  let i ← outer.params.pow_grind deg
  outer.rounds.Rounds.nonce self i

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::chal]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.chal
  (self : outer.rounds.Rounds) :
  Result (subfield.S2 × outer.rounds.Rounds)
  := do
  let (i, self1) ← outer.rounds.Rounds.word self
  let (i1, self2) ← outer.rounds.Rounds.word self1
  ok (Array.make 2#usize [ i, i1 ], self2)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::hint]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.hint
  (self : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) base.Error) ×
    outer.rounds.Rounds)
  := do
  let o ← core.slice.Slice.split_at_checked self.rest n
  let r ← core.option.Option.ok_or o base.Error.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (w, rest) := p
    ok (core.result.Result.Ok w, { self with rest })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U64) (core.convert.FromSame base.Error) residual
    ok (r1, self)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::absorb]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.absorb
  (self : outer.rounds.Rounds) (w : Slice Std.U64) :
  Result outer.rounds.Rounds
  := do
  let c ← oracle.plain.Chain.absorb_words self.chain w
  ok { self with chain := c }

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::words]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.words
  (self : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) base.Error) ×
    outer.rounds.Rounds)
  := do
  let (r, self1) ← outer.rounds.Rounds.hint self n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let self2 ← outer.rounds.Rounds.absorb self1 val
    ok (core.result.Result.Ok val, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U64) (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read]: loop body 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.rounds.Rounds.read_loop.body
  {N : Std.Usize} (self : outer.rounds.Rounds) (w : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array subfield.S2 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array subfield.S2
    N)) (oracle.plain.Chain × (Slice Std.U64) × Std.Usize × Std.Usize × (Slice
    Std.U64) × (Array subfield.S2 N)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (self.chain, self.block, self.block_bits, self.taken, self.rest,
      out))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize w i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize w i4
    let a ←
      Array.update out i (Array.make 2#usize [ i2, i5 ] : Array Std.U64
        2#usize)
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read]: loop 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.rounds.Rounds.read_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : outer.rounds.Rounds) (w : Slice Std.U64) (out : Array subfield.S2 N)
  :
  Result (oracle.plain.Chain × (Slice Std.U64) × Std.Usize × Std.Usize × (Slice
    Std.U64) × (Array subfield.S2 N))
  := do
  loop
    (fun (iter1, out1) => outer.rounds.Rounds.read_loop.body self w iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.read
  (N : Std.Usize) (self : outer.rounds.Rounds) :
  Result ((core.result.Result (Array subfield.S2 N) base.Error) ×
    outer.rounds.Rounds)
  := do
  let i ← 2#usize * N
  let (r, self1) ← outer.rounds.Rounds.words self i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 2#usize 0#u64
    let out := Array.repeat N a
    let (c, s, i1, i2, s1, out1) ←
      outer.rounds.Rounds.read_loop { start := 0#usize, «end» := N } self1 val
        out
    ok (core.result.Result.Ok out1,
      { chain := c, block := s, block_bits := i1, taken := i2, rest := s1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array subfield.S2 N) (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::array::{impl core::ops::function::FnOnce<(core::array::TryFromSliceError,), aggregate_verify::base::Error> for aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::array::{closure}<'a, N>}::call_once]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
  {N : Std.Usize} (c : outer.rounds.Rounds.array.closure N)
  (tupled_args : core.array.TryFromSliceError) :
  Result base.Error
  := do
  ok base.Error.Length

/-- Trait implementation: [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::array::{impl core::ops::function::FnOnce<(core::array::TryFromSliceError,), aggregate_verify::base::Error> for aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::array::{closure}<'a, N>}]
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.rounds.Rounds.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
  (N : Std.Usize) : core.ops.function.FnOnce (outer.rounds.Rounds.array.closure
  N) core.array.TryFromSliceError base.Error := {
  call_once :=
    outer.rounds.Rounds.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once
}

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::array]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.array
  (N : Std.Usize) (self : outer.rounds.Rounds) :
  Result ((core.result.Result (Array Std.U64 N) base.Error) ×
    outer.rounds.Rounds)
  := do
  let (r, self1) ← outer.rounds.Rounds.words self N
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU64 val
    let r2 ←
      core.result.Result.map_err
        (outer.rounds.Rounds.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
        N) r1 ()
    ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U64 N) (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read4]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.read4
  (self : outer.rounds.Rounds) :
  Result ((core.result.Result (field.E 4#usize) base.Error) ×
    outer.rounds.Rounds)
  := do
  let (r, self1) ← outer.rounds.Rounds.array 4#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (field.E 4#usize) (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::chals]: loop body 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.rounds.Rounds.chals_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : outer.rounds.Rounds)
  (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × outer.rounds.Rounds ×
    (alloc.vec.Vec subfield.S2)) (oracle.plain.Chain × (Slice Std.U64) ×
    Std.Usize × Std.Usize × (Slice Std.U64) × (alloc.vec.Vec subfield.S2)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (self.chain, self.block, self.block_bits, self.taken, self.rest,
      out))
  | some _ =>
    let (s, self1) ← outer.rounds.Rounds.chal self
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, self1, out1))

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::chals]: loop 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.rounds.Rounds.chals_loop
  (iter : core.ops.range.Range Std.Usize) (self : outer.rounds.Rounds)
  (out : alloc.vec.Vec subfield.S2) :
  Result (oracle.plain.Chain × (Slice Std.U64) × Std.Usize × Std.Usize × (Slice
    Std.U64) × (alloc.vec.Vec subfield.S2))
  := do
  loop
    (fun (iter1, self1, out1) => outer.rounds.Rounds.chals_loop.body iter1
      self1 out1)
    (iter, self, out)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::chals]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.chals
  (self : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((alloc.vec.Vec subfield.S2) × outer.rounds.Rounds)
  := do
  let out := alloc.vec.Vec.with_capacity subfield.S2 n
  let (c, s, i, i1, s1, out1) ←
    outer.rounds.Rounds.chals_loop { start := 0#usize, «end» := n } self out
  ok (out1,
    { chain := c, block := s, block_bits := i, taken := i1, rest := s1 })

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::digest]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.digest
  (self : outer.rounds.Rounds) :
  Result ((core.result.Result (Array Std.U64 4#usize) base.Error) ×
    outer.rounds.Rounds)
  := do
  outer.rounds.Rounds.array 4#usize self

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::keyed]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.keyed
  (key : Array Std.U64 8#usize) («class» : Std.U8) (nonce_bits : Std.Usize)
  (proof : Slice Std.U64) :
  Result (core.result.Result outer.rounds.Rounds base.Error)
  := do
  let i ← core.num.Usize.div_ceil nonce_bits 64#usize
  let o ← core.slice.Slice.split_at_checked proof i
  let r ← core.option.Option.ok_or o base.Error.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (block, rest) := p
    let used ← nonce_bits % 64#usize
    let spare ←
      if used = 0#usize
      then ok 0#u64
      else
        do
        let i1 := Slice.len block
        let i2 ← i1 - 1#usize
        let i3 ← Slice.index_usize block i2
        i3 >>> used
    let r1 ← base.check (spare = 0#u64) base.Check.NonceBlock
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let c ← oracle.plain.Chain.keyed key «class»
      ok (core.result.Result.Ok
        { chain := c, block, block_bits := nonce_bits, taken := 0#usize, rest })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.rounds.Rounds (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      outer.rounds.Rounds (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read_n]: loop body 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.rounds.Rounds.read_n_loop.body
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize w i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize w i4
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ i2, i5 ] : Array Std.U64
        2#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read_n]: loop 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.rounds.Rounds.read_n_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (out : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, out1) => outer.rounds.Rounds.read_n_loop.body w iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::read_n]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.read_n
  (self : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error) ×
    outer.rounds.Rounds)
  := do
  let o ← lift (Usize.checked_mul n 2#usize)
  let r ← core.option.Option.ok_or o base.Error.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← outer.rounds.Rounds.hint self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let self2 ← outer.rounds.Rounds.absorb self1 val1
      let out := alloc.vec.Vec.with_capacity subfield.S2 n
      let out1 ←
        outer.rounds.Rounds.read_n_loop { start := 0#usize, «end» := n } val1
          out
      ok (core.result.Result.Ok out1, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error) residual
    ok (r1, self)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::list]: loop body 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.rounds.Rounds.list_loop.body
  (self : outer.rounds.Rounds) (n : Std.Usize) (w : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (oracle.plain.Chain × (Slice Std.U64) × Std.Usize × Std.Usize
    × (Slice Std.U64) × (alloc.vec.Vec subfield.S2)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (self.chain, self.block, self.block_bits, self.taken, self.rest,
      out))
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← n + i
    let i3 ← Slice.index_usize w i2
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ i1, i3 ] : Array Std.U64
        2#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::list]: loop 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.rounds.Rounds.list_loop
  (iter : core.ops.range.Range Std.Usize) (self : outer.rounds.Rounds)
  (n : Std.Usize) (w : Slice Std.U64) (out : alloc.vec.Vec subfield.S2) :
  Result (oracle.plain.Chain × (Slice Std.U64) × Std.Usize × Std.Usize × (Slice
    Std.U64) × (alloc.vec.Vec subfield.S2))
  := do
  loop
    (fun (iter1, out1) => outer.rounds.Rounds.list_loop.body self n w iter1
      out1)
    (iter, out)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::list]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.list
  (self : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error) ×
    outer.rounds.Rounds)
  := do
  let o ← lift (Usize.checked_mul n 2#usize)
  let r ← core.option.Option.ok_or o base.Error.Length
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← outer.rounds.Rounds.words self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let out := alloc.vec.Vec.with_capacity subfield.S2 n
      let (c, s, i, i1, s1, out1) ←
        outer.rounds.Rounds.list_loop { start := 0#usize, «end» := n } self1 n
          val1 out
      ok (core.result.Result.Ok out1,
        { chain := c, block := s, block_bits := i, taken := i1, rest := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error) residual
    ok (r1, self)

/-- [aggregate_verify::outer::rounds::{impl aggregate_verify::outer::keccak_layers::FrontTx<aggregate_verify::subfield::S2> for aggregate_verify::outer::rounds::Rounds<'_0>}::read_list]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.read_list
  (self : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error) ×
    outer.rounds.Rounds)
  := do
  outer.rounds.Rounds.list self n

/-- [aggregate_verify::outer::rounds::{impl aggregate_verify::outer::keccak_layers::FrontTx<aggregate_verify::subfield::S2> for aggregate_verify::outer::rounds::Rounds<'_0>}::pow]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.pow
  (self : outer.rounds.Rounds) (deg : Std.U32) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds)
  := do
  outer.rounds.Rounds.pow self deg

/-- [aggregate_verify::outer::rounds::{impl aggregate_verify::outer::keccak_layers::FrontTx<aggregate_verify::subfield::S2> for aggregate_verify::outer::rounds::Rounds<'_0>}::chal]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.chal
  (self : outer.rounds.Rounds) :
  Result ((core.result.Result subfield.S2 base.Error) × outer.rounds.Rounds)
  := do
  let (s, self1) ← outer.rounds.Rounds.chal self
  ok (core.result.Result.Ok s, self1)

/-- [aggregate_verify::outer::rounds::{impl aggregate_verify::outer::keccak_layers::FrontTx<aggregate_verify::subfield::S2> for aggregate_verify::outer::rounds::Rounds<'_0>}::read]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.read
  (self : outer.rounds.Rounds) :
  Result ((core.result.Result subfield.S2 base.Error) × outer.rounds.Rounds)
  := do
  let (r, self1) ← outer.rounds.Rounds.array 2#usize self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        subfield.S2 (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- Trait implementation: [aggregate_verify::outer::rounds::{impl aggregate_verify::outer::keccak_layers::FrontTx<aggregate_verify::subfield::S2> for aggregate_verify::outer::rounds::Rounds<'_0>}]
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2 :
  outer.keccak_layers.FrontTx outer.rounds.Rounds subfield.S2 := {
  read :=
    outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.read
  chal :=
    outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.chal
  pow :=
    outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.pow
  read_list :=
    outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2.read_list
}

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::finish]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.finish
  (self : outer.rounds.Rounds) :
  Result (core.result.Result Unit base.Error)
  := do
  if self.taken != self.block_bits
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let b ← core.slice.Slice.is_empty self.rest
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err base.Error.Length)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::paired]: loop body 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.rounds.Rounds.paired_loop.body
  («at» : Slice Std.U64) (known : Slice (Array Std.U64 4#usize))
  (c : oracle.plain.Chain) (s : Slice Std.U64) (i : Std.Usize) (i1 : Std.Usize)
  (s1 : Slice Std.U64) (above : alloc.vec.Vec Std.U64)
  (pairs : alloc.vec.Vec Std.U64) (i2 : Std.Usize) :
  Result (ControlFlow (oracle.plain.Chain × (Slice Std.U64) × Std.Usize ×
    Std.Usize × (Slice Std.U64) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64) × Std.Usize) ((core.result.Result ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)) base.Error) × outer.rounds.Rounds))
  := do
  let i3 := Slice.len «at»
  if i2 < i3
  then
    let j ← Slice.index_usize «at» i2
    let i4 ← lift (j &&& 1#u64)
    let both : Bool ←
      if i4 = 0#u64
      then
        do
        let i5 ← i2 + 1#usize
        let i6 := Slice.len «at»
        if i5 < i6
        then
          let i7 ← i2 + 1#usize
          let i8 ← Slice.index_usize «at» i7
          let i9 ← j + 1#u64
          ok (i8 = i9)
        else ok false
      else ok false
    if both
    then
      let i5 ← i2 + 1#usize
      let a ← Slice.index_usize known i5
      let other ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a ()
      let i6 ← j >>> 1#i32
      let above1 ← alloc.vec.Vec.push above i6
      let i7 ← lift (j &&& 1#u64)
      let pairs1 ←
        if i7 = 0#u64
        then
          do
          let a1 ← Slice.index_usize known i2
          let s2 ← lift (Array.to_slice a1)
          let pairs2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs s2
          alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 other
        else
          do
          let pairs2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs other
          let a1 ← Slice.index_usize known i2
          let s2 ← lift (Array.to_slice a1)
          alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 s2
      let i8 ← lift (UScalar.cast_fromBool .Usize true)
      let i9 ← 1#usize + i8
      let i10 ← i2 + i9
      ok (cont (c, s, i, i1, s1, above1, pairs1, i10))
    else
      let (r, self) ←
        outer.rounds.Rounds.hint
          { chain := c, block := s, block_bits := i, taken := i1, rest := s1 }
          aggregate_hash.frame.OUTER_DIGEST
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 ← j >>> 1#i32
        let above1 ← alloc.vec.Vec.push above i5
        let i6 ← lift (j &&& 1#u64)
        let pairs1 ←
          if i6 = 0#u64
          then
            do
            let a ← Slice.index_usize known i2
            let s2 ← lift (Array.to_slice a)
            let pairs2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs s2
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 val
          else
            do
            let pairs2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs val
            let a ← Slice.index_usize known i2
            let s2 ← lift (Array.to_slice a)
            alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 s2
        let i7 ← lift (UScalar.cast_fromBool .Usize false)
        let i8 ← 1#usize + i7
        let i9 ← i2 + i8
        ok (cont (self.chain, self.block, self.block_bits, self.taken,
          self.rest, above1, pairs1, i9))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
            (core.convert.FromSame base.Error) residual
        ok (done (r1, self))
  else
    ok (done (core.result.Result.Ok (above, pairs),
      { chain := c, block := s, block_bits := i, taken := i1, rest := s1 }))

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::paired]: loop 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.rounds.Rounds.paired_loop
  (c : oracle.plain.Chain) (s : Slice Std.U64) (i : Std.Usize) (i1 : Std.Usize)
  (s1 : Slice Std.U64) («at» : Slice Std.U64)
  (known : Slice (Array Std.U64 4#usize)) (above : alloc.vec.Vec Std.U64)
  (pairs : alloc.vec.Vec Std.U64) (i2 : Std.Usize) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64)) base.Error) × outer.rounds.Rounds)
  := do
  loop
    (fun (c1, s2, i3, i4, s3, above1, pairs1, i5) =>
      outer.rounds.Rounds.paired_loop.body «at» known c1 s2 i3 i4 s3 above1
      pairs1 i5)
    (c, s, i, i1, s1, above, pairs, i2)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::paired]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.paired
  (self : outer.rounds.Rounds) («at» : Slice Std.U64)
  (known : Slice (Array Std.U64 4#usize)) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U64)) base.Error) × outer.rounds.Rounds)
  := do
  let i := Slice.len «at»
  let above := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 ← 2#usize * aggregate_hash.frame.OUTER_DIGEST
  let i2 := Slice.len «at»
  let i3 ← i1 * i2
  let pairs := alloc.vec.Vec.with_capacity Std.U64 i3
  outer.rounds.Rounds.paired_loop self.chain self.block self.block_bits
    self.taken self.rest «at» known above pairs 0#usize

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::climb]: loop body 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.rounds.Rounds.climb_loop.body
  (root : Array Std.U64 4#usize) (tree : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (c : oracle.plain.Chain)
  (s : Slice Std.U64) (i : Std.Usize) (i1 : Std.Usize) (s1 : Slice Std.U64)
  («at» : alloc.vec.Vec Std.U64)
  (known : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × oracle.plain.Chain ×
    (Slice Std.U64) × Std.Usize × Std.Usize × (Slice Std.U64) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec (Array Std.U64 4#usize))) ((core.result.Result
    Unit base.Error) × outer.rounds.Rounds))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s2 := alloc.vec.Vec.deref known
    let s3 ← core.slice.SliceArray.as_flattened s2
    let top ← alloc.slice.Slice.to_vec core.clone.CloneU64 s3
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64)
        top ()
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U64)) root ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 s4 s5
    let r ← base.check b base.Check.Merkle
    ok (done (r,
      { chain := c, block := s, block_bits := i, taken := i1, rest := s1 }))
  | some height =>
    let s2 := alloc.vec.Vec.deref «at»
    let s3 := alloc.vec.Vec.deref known
    let (r, self) ←
      outer.rounds.Rounds.paired
        { chain := c, block := s, block_bits := i, taken := i1, rest := s1 } s2
        s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (above, pairs) := val
      let i2 ← lift (UScalar.cast .U8 height)
      let i3 ← 2#usize * aggregate_hash.frame.OUTER_DIGEST
      let s4 := alloc.vec.Vec.deref above
      let s5 := alloc.vec.Vec.deref pairs
      let known1 ← oracle.plain.Chain.placed self.chain (tree, i2) i3 s4 s5
      ok (cont (iter1, self.chain, self.block, self.block_bits, self.taken,
        self.rest, above, known1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual
      ok (done (r1, self))

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::climb]: loop 0:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.rounds.Rounds.climb_loop
  (iter : core.ops.range.Range Std.Usize) (c : oracle.plain.Chain)
  (s : Slice Std.U64) (i : Std.Usize) (i1 : Std.Usize) (s1 : Slice Std.U64)
  (root : Array Std.U64 4#usize) (tree : Std.U8) («at» : alloc.vec.Vec Std.U64)
  (known : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds)
  := do
  loop
    (fun (iter1, c1, s2, i2, i3, s3, at1, known1) =>
      outer.rounds.Rounds.climb_loop.body root tree iter1 c1 s2 i2 i3 s3 at1
      known1)
    (iter, c, s, i, i1, s1, «at», known)

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::climb]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.climb
  (self : outer.rounds.Rounds) (p : (Std.Usize × Std.Usize))
  (xs : Slice Std.U64) (p1 : ((Slice Std.U64) × Std.Usize))
  (root : Array Std.U64 4#usize) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds)
  := do
  let (rows, words) := p1
  let (level, depth) := p
  let tree ← aggregate_hash.frame.outer_tree level
  let «at» ← alloc.slice.Slice.to_vec core.clone.CloneU64 xs
  let s := alloc.vec.Vec.deref «at»
  let known ← oracle.plain.Chain.placed self.chain (tree, 0#u8) words s rows
  let i ← depth + 1#usize
  outer.rounds.Rounds.climb_loop { start := 1#usize, «end» := i } self.chain
    self.block self.block_bits self.taken self.rest root tree «at» known

end aggregate_verify
