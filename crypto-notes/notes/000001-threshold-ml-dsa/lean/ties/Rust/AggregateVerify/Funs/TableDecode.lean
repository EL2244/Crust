-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.TableTerms
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.TableDecode
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::decode::BAD]
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.decode.BAD : base.Error := base.Error.Encoding

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Rd<S>}::v]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.coder.Rd.v_loop.body
  {S : Type} (SrcInst : table.decode.coder.Src S) (ch : Std.Usize)
  (self : table.decode.coder.Rd S) (x : Std.U64) (k : Std.Usize) :
  Result (ControlFlow ((table.decode.coder.Rd S) × Std.U64 × Std.Usize)
    ((core.result.Result Std.U64 base.Error) × S))
  := do
  let (r, t) ← SrcInst.byte self.s ch k
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (val &&& 127#u8)
    let part ← lift (UScalar.cast .U64 i)
    if k = 9#usize
    then
      if val > 1#u8
      then ok (done (core.result.Result.Err table.decode.BAD, t))
      else
        let i1 ← 7#usize * k
        let i2 ← part <<< i1
        let x1 ← lift (x ||| i2)
        let i3 ← lift (val &&& 128#u8)
        if i3 = 0#u8
        then ok (done (core.result.Result.Ok x1, t))
        else let k1 ← k + 1#usize
             ok (cont ({ s := t }, x1, k1))
    else
      let i1 ← 7#usize * k
      let i2 ← part <<< i1
      let x1 ← lift (x ||| i2)
      let i3 ← lift (val &&& 128#u8)
      if i3 = 0#u8
      then ok (done (core.result.Result.Ok x1, t))
      else let k1 ← k + 1#usize
           ok (cont ({ s := t }, x1, k1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame base.Error) residual
    ok (done (r1, t))

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Rd<S>}::v]: loop 0:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.coder.Rd.v_loop
  {S : Type} (SrcInst : table.decode.coder.Src S)
  (self : table.decode.coder.Rd S) (ch : Std.Usize) (x : Std.U64)
  (k : Std.Usize) :
  Result ((core.result.Result Std.U64 base.Error) × S)
  := do
  loop
    (fun (self1, x1, k1) => table.decode.coder.Rd.v_loop.body SrcInst ch self1
      x1 k1)
    (self, x, k)

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Rd<S>}::v]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Rd.v
  {S : Type} (SrcInst : table.decode.coder.Src S)
  (self : table.decode.coder.Rd S) (ch : Std.Usize) :
  Result ((core.result.Result Std.U64 base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, t) ← table.decode.coder.Rd.v_loop SrcInst self ch 0#u64 0#usize
  ok (r, { s := t })

/-- [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Plain<'a>}::left]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc.left
  (self : table.decode.coder.Plain) : Result Std.Usize := do
  let i := Slice.len self.b
  i - self.i

/-- [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Plain<'a>}::byte]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc.byte
  (self : table.decode.coder.Plain) (i : Std.Usize) (i1 : Std.Usize) :
  Result ((core.result.Result Std.U8 base.Error) × table.decode.coder.Plain)
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) 
      self.b self.i
  let r ← core.option.Option.ok_or o table.decode.BAD
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← self.i + 1#usize
    ok (core.result.Result.Ok val, { self with i := i2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U8 (core.convert.FromSame base.Error) residual
    ok (r1, self)

/-- Trait implementation: [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Plain<'a>}]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[reducible]
def _root_.aggregate_verify.table.decode.coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc :
  table.decode.coder.Src table.decode.coder.Plain := {
  byte :=
    table.decode.coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc.byte
  left :=
    table.decode.coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc.left
}

/-- [aggregate_verify::table::decode::coder::CHANNELS]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.decode.coder.CHANNELS : Std.Usize := 34#usize

/-- [aggregate_verify::table::decode::coded]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.coded
  (b : Slice Std.U8) (keep : Bool) :
  Result (core.result.Result table.decode.coder.Coded base.Error)
  := do
  let i := Slice.len b
  if i < 4#usize
  then ok (core.result.Result.Err table.decode.BAD)
  else
    let i1 ← Slice.index_usize b 0#usize
    if i1 != 84#u8
    then ok (core.result.Result.Err table.decode.BAD)
    else
      let i2 ← Slice.index_usize b 1#usize
      if i2 != 82#u8
      then ok (core.result.Result.Err table.decode.BAD)
      else
        let i3 ← Slice.index_usize b 2#usize
        if i3 != 67#u8
        then ok (core.result.Result.Err table.decode.BAD)
        else
          let i4 ← Slice.index_usize b 3#usize
          if i4 != 50#u8
          then ok (core.result.Result.Err table.decode.BAD)
          else
            let (r, plain) ←
              table.decode.coder.Rd.v
                table.decode.coder.Plain.Insts.Aggregate_verifyTableDecodeCoderSrc
                { s := { b, i := 4#usize } } 0#usize
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let body ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                  { start := plain.s.i }
              let i5 ← 1#u64 <<< 24#i32
              if val > i5
              then ok (core.result.Result.Err table.decode.BAD)
              else
                let i6 := Slice.len body
                if i6 < 5#usize
                then ok (core.result.Result.Err table.decode.BAD)
                else
                  let i7 := Slice.len body
                  let i8 ← lift (UScalar.cast .U64 i7)
                  let i9 ← 2#u64 * val
                  let i10 ← i9 + 64#u64
                  if i8 > i10
                  then ok (core.result.Result.Err table.decode.BAD)
                  else
                    let i11 := Slice.len body
                    let i12 ← lift (UScalar.cast .U64 i11)
                    let i13 ← 8#u64 * i12
                    let i14 ← i13 + 4096#u64
                    if val > i14
                    then ok (core.result.Result.Err table.decode.BAD)
                    else
                      let i15 ← Slice.index_usize body 0#usize
                      if i15 != 0#u8
                      then ok (core.result.Result.Err table.decode.BAD)
                      else
                        let i16 ← Slice.index_usize body 1#usize
                        let i17 ← lift (UScalar.cast .U32 i16)
                        let i18 ← i17 <<< 24#i32
                        let i19 ← Slice.index_usize body 2#usize
                        let i20 ← lift (UScalar.cast .U32 i19)
                        let i21 ← i20 <<< 16#i32
                        let i22 ← lift (i18 ||| i21)
                        let i23 ← Slice.index_usize body 3#usize
                        let i24 ← lift (UScalar.cast .U32 i23)
                        let i25 ← i24 <<< 8#i32
                        let i26 ← lift (i22 ||| i25)
                        let i27 ← Slice.index_usize body 4#usize
                        let i28 ← lift (UScalar.cast .U32 i27)
                        let i29 ← lift (i26 ||| i28)
                        let i30 ← 3#usize * table.decode.coder.CHANNELS
                        let i31 ← i30 * 256#usize
                        let v ←
                          alloc.vec.from_elem core.clone.CloneU16 1024#u16 i31
                        let i32 ← lift (UScalar.cast .Usize val)
                        if keep
                        then
                          ok (core.result.Result.Ok
                            {
                              body,
                              pos := 5#usize,
                              offset := i29,
                              width := core.num.U32.MAX,
                              probs := v,
                              n := i32,
                              done := 0#usize,
                              out := (some (alloc.vec.Vec.new Std.U8))
                            })
                        else
                          ok (core.result.Result.Ok
                            {
                              body,
                              pos := 5#usize,
                              offset := i29,
                              width := core.num.U32.MAX,
                              probs := v,
                              n := i32,
                              done := 0#usize,
                              out := none
                            })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                table.decode.coder.Coded (core.convert.FromSame base.Error)
                residual

/-- [aggregate_verify::table::decode::walk::terms_of]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.walk.terms_of_loop.body
  {D : Std.Usize} (keys : Slice (Array Std.U64 11#usize))
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec (table.terms.Term D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (table.terms.Term D))) (alloc.vec.Vec (table.terms.Term D)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let a ← Slice.index_usize keys i
    let ty ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize keys i
    let tpl ← Array.index_usize a1 1#usize
    let a2 ← Slice.index_usize keys i
    let r0 ← Array.index_usize a2 2#usize
    let a3 ← Slice.index_usize keys i
    let sr ← Array.index_usize a3 3#usize
    let a4 ← Slice.index_usize keys i
    let c0 ← Array.index_usize a4 4#usize
    let a5 ← Slice.index_usize keys i
    let sc ← Array.index_usize a5 5#usize
    let a6 ← Slice.index_usize keys i
    let len ← Array.index_usize a6 6#usize
    let a7 ← Slice.index_usize keys i
    let a8 ← Array.index_usize a7 7#usize
    let a9 ← Slice.index_usize keys i
    let b ← Array.index_usize a9 8#usize
    let a10 ← Slice.index_usize keys i
    let c ← Array.index_usize a10 9#usize
    let a11 ← Slice.index_usize keys i
    let d ← Array.index_usize a11 10#usize
    let i1 ← lift (UScalar.cast .U32 ty)
    let i2 ← lift (UScalar.cast .U32 tpl)
    let e ← table.terms.from_four D (Array.make 4#usize [ a8, b, c, d ])
    let terms1 ←
      alloc.vec.Vec.push terms
        ({ ty := i1, tpl := i2, run := { r0, sr, c0, sc, len }, coef := e } :
        table.terms.Term D)
    ok (cont (iter1, terms1))

/-- [aggregate_verify::table::decode::walk::terms_of]: loop 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.walk.terms_of_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (Array Std.U64 11#usize))
  (terms : alloc.vec.Vec (table.terms.Term D)) :
  Result (alloc.vec.Vec (table.terms.Term D))
  := do
  loop
    (fun (iter1, terms1) => table.decode.walk.terms_of_loop.body keys iter1
      terms1)
    (iter, terms)

/-- [aggregate_verify::table::decode::walk::terms_of]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.terms_of
  (D : Std.Usize) (keys : Slice (Array Std.U64 11#usize)) :
  Result (alloc.vec.Vec (table.terms.Term D))
  := do
  let i := Slice.len keys
  let terms := alloc.vec.Vec.with_capacity (table.terms.Term D) i
  let i1 := Slice.len keys
  table.decode.walk.terms_of_loop { start := 0#usize, «end» := i1 } keys terms

/-- [aggregate_verify::table::decode::ix]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.ix
  (x : Std.U64) : Result (core.result.Result Std.Usize base.Error) := do
  let i ← lift (UScalar.cast .U64 core.num.Usize.MAX)
  if x > i
  then ok (core.result.Result.Err table.decode.BAD)
  else let i1 ← lift (UScalar.cast .Usize x)
       ok (core.result.Result.Ok i1)

/-- [aggregate_verify::table::decode::sections::coef_at]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.coef_at
  {D : Std.Usize} (coefs : Slice (field.E D)) (i : Std.U64) :
  Result (core.result.Result (field.E D) base.Error)
  := do
  if i = 0#u64
  then let e ← field.E.ONE D
       ok (core.result.Result.Ok e)
  else
    let r ← table.decode.ix i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← val - 1#usize
      let i2 := Slice.len coefs
      if i1 < i2
      then let e ← Slice.index_usize coefs i1
           ok (core.result.Result.Ok e)
      else ok (core.result.Result.Err table.decode.BAD)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (field.E D) (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::decode::walk::read_run_coef]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_run_coef
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (coefs : Slice (field.E D)) (given : Bool) :
  Result ((core.result.Result (field.E D) base.Error) × (table.decode.coder.Rd
    S))
  := do
  if given
  then
    let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 33#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if val = 0#u64
      then ok (core.result.Result.Err table.decode.BAD, rd1)
      else let r1 ← table.decode.sections.coef_at coefs val
           ok (r1, rd1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (field.E D) (core.convert.FromSame base.Error) residual
      ok (r1, rd1)
  else let e ← field.E.ONE D
       ok (core.result.Result.Ok e, rd)

/-- [aggregate_verify::table::decode::walk::read_strides]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_strides
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (kind : Std.U64) :
  Result ((core.result.Result (Std.U64 × Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  if kind = 0#u64
  then ok (core.result.Result.Ok (0#u64, 0#u64), rd)
  else
    if kind = 1#u64
    then ok (core.result.Result.Ok (1#u64, 1#u64), rd)
    else
      if kind = 2#u64
      then ok (core.result.Result.Ok (1#u64, 0#u64), rd)
      else
        if kind = 3#u64
        then ok (core.result.Result.Ok (0#u64, 1#u64), rd)
        else
          let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 32#usize
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (r1, rd2) ← table.decode.coder.Rd.v coderSrcInst rd1 32#usize
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (val, val1), rd2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Std.U64 × Std.U64) (core.convert.FromSame base.Error)
                  residual
              ok (r2, rd2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Std.U64 × Std.U64) (core.convert.FromSame base.Error) residual
            ok (r1, rd1)

/-- [aggregate_verify::table::decode::walk::add]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.add
  (a : Std.I64) (b : Std.I64) :
  Result (core.result.Result Std.I64 base.Error)
  := do
  let o ← lift (I64.checked_add a b)
  core.option.Option.ok_or o table.decode.BAD

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Rd<S>}::z]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Rd.z
  {S : Type} (SrcInst : table.decode.coder.Src S)
  (self : table.decode.coder.Rd S) (ch : Std.Usize) :
  Result ((core.result.Result Std.I64 base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, self1) ← table.decode.coder.Rd.v SrcInst self ch
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val >>> 1#i32
    let half ← lift (UScalar.hcast .I64 i)
    let i1 ← lift (val &&& 1#u64)
    if i1 = 0#u64
    then ok (core.result.Result.Ok half, self1)
    else
      let i2 ← -. half
      let half1 ← i2 - 1#i64
      ok (core.result.Result.Ok half1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.I64 (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::table::decode::rows::new_record]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.new_record
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (ch : Std.Usize) (signed : Bool) :
  Result ((core.result.Result (Std.I64 × Std.I64 × Std.I64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  let i ← ch + 1#usize
  let (r, rd1) ← table.decode.coder.Rd.z coderSrcInst rd i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← ch + 2#usize
    let (r1, rd2) ← table.decode.coder.Rd.z coderSrcInst rd1 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if signed
      then
        let i2 ← ch + 3#usize
        let (r2, rd3) ← table.decode.coder.Rd.z coderSrcInst rd2 i2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (val, val1, val2), rd3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
              residual
          ok (r3, rd3)
      else
        let i2 ← ch + 3#usize
        let (r2, rd3) ← table.decode.coder.Rd.v coderSrcInst rd2 i2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i3 ← lift (IScalar.hcast .U64 core.num.I64.MAX)
          if val2 > i3
          then ok (core.result.Result.Err table.decode.BAD, rd3)
          else
            let i4 ← lift (UScalar.hcast .I64 val2)
            ok (core.result.Result.Ok (val, val1, i4), rd3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
              residual
          ok (r3, rd3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
          residual
      ok (r2, rd2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
        residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::rows::to_front]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.rows.to_front_loop.body
  (list : Slice (Std.I64 × Std.I64 × Std.I64)) (i : Std.Usize)
  (out : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) ×
    Std.Usize) (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)))
  := do
  let i1 := Slice.len list
  if k < i1
  then
    let i2 := alloc.vec.Vec.len out
    if i2 < 16#usize
    then
      let out1 ←
        if k != i
        then do
             let t ← Slice.index_usize list k
             alloc.vec.Vec.push out t
        else ok out
      let k1 ← k + 1#usize
      ok (cont (out1, k1))
    else ok (done out)
  else ok (done out)

/-- [aggregate_verify::table::decode::rows::to_front]: loop 0:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.rows.to_front_loop
  (list : Slice (Std.I64 × Std.I64 × Std.I64)) (i : Std.Usize)
  (out : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64))
  := do
  loop
    (fun (out1, k1) => table.decode.rows.to_front_loop.body list i out1 k1)
    (out, k)

/-- [aggregate_verify::table::decode::rows::to_front]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.to_front
  (list : Slice (Std.I64 × Std.I64 × Std.I64))
  (x : (Std.I64 × Std.I64 × Std.I64)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64))
  := do
  let out := alloc.vec.Vec.with_capacity (Std.I64 × Std.I64 × Std.I64) 16#usize
  let out1 ← alloc.vec.Vec.push out x
  table.decode.rows.to_front_loop list i out1 0#usize

/-- [aggregate_verify::table::decode::rows::mtf]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.mtf
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S)
  (list : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) (ch : Std.Usize)
  (signed : Bool) :
  Result ((core.result.Result (Std.I64 × Std.I64 × Std.I64) base.Error) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd ch
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← table.decode.ix val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val1 = 16#usize
      then
        let (r2, rd2) ← table.decode.rows.new_record coderSrcInst rd1 ch signed
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s := alloc.vec.Vec.deref list
          let list1 ← table.decode.rows.to_front s val2 val1
          ok (core.result.Result.Ok val2, rd2, list1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
              residual
          ok (r3, rd2, list)
      else
        let i := alloc.vec.Vec.len list
        if val1 < i
        then
          let x ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I64
              × Std.I64 × Std.I64)) list val1
          let s := alloc.vec.Vec.deref list
          let list1 ← table.decode.rows.to_front s x val1
          ok (core.result.Result.Ok x, rd1, list1)
        else ok (core.result.Result.Err table.decode.BAD, rd1, list)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
          residual
      ok (r2, rd1, list)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
        residual
    ok (r1, rd1, list)

/-- [aggregate_verify::table::decode::walk::read_start]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_start
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (w : table.decode.walk.Walk)
  (before : Slice (Std.I64 × Std.I64 × Std.I64)) (k : Std.Usize) :
  Result ((core.result.Result (Std.I64 × Std.I64 × Std.I64) base.Error) ×
    (table.decode.coder.Rd S) × table.decode.walk.Walk)
  := do
  let i := Slice.len before
  if k < i
  then
    let q ← Slice.index_usize before k
    let (r, rd1, v) ←
      table.decode.rows.mtf coderSrcInst rd w.near 24#usize true
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (i1, i2, i3) := q
      let (i4, i5, i6) := val
      let r1 ← table.decode.walk.add i1 i4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← table.decode.walk.add i2 i5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r3 ← table.decode.walk.add i3 i6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok (val1, val2, val3), rd1,
              { w with near := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame
                base.Error) residual
            ok (r4, rd1, { w with near := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
              residual
          ok (r3, rd1, { w with near := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
            residual
        ok (r2, rd1, { w with near := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
          residual
      ok (r1, rd1, { w with near := v })
  else
    let (r, rd1, v) ←
      table.decode.rows.mtf coderSrcInst rd w.far 28#usize false
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (i1, i2, i3) := val
      let r1 ← table.decode.walk.add w.r0 i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← table.decode.walk.add w.off i2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r3 ← table.decode.walk.add val1 val2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok (val1, val3, i3), rd1,
              { w with far := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame
                base.Error) residual
            ok (r4, rd1, { w with far := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
              residual
          ok (r3, rd1, { w with far := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
            residual
        ok (r2, rd1, { w with far := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
          residual
      ok (r1, rd1, { w with far := v })

/-- [aggregate_verify::table::decode::walk::read_run]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_run
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (w : table.decode.walk.Walk)
  (before : Slice (Std.I64 × Std.I64 × Std.I64)) (k : Std.Usize)
  (coefs : Slice (field.E D)) :
  Result ((core.result.Result ((Array Std.U64 11#usize) × (Std.I64 × Std.I64 ×
    Std.I64)) base.Error) × (table.decode.coder.Rd S) × table.decode.walk.Walk)
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 23#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val > 15#u64
    then ok (core.result.Result.Err table.decode.BAD, rd1, w)
    else
      let i ← val % 8#u64
      if i > 4#u64
      then ok (core.result.Result.Err table.decode.BAD, rd1, w)
      else
        let kind ← val % 8#u64
        let (r1, rd2, w1) ←
          table.decode.walk.read_start coderSrcInst rd1 w before k
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r0, c0, len) := val1
          if r0 < 0#i64
          then ok (core.result.Result.Err table.decode.BAD, rd2, w1)
          else
            if c0 < 0#i64
            then ok (core.result.Result.Err table.decode.BAD, rd2, w1)
            else
              if len < 1#i64
              then ok (core.result.Result.Err table.decode.BAD, rd2, w1)
              else
                let (r2, rd3) ←
                  table.decode.walk.read_strides coderSrcInst rd2 kind
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  let (sr, sc) := val2
                  if (kind = 0#u64) != (len = 1#i64)
                  then ok (core.result.Result.Err table.decode.BAD, rd3, w1)
                  else
                    let (r3, rd4) ←
                      table.decode.walk.read_run_coef coderSrcInst rd3 coefs
                        (val >= 8#u64)
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | core.ops.control_flow.ControlFlow.Continue val3 =>
                      let e ← table.terms.four val3
                      let i1 ← c0 - r0
                      let i2 ← lift (IScalar.hcast .U64 r0)
                      let i3 ← lift (IScalar.hcast .U64 c0)
                      let i4 ← lift (IScalar.hcast .U64 len)
                      let i5 ← Array.index_usize e 0#usize
                      let i6 ← Array.index_usize e 1#usize
                      let i7 ← Array.index_usize e 2#usize
                      let i8 ← Array.index_usize e 3#usize
                      ok (core.result.Result.Ok
                        (Array.make 11#usize [
                           0#u64, 0#u64, i2, sr, i3, sc, i4, i5, i6, i7, i8
                           ], val1), rd4, { w1 with r0, off := i1 })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r4 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          ((Array Std.U64 11#usize) × (Std.I64 × Std.I64 ×
                          Std.I64)) (core.convert.FromSame base.Error) residual
                      ok (r4, rd4, w1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      ((Array Std.U64 11#usize) × (Std.I64 × Std.I64 ×
                      Std.I64)) (core.convert.FromSame base.Error) residual
                  ok (r3, rd3, w1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((Array Std.U64 11#usize) × (Std.I64 × Std.I64 × Std.I64))
              (core.convert.FromSame base.Error) residual
          ok (r2, rd2, w1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U64 11#usize) × (Std.I64 × Std.I64 × Std.I64))
        (core.convert.FromSame base.Error) residual
    ok (r1, rd1, w)

/-- [aggregate_verify::table::decode::walk::for_types]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.walk.for_types_loop.body
  (set : Slice Std.U64) (max_terms : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U64 11#usize))
  (key : Array Std.U64 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 11#usize)) × (Array Std.U64 11#usize)) ((core.result.Result Unit
    base.Error) × (alloc.vec.Vec (Array Std.U64 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), keys))
  | some i =>
    let i1 := alloc.vec.Vec.len keys
    if i1 >= max_terms
    then ok (done (core.result.Result.Err table.decode.BAD, keys))
    else
      let i2 ← Slice.index_usize set i
      let key1 ← Array.update key 0#usize i2
      let keys1 ← alloc.vec.Vec.push keys key1
      ok (cont (iter1, keys1, key1))

/-- [aggregate_verify::table::decode::walk::for_types]: loop 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.walk.for_types_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U64 11#usize)) (set : Slice Std.U64)
  (key : Array Std.U64 11#usize) (max_terms : Std.Usize) :
  Result ((core.result.Result Unit base.Error) × (alloc.vec.Vec (Array Std.U64
    11#usize)))
  := do
  loop
    (fun (iter1, keys1, key1) => table.decode.walk.for_types_loop.body set
      max_terms iter1 keys1 key1)
    (iter, keys, key)

/-- [aggregate_verify::table::decode::walk::for_types]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.for_types
  (keys : alloc.vec.Vec (Array Std.U64 11#usize)) (set : Slice Std.U64)
  (key : Array Std.U64 11#usize) (max_terms : Std.Usize) :
  Result ((core.result.Result Unit base.Error) × (alloc.vec.Vec (Array Std.U64
    11#usize)))
  := do
  let i := Slice.len set
  table.decode.walk.for_types_loop { start := 0#usize, «end» := i } keys set
    key max_terms

/-- [aggregate_verify::table::decode::walk::read_keyed_run]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_keyed_run
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (w : table.decode.walk.Walk)
  (p : ((Slice (Std.I64 × Std.I64 × Std.I64)) × Std.Usize)) (tpl : Std.U32)
  (t : ((Slice Std.U64) × (Slice (field.E D)) × Std.Usize)) :
  Result ((core.result.Result (Std.I64 × Std.I64 × Std.I64) base.Error) ×
    (table.decode.coder.Rd S) × table.decode.walk.Walk)
  := do
  let (before, k) := p
  let (set, coefs, max_terms) := t
  let (r, rd1, w1) ←
    table.decode.walk.read_run coderSrcInst rd w before k coefs
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (key, start) := val
    let i ← lift (UScalar.cast .U64 tpl)
    let key1 ← Array.update key 1#usize i
    let (r1, v) ← table.decode.walk.for_types w1.keys set key1 max_terms
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok start, rd1, { w1 with keys := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
          residual
      ok (r2, rd1, { w1 with keys := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.I64 × Std.I64 × Std.I64) (core.convert.FromSame base.Error)
        residual
    ok (r1, rd1, w1)

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Rd<S>}::count]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Rd.count
  {S : Type} (SrcInst : table.decode.coder.Src S)
  (self : table.decode.coder.Rd S) (ch : Std.Usize) :
  Result ((core.result.Result Std.Usize base.Error) × (table.decode.coder.Rd
    S))
  := do
  let (r, self1) ← table.decode.coder.Rd.v SrcInst self ch
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .U128 val)
    let i1 ← SrcInst.left self1.s
    let i2 ← lift (UScalar.cast .U128 i1)
    if i > i2
    then ok (core.result.Result.Err table.decode.BAD, self1)
    else let r1 ← table.decode.ix val
         ok (r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::table::decode::walk::read_block]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.walk.read_block_loop.body
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (before : Slice (Std.I64 × Std.I64 × Std.I64)) (tpl : Std.U32)
  (max_terms : Std.Usize) (sets : Slice (alloc.vec.Vec Std.U64))
  (coefs : Slice (field.E D)) (si : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (w : table.decode.walk.Walk)
  (block : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × table.decode.walk.Walk × (alloc.vec.Vec
    (Std.I64 × Std.I64 × Std.I64))) ((core.result.Result (alloc.vec.Vec
    (Std.I64 × Std.I64 × Std.I64)) base.Error) × (table.decode.coder.Rd S) ×
    table.decode.walk.Walk))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok block, rd, w))
  | some k =>
    let v ← Slice.index_usize sets si
    let s := alloc.vec.Vec.deref v
    let (r, rd1, w1) ←
      table.decode.walk.read_keyed_run coderSrcInst rd w (before, k) tpl (s,
        coefs, max_terms)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let block1 ← alloc.vec.Vec.push block val
      ok (cont (iter1, rd1, w1, block1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, rd1, w1))

/-- [aggregate_verify::table::decode::walk::read_block]: loop 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.walk.read_block_loop
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (w : table.decode.walk.Walk) (before : Slice (Std.I64 × Std.I64 × Std.I64))
  (tpl : Std.U32) (max_terms : Std.Usize)
  (sets : Slice (alloc.vec.Vec Std.U64)) (coefs : Slice (field.E D))
  (si : Std.Usize) (block : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) :
  Result ((core.result.Result (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64))
    base.Error) × (table.decode.coder.Rd S) × table.decode.walk.Walk)
  := do
  loop
    (fun (iter1, rd1, w1, block1) => table.decode.walk.read_block_loop.body
      coderSrcInst before tpl max_terms sets coefs si iter1 rd1 w1 block1)
    (iter, rd, w, block)

/-- [aggregate_verify::table::decode::walk::read_block]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_block
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (w : table.decode.walk.Walk)
  (before : Slice (Std.I64 × Std.I64 × Std.I64)) (tpl : Std.U32)
  (t : ((Slice (alloc.vec.Vec Std.U64)) × (Slice (field.E D)) × Std.Usize)) :
  Result ((core.result.Result (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64))
    base.Error) × (table.decode.coder.Rd S) × table.decode.walk.Walk)
  := do
  let (sets, coefs, max_terms) := t
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 21#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← table.decode.ix val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := Slice.len sets
      if val1 >= i
      then ok (core.result.Result.Err table.decode.BAD, rd1, w)
      else
        let (r2, rd2) ← table.decode.coder.Rd.count coderSrcInst rd1 22#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          table.decode.walk.read_block_loop coderSrcInst
            { start := 0#usize, «end» := val2 } rd2 w before tpl max_terms sets
            coefs val1 (alloc.vec.Vec.new (Std.I64 × Std.I64 × Std.I64))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64))
              (core.convert.FromSame base.Error) residual
          ok (r3, rd2, w)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) (core.convert.FromSame
          base.Error) residual
      ok (r2, rd1, w)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) (core.convert.FromSame
        base.Error) residual
    ok (r1, rd1, w)

/-- [aggregate_verify::table::decode::walk::read_blocks]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.walk.read_blocks_loop.body
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (tpl : Std.U32) (max_terms : Std.Usize)
  (sets : Slice (alloc.vec.Vec Std.U64)) (coefs : Slice (field.E D))
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (w : table.decode.walk.Walk)
  (before : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × table.decode.walk.Walk × (alloc.vec.Vec
    (Std.I64 × Std.I64 × Std.I64))) ((core.result.Result Unit base.Error) ×
    (table.decode.coder.Rd S) × table.decode.walk.Walk))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), rd, w))
  | some _ =>
    let s := alloc.vec.Vec.deref before
    let (r, rd1, w1) ←
      table.decode.walk.read_block coderSrcInst rd w s tpl (sets, coefs,
        max_terms)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, rd1, w1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual
      ok (done (r1, rd1, w1))

/-- [aggregate_verify::table::decode::walk::read_blocks]: loop 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.walk.read_blocks_loop
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (w : table.decode.walk.Walk) (tpl : Std.U32) (max_terms : Std.Usize)
  (sets : Slice (alloc.vec.Vec Std.U64)) (coefs : Slice (field.E D))
  (before : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)) :
  Result ((core.result.Result Unit base.Error) × (table.decode.coder.Rd S) ×
    table.decode.walk.Walk)
  := do
  loop
    (fun (iter1, rd1, w1, before1) => table.decode.walk.read_blocks_loop.body
      coderSrcInst tpl max_terms sets coefs iter1 rd1 w1 before1)
    (iter, rd, w, before)

/-- [aggregate_verify::table::decode::walk::read_blocks]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
def _root_.aggregate_verify.table.decode.walk.read_blocks
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (w : table.decode.walk.Walk) (tpl : Std.U32)
  (t : ((Slice (alloc.vec.Vec Std.U64)) × (Slice (field.E D)) × Std.Usize)) :
  Result ((core.result.Result Unit base.Error) × (table.decode.coder.Rd S) ×
    table.decode.walk.Walk)
  := do
  let (sets, coefs, max_terms) := t
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 20#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len sets
    if val > i
    then ok (core.result.Result.Err table.decode.BAD, rd1, w)
    else
      table.decode.walk.read_blocks_loop coderSrcInst
        { start := 0#usize, «end» := val } rd1 w tpl max_terms sets coefs
        (alloc.vec.Vec.new (Std.I64 × Std.I64 × Std.I64))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame base.Error) residual
    ok (r1, rd1, w)

/-- [aggregate_verify::table::decode::walk::read_terms]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.walk.read_terms_loop.body
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (sets : Slice (alloc.vec.Vec Std.U64)) (coefs : Slice (field.E D))
  (max_terms : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rd : table.decode.coder.Rd S) (w : table.decode.walk.Walk) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × table.decode.walk.Walk) ((core.result.Result
    (alloc.vec.Vec (Array Std.U64 11#usize)) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok w.keys, rd))
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let (r, rd1, w1) ←
      table.decode.walk.read_blocks coderSrcInst rd w i (sets, coefs,
        max_terms)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, rd1, w1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array Std.U64 11#usize)) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::walk::read_terms]: loop 0:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.walk.read_terms_loop
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (sets : Slice (alloc.vec.Vec Std.U64)) (coefs : Slice (field.E D))
  (max_terms : Std.Usize) (w : table.decode.walk.Walk) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 11#usize))
    base.Error) × (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, w1) => table.decode.walk.read_terms_loop.body
      coderSrcInst sets coefs max_terms iter1 rd1 w1)
    (iter, rd, w)

/-- [aggregate_verify::table::decode::walk::read_terms]:
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
@[reducible]
def _root_.aggregate_verify.table.decode.walk.read_terms
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (nt : Std.Usize)
  (sets : Slice (alloc.vec.Vec Std.U64)) (coefs : Slice (field.E D))
  (max_terms : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 11#usize))
    base.Error) × (table.decode.coder.Rd S))
  := do
  table.decode.walk.read_terms_loop coderSrcInst
    { start := 0#usize, «end» := nt } rd sets coefs max_terms
    {
      keys := (alloc.vec.Vec.new (Array Std.U64 11#usize)),
      near := (alloc.vec.Vec.new (Std.I64 × Std.I64 × Std.I64)),
      far := (alloc.vec.Vec.new (Std.I64 × Std.I64 × Std.I64)),
      r0 := 0#i64,
      off := 0#i64
    }

/-- [aggregate_verify::table::decode::rows::following]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.following
  (last : Option Std.U64) (ch : Std.U64) :
  Result (core.result.Result Std.U64 base.Error)
  := do
  match last with
  | none => ok (core.result.Result.Ok ch)
  | some k =>
    if ch = 0#u64
    then ok (core.result.Result.Err table.decode.BAD)
    else
      let o ← lift (U64.checked_add k ch)
      core.option.Option.ok_or o table.decode.BAD

/-- [aggregate_verify::table::decode::sections::read_following]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_following
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (last : Option Std.U64) (context : Std.Usize)
  (bound : Std.Usize) :
  Result ((core.result.Result Std.U64 base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd context
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← table.decode.rows.following last val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (UScalar.cast .U64 bound)
      if val1 >= i
      then ok (core.result.Result.Err table.decode.BAD, rd1)
      else ok (core.result.Result.Ok val1, rd1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U64 (core.convert.FromSame base.Error) residual
      ok (r2, rd1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_set]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_set_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S) (ntypes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (set : alloc.vec.Vec Std.U64) (last : Option Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec Std.U64) × (Option Std.U64))
    ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok set, rd))
  | some _ =>
    let (r, rd1) ←
      table.decode.sections.read_following coderSrcInst rd last 19#usize ntypes
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let set1 ← alloc.vec.Vec.push set val
      ok (cont (iter1, rd1, set1, some val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_set]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_set_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (ntypes : Std.Usize) (set : alloc.vec.Vec Std.U64) (last : Option Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, set1, last1) => table.decode.sections.read_set_loop.body
      coderSrcInst ntypes iter1 rd1 set1 last1)
    (iter, rd, set, last)

/-- [aggregate_verify::table::decode::sections::read_set]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_set
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (ntypes : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 18#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = 0#usize
    then ok (core.result.Result.Err table.decode.BAD, rd1)
    else
      if val > ntypes
      then ok (core.result.Result.Err table.decode.BAD, rd1)
      else
        let set := alloc.vec.Vec.with_capacity Std.U64 val
        table.decode.sections.read_set_loop coderSrcInst
          { start := 0#usize, «end» := val } rd1 ntypes set none
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_sets]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_sets_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S) (ntypes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (sets : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64)) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok sets, rd))
  | some _ =>
    let (r, rd1) ← table.decode.sections.read_set coderSrcInst rd ntypes
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let sets1 ← alloc.vec.Vec.push sets val
      ok (cont (iter1, rd1, sets1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U64)) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_sets]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_sets_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (ntypes : Std.Usize) (sets : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
    base.Error) × (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, sets1) => table.decode.sections.read_sets_loop.body
      coderSrcInst ntypes iter1 rd1 sets1)
    (iter, rd, sets)

/-- [aggregate_verify::table::decode::sections::read_sets]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_sets
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (ntypes : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
    base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 18#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sets := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) val
    table.decode.sections.read_sets_loop coderSrcInst
      { start := 0#usize, «end» := val } rd1 ntypes sets
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U64)) (core.convert.FromSame
        base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::entries_of]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.entries_of_loop.body
  {D : Std.Usize} (placed : Slice (Array Std.U64 5#usize))
  (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8 × Std.U8 × (field.E D)))) (alloc.vec.Vec (Std.U8 × Std.U8
    × Std.U8 × (field.E D))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some i =>
    let a ← Slice.index_usize placed i
    let p ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize placed i
    let a2 ← Array.index_usize a1 1#usize
    let a3 ← Slice.index_usize placed i
    let b ← Array.index_usize a3 2#usize
    let a4 ← Slice.index_usize placed i
    let c ← Array.index_usize a4 3#usize
    let a5 ← Slice.index_usize placed i
    let d ← Array.index_usize a5 4#usize
    let i1 ← p / 4096#u64
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← p / 64#u64
    let i4 ← i3 % 64#u64
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← p % 64#u64
    let i7 ← lift (UScalar.cast .U8 i6)
    let e ← table.terms.from_four D (Array.make 4#usize [ a2, b, c, d ])
    let entries1 ← alloc.vec.Vec.push entries (i2, i5, i7, e)
    ok (cont (iter1, entries1))

/-- [aggregate_verify::table::decode::sections::entries_of]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.entries_of_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (placed : Slice (Array Std.U64 5#usize))
  (entries : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D))) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  := do
  loop
    (fun (iter1, entries1) => table.decode.sections.entries_of_loop.body placed
      iter1 entries1)
    (iter, entries)

/-- [aggregate_verify::table::decode::sections::entries_of]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.entries_of
  (D : Std.Usize) (placed : Slice (Array Std.U64 5#usize)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  := do
  let i := Slice.len placed
  let entries :=
    alloc.vec.Vec.with_capacity (Std.U8 × Std.U8 × Std.U8 × (field.E D)) i
  let i1 := Slice.len placed
  table.decode.sections.entries_of_loop { start := 0#usize, «end» := i1 }
    placed entries

/-- [aggregate_verify::table::decode::spend]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.spend
  (left : Std.U64) (n : Std.Usize) :
  Result ((core.result.Result Unit base.Error) × Std.U64)
  := do
  let i ← lift (UScalar.cast .U64 n)
  if i > left
  then ok (core.result.Result.Err table.decode.BAD, left)
  else
    let i1 ← lift (UScalar.cast .U64 n)
    let left1 ← left - i1
    ok (core.result.Result.Ok (), left1)

/-- [aggregate_verify::table::decode::sections::place_row]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.place_row_loop.body
  {D : Std.Usize} (pat : Slice (Std.U64 × (field.E D))) («at» : Std.U64)
  (shift : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 5#usize))) ((core.result.Result Unit base.Error) × (alloc.vec.Vec
    (Array Std.U64 5#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), out))
  | some i =>
    let (c, _) ← Slice.index_usize pat i
    let (_, e) ← Slice.index_usize pat i
    if c >= 64#u64
    then ok (done (core.result.Result.Err table.decode.BAD, out))
    else
      let i1 ← 64#u64 - c
      if shift >= i1
      then ok (done (core.result.Result.Err table.decode.BAD, out))
      else
        let w ← table.terms.four e
        let i2 ← «at» + shift
        let i3 ← i2 + c
        let i4 ← Array.index_usize w 0#usize
        let i5 ← Array.index_usize w 1#usize
        let i6 ← Array.index_usize w 2#usize
        let i7 ← Array.index_usize w 3#usize
        let out1 ←
          alloc.vec.Vec.push out (Array.make 5#usize [ i3, i4, i5, i6, i7 ] :
            Array Std.U64 5#usize)
        ok (cont (iter1, out1))

/-- [aggregate_verify::table::decode::sections::place_row]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.place_row_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 5#usize))
  (pat : Slice (Std.U64 × (field.E D))) («at» : Std.U64) (shift : Std.U64) :
  Result ((core.result.Result Unit base.Error) × (alloc.vec.Vec (Array Std.U64
    5#usize)))
  := do
  loop
    (fun (iter1, out1) => table.decode.sections.place_row_loop.body pat «at»
      shift iter1 out1)
    (iter, out)

/-- [aggregate_verify::table::decode::sections::place_row]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.place_row
  {D : Std.Usize} (out : alloc.vec.Vec (Array Std.U64 5#usize))
  (pat : Slice (Std.U64 × (field.E D))) («at» : Std.U64) (shift : Std.U64) :
  Result ((core.result.Result Unit base.Error) × (alloc.vec.Vec (Array Std.U64
    5#usize)))
  := do
  let i := Slice.len pat
  table.decode.sections.place_row_loop { start := 0#usize, «end» := i } out pat
    «at» shift

/-- [aggregate_verify::table::decode::sections::place_rows]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.place_rows_loop.body
  {D : Std.Usize} (i : Std.U32) (v : alloc.vec.Vec (Array Std.U64 3#usize))
  (pats : Slice (alloc.vec.Vec (Std.U64 × (field.E D))))
  (iter : core.ops.range.Range Std.Usize) (room : Std.U64) (budget : Std.U64)
  (out : alloc.vec.Vec (Array Std.U64 5#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64 ×
    (alloc.vec.Vec (Array Std.U64 5#usize))) ((core.result.Result
    (alloc.vec.Vec (Array Std.U64 5#usize)) base.Error) × Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, room, budget))
  | some i1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        3#usize)) v i1
    let key ← Array.index_usize a 0#usize
    let pat ← Array.index_usize a 1#usize
    let shift ← Array.index_usize a 2#usize
    let i2 ← key / 4#u64
    let i3 ← 1#u64 <<< i
    if i2 >= i3
    then ok (done (core.result.Result.Err table.decode.BAD, room, budget))
    else
      let i4 := Slice.len pats
      let i5 ← lift (UScalar.cast .U64 i4)
      if pat >= i5
      then ok (done (core.result.Result.Err table.decode.BAD, room, budget))
      else
        let i6 ← lift (UScalar.cast .Usize pat)
        let pat1 ← Slice.index_usize pats i6
        let i7 := alloc.vec.Vec.len pat1
        let (r, room1) ← table.decode.spend room i7
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i8 := alloc.vec.Vec.len pat1
          let (r1, budget1) ← table.decode.spend budget i8
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s := alloc.vec.Vec.deref pat1
            let i9 ← key % 4#u64
            let i10 ← 4096#u64 * i9
            let i11 ← key / 4#u64
            let i12 ← 64#u64 * i11
            let i13 ← i10 + i12
            let (r2, out1) ← table.decode.sections.place_row out s i13 shift
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (cont (iter1, room1, budget1, out1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (Array Std.U64 5#usize))
                  (core.convert.FromSame base.Error) residual
              ok (done (r3, room1, budget1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (Array Std.U64 5#usize)) (core.convert.FromSame
                base.Error) residual
            ok (done (r2, room1, budget1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (Array Std.U64 5#usize)) (core.convert.FromSame
              base.Error) residual
          ok (done (r1, room1, budget))

/-- [aggregate_verify::table::decode::sections::place_rows]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.place_rows_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec (Array Std.U64 3#usize))
  (pats : Slice (alloc.vec.Vec (Std.U64 × (field.E D)))) (room : Std.U64)
  (budget : Std.U64) (out : alloc.vec.Vec (Array Std.U64 5#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 5#usize))
    base.Error) × Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, room1, budget1, out1) =>
      table.decode.sections.place_rows_loop.body i v pats iter1 room1 budget1
      out1)
    (iter, room, budget, out)

/-- [aggregate_verify::table::decode::sections::place_rows]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.place_rows
  {D : Std.Usize} (t : (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
  (pats : Slice (alloc.vec.Vec (Std.U64 × (field.E D)))) (room : Std.U64)
  (budget : Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 5#usize))
    base.Error) × Std.U64 × Std.U64)
  := do
  let (i, v) := t
  let i1 := alloc.vec.Vec.len v
  table.decode.sections.place_rows_loop { start := 0#usize, «end» := i1 } i v
    pats room budget (alloc.vec.Vec.new (Array Std.U64 5#usize))

/-- [aggregate_verify::table::decode::sections::repeats]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.repeats_loop.body
  {N : Std.Usize} (v : Slice (Array Std.U64 N)) (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 := Slice.len v
  if i < i1
  then
    let i2 ← i - 1#usize
    let a ← Slice.index_usize v i2
    let i3 ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize v i
    let i4 ← Array.index_usize a1 0#usize
    if i3 != i4
    then let i5 ← i + 1#usize
         ok (cont i5)
    else ok (done i)
  else ok (done i)

/-- [aggregate_verify::table::decode::sections::repeats]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.repeats_loop
  {N : Std.Usize} (v : Slice (Array Std.U64 N)) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => table.decode.sections.repeats_loop.body v i1)
    i

/-- [aggregate_verify::table::decode::sections::repeats]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.repeats
  {N : Std.Usize} (v : Slice (Array Std.U64 N)) : Result Bool := do
  let i ← table.decode.sections.repeats_loop v 1#usize
  let i1 := Slice.len v
  ok (i < i1)

/-- [aggregate_verify::table::decode::sections::built_templates]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.built_templates_loop.body
  {D : Std.Usize}
  (trows : Slice (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
  (pats : Slice (alloc.vec.Vec (Std.U64 × (field.E D))))
  (iter : core.ops.range.Range Std.Usize) (room : Std.U64) (budget : Std.U64)
  (templates : alloc.vec.Vec (table.terms.Template D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64 ×
    (alloc.vec.Vec (table.terms.Template D))) ((core.result.Result
    (alloc.vec.Vec (table.terms.Template D)) base.Error) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok templates, budget))
  | some j =>
    let p ← Slice.index_usize trows j
    let (r, room1, budget1) ←
      table.decode.sections.place_rows p pats room budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let val1 ← table.terms.sort_keys val
      let b ← alloc.vec.Vec.is_empty Global val1
      if b
      then ok (done (core.result.Result.Err table.decode.BAD, budget1))
      else
        let s := alloc.vec.Vec.deref val1
        let b1 ← table.decode.sections.repeats s
        if b1
        then ok (done (core.result.Result.Err table.decode.BAD, budget1))
        else
          let (i, _) ← Slice.index_usize trows j
          let s1 := alloc.vec.Vec.deref val1
          let v ← table.decode.sections.entries_of D s1
          let templates1 ←
            alloc.vec.Vec.push templates ({ rb := i, entries := v } :
              table.terms.Template D)
          ok (cont (iter1, room1, budget1, templates1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (table.terms.Template D)) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, budget1))

/-- [aggregate_verify::table::decode::sections::built_templates]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.built_templates_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (trows : Slice (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
  (pats : Slice (alloc.vec.Vec (Std.U64 × (field.E D)))) (room : Std.U64)
  (budget : Std.U64) (templates : alloc.vec.Vec (table.terms.Template D)) :
  Result ((core.result.Result (alloc.vec.Vec (table.terms.Template D))
    base.Error) × Std.U64)
  := do
  loop
    (fun (iter1, room1, budget1, templates1) =>
      table.decode.sections.built_templates_loop.body trows pats iter1 room1
      budget1 templates1)
    (iter, room, budget, templates)

/-- [aggregate_verify::table::decode::sections::built_templates]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.built_templates
  {D : Std.Usize}
  (trows : Slice (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
  (pats : Slice (alloc.vec.Vec (Std.U64 × (field.E D)))) (room : Std.U64)
  (budget : Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec (table.terms.Template D))
    base.Error) × Std.U64)
  := do
  let i := Slice.len trows
  let templates := alloc.vec.Vec.with_capacity (table.terms.Template D) i
  let i1 := Slice.len trows
  table.decode.sections.built_templates_loop { start := 0#usize, «end» := i1 }
    trows pats room budget templates

/-- [aggregate_verify::table::decode::sections::keep]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.keep_loop.body
  (base1 : Slice (Array Std.U64 3#usize)) (drop : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) (d : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let i1 := Slice.len drop
    if d < i1
    then
      let i2 ← Slice.index_usize drop d
      let i3 ← lift (UScalar.cast .U64 i)
      if i2 = i3
      then let d1 ← d + 1#usize
           ok (cont (iter1, rows, d1))
      else
        let a ← Slice.index_usize base1 i
        let rows1 ← alloc.vec.Vec.push rows a
        ok (cont (iter1, rows1, d))
    else
      let a ← Slice.index_usize base1 i
      let rows1 ← alloc.vec.Vec.push rows a
      ok (cont (iter1, rows1, d))

/-- [aggregate_verify::table::decode::sections::keep]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.keep_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize))
  (base1 : Slice (Array Std.U64 3#usize)) (drop : Slice Std.U64)
  (d : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 3#usize))
  := do
  loop
    (fun (iter1, rows1, d1) => table.decode.sections.keep_loop.body base1 drop
      iter1 rows1 d1)
    (iter, rows, d)

/-- [aggregate_verify::table::decode::sections::keep]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.keep
  (rows : alloc.vec.Vec (Array Std.U64 3#usize))
  (base1 : Slice (Array Std.U64 3#usize)) (drop : Slice Std.U64) :
  Result (alloc.vec.Vec (Array Std.U64 3#usize))
  := do
  let i := Slice.len base1
  table.decode.sections.keep_loop { start := 0#usize, «end» := i } rows base1
    drop 0#usize

/-- [aggregate_verify::table::decode::sections::read_dropped]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_dropped_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S) (nbase : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (drop : alloc.vec.Vec Std.U64) (last : Option Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec Std.U64) × (Option Std.U64))
    ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok drop, rd))
  | some _ =>
    let (r, rd1) ←
      table.decode.sections.read_following coderSrcInst rd last 17#usize nbase
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let drop1 ← alloc.vec.Vec.push drop val
      ok (cont (iter1, rd1, drop1, some val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_dropped]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_dropped_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (nbase : Std.Usize) (drop : alloc.vec.Vec Std.U64) (last : Option Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, drop1, last1) =>
      table.decode.sections.read_dropped_loop.body coderSrcInst nbase iter1 rd1
      drop1 last1)
    (iter, rd, drop, last)

/-- [aggregate_verify::table::decode::sections::read_dropped]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_dropped
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (nbase : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 16#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    table.decode.sections.read_dropped_loop coderSrcInst
      { start := 0#usize, «end» := val } rd1 nbase (alloc.vec.Vec.new Std.U64)
      none
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::rows::progression]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.rows.progression_loop.body
  (pat : Std.U64) (lim : Std.U64) (step : Std.U64) (sstep : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) (k : Std.U64) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × Std.U64 × Std.I64) ((core.result.Result Std.U64
    base.Error) × (alloc.vec.Vec (Array Std.U64 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok k, rows))
  | some j =>
    if j > 0#usize
    then
      let o1 ← lift (U64.checked_add k step)
      let r ← core.option.Option.ok_or o1 table.decode.BAD
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o2 ← lift (I64.checked_add s sstep)
        let r1 ← core.option.Option.ok_or o2 table.decode.BAD
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          if val >= lim
          then ok (done (core.result.Result.Err table.decode.BAD, rows))
          else
            if val1 < 0#i64
            then ok (done (core.result.Result.Err table.decode.BAD, rows))
            else
              if val1 >= 64#i64
              then ok (done (core.result.Result.Err table.decode.BAD, rows))
              else
                let i ← lift (IScalar.hcast .U64 val1)
                let rows1 ←
                  alloc.vec.Vec.push rows (Array.make 3#usize [ val, pat, i ] :
                    Array Std.U64 3#usize)
                ok (cont (iter1, rows1, val, val1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.U64 (core.convert.FromSame base.Error) residual
          ok (done (r2, rows))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.U64 (core.convert.FromSame base.Error) residual
        ok (done (r1, rows))
    else
      if k >= lim
      then ok (done (core.result.Result.Err table.decode.BAD, rows))
      else
        if s < 0#i64
        then ok (done (core.result.Result.Err table.decode.BAD, rows))
        else
          if s >= 64#i64
          then ok (done (core.result.Result.Err table.decode.BAD, rows))
          else
            let i ← lift (IScalar.hcast .U64 s)
            let rows1 ←
              alloc.vec.Vec.push rows (Array.make 3#usize [ k, pat, i ] : Array
                Std.U64 3#usize)
            ok (cont (iter1, rows1, k, s))

/-- [aggregate_verify::table::decode::rows::progression]: loop 0:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.rows.progression_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) (pat : Std.U64)
  (lim : Std.U64) (step : Std.U64) (sstep : Std.I64) (k : Std.U64)
  (s : Std.I64) :
  Result ((core.result.Result Std.U64 base.Error) × (alloc.vec.Vec (Array
    Std.U64 3#usize)))
  := do
  loop
    (fun (iter1, rows1, k1, s1) => table.decode.rows.progression_loop.body pat
      lim step sstep iter1 rows1 k1 s1)
    (iter, rows, k, s)

/-- [aggregate_verify::table::decode::rows::progression]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.progression
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) (cnt : Std.Usize)
  (pat : Std.U64) (lim : Std.U64) (p : (Std.U64 × Std.U64))
  (p1 : (Std.I64 × Std.I64)) :
  Result ((core.result.Result Std.U64 base.Error) × (alloc.vec.Vec (Array
    Std.U64 3#usize)))
  := do
  let (k0, step) := p
  let (s0, sstep) := p1
  table.decode.rows.progression_loop { start := 0#usize, «end» := cnt } rows
    pat lim step sstep k0 s0

/-- [aggregate_verify::table::decode::rows::read_row]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.read_row
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (rows : alloc.vec.Vec (Array Std.U64 3#usize))
  (key : Option Std.U64) (n : Std.Usize) (npat : Std.Usize) (lim : Std.U64) :
  Result ((core.result.Result Std.U64 base.Error) × (table.decode.coder.Rd S) ×
    (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 11#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (val &&& 1#u64)
    if i = 0#u64
    then
      let i1 ← val >>> 1#i32
      let r1 ← table.decode.rows.following key i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, rd2) ← table.decode.coder.Rd.v coderSrcInst rd1 12#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r3, rd3) ← table.decode.coder.Rd.v coderSrcInst rd2 13#usize
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let i2 ← lift (UScalar.cast .U64 npat)
            if val2 >= i2
            then ok (core.result.Result.Err table.decode.BAD, rd3, rows)
            else
              if val1 >= lim
              then ok (core.result.Result.Err table.decode.BAD, rd3, rows)
              else
                if val3 >= 64#u64
                then ok (core.result.Result.Err table.decode.BAD, rd3, rows)
                else
                  let rows1 ←
                    alloc.vec.Vec.push rows
                      (Array.make 3#usize [ val1, val2, val3 ] : Array Std.U64
                      3#usize)
                  ok (core.result.Result.Ok val1, rd3, rows1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Std.U64 (core.convert.FromSame base.Error) residual
            ok (r4, rd3, rows)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Std.U64 (core.convert.FromSame base.Error) residual
          ok (r3, rd2, rows)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.U64 (core.convert.FromSame base.Error) residual
        ok (r2, rd1, rows)
    else
      let i1 ← val >>> 1#i32
      let r1 ← table.decode.ix i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        if val1 < 3#usize
        then ok (core.result.Result.Err table.decode.BAD, rd1, rows)
        else
          let i2 := alloc.vec.Vec.len rows
          let i3 ← n - i2
          if val1 > i3
          then ok (core.result.Result.Err table.decode.BAD, rd1, rows)
          else
            let (r2, rd2) ← table.decode.coder.Rd.v coderSrcInst rd1 11#usize
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let r3 ← table.decode.rows.following key val2
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let (r4, rd3) ←
                  table.decode.coder.Rd.v coderSrcInst rd2 12#usize
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let (r5, rd4) ←
                    table.decode.coder.Rd.v coderSrcInst rd3 13#usize
                  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                  match cf5 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let (r6, rd5) ←
                      table.decode.coder.Rd.v coderSrcInst rd4 14#usize
                    let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                    match cf6 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      let (r7, rd6) ←
                        table.decode.coder.Rd.z coderSrcInst rd5 15#usize
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue val7 =>
                        let i4 ← lift (UScalar.cast .U64 npat)
                        if val4 >= i4
                        then
                          ok (core.result.Result.Err table.decode.BAD, rd6,
                            rows)
                        else
                          if val6 = 0#u64
                          then
                            ok (core.result.Result.Err table.decode.BAD, rd6,
                              rows)
                          else
                            if val5 >= 64#u64
                            then
                              ok (core.result.Result.Err table.decode.BAD, rd6,
                                rows)
                            else
                              let i5 ← lift (UScalar.hcast .I64 val5)
                              let (r8, rows1) ←
                                table.decode.rows.progression rows val1 val4
                                  lim (val3, val6) (i5, val7)
                              ok (r8, rd6, rows1)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r8 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Std.U64 (core.convert.FromSame base.Error) residual
                        ok (r8, rd6, rows)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r7 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Std.U64 (core.convert.FromSame base.Error) residual
                      ok (r7, rd5, rows)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r6 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Std.U64 (core.convert.FromSame base.Error) residual
                    ok (r6, rd4, rows)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r5 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Std.U64 (core.convert.FromSame base.Error) residual
                  ok (r5, rd3, rows)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Std.U64 (core.convert.FromSame base.Error) residual
                ok (r4, rd2, rows)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Std.U64 (core.convert.FromSame base.Error) residual
              ok (r3, rd2, rows)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.U64 (core.convert.FromSame base.Error) residual
        ok (r2, rd1, rows)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame base.Error) residual
    ok (r1, rd1, rows)

/-- [aggregate_verify::table::decode::rows::read_rows]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.rows.read_rows_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S) (npat : Std.Usize)
  (n : Std.Usize) (lim : Std.U64) (rd : table.decode.coder.Rd S)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) (key : Option Std.U64) :
  Result (ControlFlow ((table.decode.coder.Rd S) × (alloc.vec.Vec (Array
    Std.U64 3#usize)) × (Option Std.U64)) ((core.result.Result (alloc.vec.Vec
    (Array Std.U64 3#usize)) base.Error) × (table.decode.coder.Rd S)))
  := do
  let i := alloc.vec.Vec.len rows
  if i < n
  then
    let (r, rd1, rows1) ←
      table.decode.rows.read_row coderSrcInst rd rows key n npat lim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (rd1, rows1, some val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array Std.U64 3#usize)) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, rd1))
  else ok (done (core.result.Result.Ok rows, rd))

/-- [aggregate_verify::table::decode::rows::read_rows]: loop 0:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.rows.read_rows_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (npat : Std.Usize) (n : Std.Usize)
  (lim : Std.U64) (rows : alloc.vec.Vec (Array Std.U64 3#usize))
  (key : Option Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 3#usize))
    base.Error) × (table.decode.coder.Rd S))
  := do
  loop
    (fun (rd1, rows1, key1) => table.decode.rows.read_rows_loop.body
      coderSrcInst npat n lim rd1 rows1 key1)
    (rd, rows, key)

/-- [aggregate_verify::table::decode::rows::read_rows]:
    Source: 'aggregate/verify/src/table/decode/rows.rs' -/
def _root_.aggregate_verify.table.decode.rows.read_rows
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (npat : Std.Usize) (max : Std.Usize)
  (rb : Std.U32) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 3#usize))
    base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 10#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .U64 max)
    if val > i
    then ok (core.result.Result.Err table.decode.BAD, rd1)
    else
      let n ← lift (UScalar.cast .Usize val)
      let lim ← 4#u64 <<< rb
      let rows := alloc.vec.Vec.with_capacity (Array Std.U64 3#usize) n
      table.decode.rows.read_rows_loop coderSrcInst rd1 npat n lim rows none
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.U64 3#usize)) (core.convert.FromSame
        base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_template]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_template
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (np : Std.Usize)
  (earlier : Slice (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))) :
  Result ((core.result.Result (Std.U32 × (alloc.vec.Vec (Array Std.U64
    3#usize))) base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 9#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (val &&& 1#u64)
    if i = 0#u64
    then
      if val != 10#u64
      then
        if val != 12#u64
        then ok (core.result.Result.Err table.decode.BAD, rd1)
        else
          let i1 ← val >>> 1#i32
          let rb ← lift (UScalar.cast .U32 i1)
          let i2 ← 4#usize <<< rb
          let (r1, rd2) ← table.decode.rows.read_rows coderSrcInst rd1 np i2 rb
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (rb, val1), rd2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
                (core.convert.FromSame base.Error) residual
            ok (r2, rd2)
      else
        let i1 ← val >>> 1#i32
        let rb ← lift (UScalar.cast .U32 i1)
        let i2 ← 4#usize <<< rb
        let (r1, rd2) ← table.decode.rows.read_rows coderSrcInst rd1 np i2 rb
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (rb, val1), rd2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
              (core.convert.FromSame base.Error) residual
          ok (r2, rd2)
    else
      let i1 ← val >>> 1#i32
      let r1 ← table.decode.ix i1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        if val1 = 0#usize
        then ok (core.result.Result.Err table.decode.BAD, rd1)
        else
          let i2 := Slice.len earlier
          if val1 > i2
          then ok (core.result.Result.Err table.decode.BAD, rd1)
          else
            let i3 := Slice.len earlier
            let i4 ← i3 - val1
            let (rb, base1) ← Slice.index_usize earlier i4
            let i5 := alloc.vec.Vec.len base1
            let (r2, rd2) ←
              table.decode.sections.read_dropped coderSrcInst rd1 i5
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (r3, rd3) ←
                table.decode.rows.read_rows coderSrcInst rd2 np 4096#usize rb
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let s := alloc.vec.Vec.deref base1
                let s1 := alloc.vec.Vec.deref val2
                let val4 ← table.decode.sections.keep val3 s s1
                let val5 ← table.terms.sort_keys val4
                let s2 := alloc.vec.Vec.deref val5
                let b ← table.decode.sections.repeats s2
                if b
                then ok (core.result.Result.Err table.decode.BAD, rd3)
                else ok (core.result.Result.Ok (rb, val5), rd3)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
                    (core.convert.FromSame base.Error) residual
                ok (r4, rd3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
                  (core.convert.FromSame base.Error) residual
              ok (r3, rd2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
            (core.convert.FromSame base.Error) residual
        ok (r2, rd1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
        (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_paid_template]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_paid_template
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (np : Std.Usize)
  (earlier : Slice (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
  (room : Std.U64) (budget : Std.U64) :
  Result ((core.result.Result (Std.U32 × (alloc.vec.Vec (Array Std.U64
    3#usize))) base.Error) × (table.decode.coder.Rd S) × Std.U64 × Std.U64)
  := do
  let (r, rd1) ← table.decode.sections.read_template coderSrcInst rd np earlier
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, v) := val
    let i := alloc.vec.Vec.len v
    let (r1, room1) ← table.decode.spend room i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len v
      let (r2, budget1) ← table.decode.spend budget i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok val, rd1, room1, budget1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
            (core.convert.FromSame base.Error) residual
        ok (r3, rd1, room1, budget1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
          (core.convert.FromSame base.Error) residual
      ok (r2, rd1, room1, budget)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))
        (core.convert.FromSame base.Error) residual
    ok (r1, rd1, room, budget)

/-- [aggregate_verify::table::decode::sections::read_templates]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_templates_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S) (np : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (room : Std.U64) (budget : Std.U64)
  (trows : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × Std.U64 × Std.U64 × (alloc.vec.Vec (Std.U32 ×
    (alloc.vec.Vec (Array Std.U64 3#usize))))) ((core.result.Result
    (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
    base.Error) × (table.decode.coder.Rd S) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok trows, rd, budget))
  | some _ =>
    let s := alloc.vec.Vec.deref trows
    let (r, rd1, room1, budget1) ←
      table.decode.sections.read_paid_template coderSrcInst rd np s room budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let trows1 ← alloc.vec.Vec.push trows val
      ok (cont (iter1, rd1, room1, budget1, trows1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
          (core.convert.FromSame base.Error) residual
      ok (done (r1, rd1, budget1))

/-- [aggregate_verify::table::decode::sections::read_templates]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_templates_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (np : Std.Usize) (room : Std.U64) (budget : Std.U64)
  (trows : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize)))) :
  Result ((core.result.Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array
    Std.U64 3#usize)))) base.Error) × (table.decode.coder.Rd S) × Std.U64)
  := do
  loop
    (fun (iter1, rd1, room1, budget1, trows1) =>
      table.decode.sections.read_templates_loop.body coderSrcInst np iter1 rd1
      room1 budget1 trows1)
    (iter, rd, room, budget, trows)

/-- [aggregate_verify::table::decode::sections::read_templates]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_templates
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (np : Std.Usize) (room : Std.U64)
  (budget : Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array
    Std.U64 3#usize)))) base.Error) × (table.decode.coder.Rd S) × Std.U64)
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let trows :=
      alloc.vec.Vec.with_capacity (Std.U32 × (alloc.vec.Vec (Array Std.U64
        3#usize))) val
    table.decode.sections.read_templates_loop coderSrcInst
      { start := 0#usize, «end» := val } rd1 np room budget trows
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec (Array Std.U64 3#usize))))
        (core.convert.FromSame base.Error) residual
    ok (r1, rd1, budget)

/-- [aggregate_verify::table::decode::frob_inv]: loop body 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.frob_inv_loop.body
  (iter : core.ops.range.Range Std.Usize) (y : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some _ => let y1 ← field.kmul y y
              ok (cont (iter1, y1))

/-- [aggregate_verify::table::decode::frob_inv]: loop 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.frob_inv_loop
  (iter : core.ops.range.Range Std.Usize) (y : Std.U64) : Result Std.U64 := do
  loop
    (fun (iter1, y1) => table.decode.frob_inv_loop.body iter1 y1)
    (iter, y)

/-- [aggregate_verify::table::decode::frob_inv]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.frob_inv (x : Std.U64) (a : Std.U32) : Result Std.U64 := do
  let i ← 64#u32 - a
  let i1 ← i % 64#u32
  let i2 ← lift (UScalar.cast .Usize i1)
  table.decode.frob_inv_loop { start := 0#usize, «end» := i2 } x

/-- [aggregate_verify::table::decode::sections::generated]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.generated_loop.body
  {D : Std.Usize} (c : Std.U64) (l : Std.U64) (a : Std.U64) (z : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (Std.U64 × (field.E D))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × (field.E D)))) (alloc.vec.Vec (Std.U64 × (field.E D))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items)
  | some j =>
    let j1 ← lift (UScalar.cast .U64 j)
    let i ← c + j1
    let i1 ← lift (UScalar.cast .Usize l)
    let e ← field.E.basis D i1
    let i2 ← z + j1
    let i3 ← 1#u64 <<< i2
    let i4 ← lift (UScalar.cast .U32 a)
    let i5 ← table.decode.frob_inv i3 i4
    let e1 ← field.E.mul_k e i5
    let items1 ← alloc.vec.Vec.push items (i, e1)
    ok (cont (iter1, items1))

/-- [aggregate_verify::table::decode::sections::generated]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.generated_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (Std.U64 × (field.E D))) (c : Std.U64) (l : Std.U64)
  (a : Std.U64) (z : Std.U64) :
  Result (alloc.vec.Vec (Std.U64 × (field.E D)))
  := do
  loop
    (fun (iter1, items1) => table.decode.sections.generated_loop.body c l a z
      iter1 items1)
    (iter, items)

/-- [aggregate_verify::table::decode::sections::generated]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.generated
  {D : Std.Usize} (items : alloc.vec.Vec (Std.U64 × (field.E D))) (c : Std.U64)
  (t : (Std.U64 × Std.U64 × Std.U64)) (n : Std.U64) :
  Result (alloc.vec.Vec (Std.U64 × (field.E D)))
  := do
  let (l, a, z) := t
  let i ← lift (UScalar.cast .Usize n)
  table.decode.sections.generated_loop { start := 0#usize, «end» := i } items c
    l a z

/-- [aggregate_verify::table::decode::sections::spread]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.spread_loop.body
  {D : Std.Usize} (c : Std.U64) (k : field.E D)
  (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (Std.U64 × (field.E D))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × (field.E D)))) (alloc.vec.Vec (Std.U64 × (field.E D))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items)
  | some l =>
    let i ← lift (UScalar.cast .U64 l)
    let i1 ← c + i
    let e ← field.E.basis D l
    let e1 ← field.E.Insts.CoreOpsArithMulEE.mul k e
    let items1 ← alloc.vec.Vec.push items (i1, e1)
    ok (cont (iter1, items1))

/-- [aggregate_verify::table::decode::sections::spread]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.spread_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (Std.U64 × (field.E D))) (c : Std.U64) (k : field.E D)
  :
  Result (alloc.vec.Vec (Std.U64 × (field.E D)))
  := do
  loop
    (fun (iter1, items1) => table.decode.sections.spread_loop.body c k iter1
      items1)
    (iter, items)

/-- [aggregate_verify::table::decode::sections::spread]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[reducible]
def _root_.aggregate_verify.table.decode.sections.spread
  {D : Std.Usize} (items : alloc.vec.Vec (Std.U64 × (field.E D))) (c : Std.U64)
  (k : field.E D) :
  Result (alloc.vec.Vec (Std.U64 × (field.E D)))
  := do
  table.decode.sections.spread_loop { start := 0#usize, «end» := D } items c k

/-- [aggregate_verify::table::decode::sections::read_item]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_item
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (coefs : Slice (field.E D))
  (items : alloc.vec.Vec (Std.U64 × (field.E D))) :
  Result ((core.result.Result Unit base.Error) × (table.decode.coder.Rd S) ×
    (alloc.vec.Vec (Std.U64 × (field.E D))))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 7#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let c ← val % 64#u64
    let i ← val / 64#u64
    let kind ← i % 4#u64
    let pay ← val / 256#u64
    if kind = 0#u64
    then
      let r1 ← table.decode.sections.coef_at coefs pay
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let items1 ← alloc.vec.Vec.push items (c, val1)
        ok (core.result.Result.Ok (), rd1, items1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame base.Error) residual
        ok (r2, rd1, items)
    else
      if kind = 1#u64
      then
        let r1 ← table.decode.sections.coef_at coefs pay
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i1 ← lift (UScalar.cast .U64 D)
          let i2 ← c + i1
          if i2 > 64#u64
          then ok (core.result.Result.Err table.decode.BAD, rd1, items)
          else
            let items1 ← table.decode.sections.spread items c val1
            ok (core.result.Result.Ok (), rd1, items1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame base.Error) residual
          ok (r2, rd1, items)
      else
        if kind = 2#u64
        then
          let l ← pay % 4#u64
          let i1 ← pay / 4#u64
          let a ← i1 % 64#u64
          let z ← pay / 256#u64
          let (r1, rd2) ← table.decode.coder.Rd.v coderSrcInst rd1 8#usize
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i2 ← lift (UScalar.cast .U64 D)
            if l >= i2
            then ok (core.result.Result.Err table.decode.BAD, rd2, items)
            else
              if z >= 64#u64
              then ok (core.result.Result.Err table.decode.BAD, rd2, items)
              else
                if val1 < 3#u64
                then ok (core.result.Result.Err table.decode.BAD, rd2, items)
                else
                  if val1 > 64#u64
                  then ok (core.result.Result.Err table.decode.BAD, rd2, items)
                  else
                    let i3 ← z + val1
                    if i3 > 64#u64
                    then
                      ok (core.result.Result.Err table.decode.BAD, rd2, items)
                    else
                      let i4 ← c + val1
                      if i4 > 64#u64
                      then
                        ok (core.result.Result.Err table.decode.BAD, rd2,
                          items)
                      else
                        let items1 ←
                          table.decode.sections.generated items c (l, a, z)
                            val1
                        ok (core.result.Result.Ok (), rd2, items1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame base.Error) residual
            ok (r2, rd2, items)
        else ok (core.result.Result.Err table.decode.BAD, rd1, items)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame base.Error) residual
    ok (r1, rd1, items)

/-- [aggregate_verify::table::decode::sections::read_pattern]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_pattern_loop.body
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (coefs : Slice (field.E D)) (iter : core.ops.range.Range Std.Usize)
  (rd : table.decode.coder.Rd S)
  (items : alloc.vec.Vec (Std.U64 × (field.E D))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec (Std.U64 × (field.E D))))
    ((core.result.Result (alloc.vec.Vec (Std.U64 × (field.E D))) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok items, rd))
  | some _ =>
    let (r, rd1, items1) ←
      table.decode.sections.read_item coderSrcInst rd coefs items
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, rd1, items1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.U64 × (field.E D))) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_pattern]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_pattern_loop
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (coefs : Slice (field.E D)) (items : alloc.vec.Vec (Std.U64 × (field.E D))) :
  Result ((core.result.Result (alloc.vec.Vec (Std.U64 × (field.E D)))
    base.Error) × (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, items1) => table.decode.sections.read_pattern_loop.body
      coderSrcInst coefs iter1 rd1 items1)
    (iter, rd, items)

/-- [aggregate_verify::table::decode::sections::read_pattern]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_pattern
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (coefs : Slice (field.E D)) :
  Result ((core.result.Result (alloc.vec.Vec (Std.U64 × (field.E D)))
    base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 6#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = 0#usize
    then ok (core.result.Result.Err table.decode.BAD, rd1)
    else
      if val > 64#usize
      then ok (core.result.Result.Err table.decode.BAD, rd1)
      else
        table.decode.sections.read_pattern_loop coderSrcInst
          { start := 0#usize, «end» := val } rd1 coefs (alloc.vec.Vec.new
          (Std.U64 × (field.E D)))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.U64 × (field.E D))) (core.convert.FromSame
        base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_paid_pattern]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_paid_pattern
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (coefs : Slice (field.E D)) (budget : Std.U64)
  :
  Result ((core.result.Result (alloc.vec.Vec (Std.U64 × (field.E D)))
    base.Error) × (table.decode.coder.Rd S) × Std.U64)
  := do
  let (r, rd1) ← table.decode.sections.read_pattern coderSrcInst rd coefs
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let (r1, budget1) ← table.decode.spend budget i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val, rd1, budget1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.U64 × (field.E D))) (core.convert.FromSame
          base.Error) residual
      ok (r2, rd1, budget1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.U64 × (field.E D))) (core.convert.FromSame
        base.Error) residual
    ok (r1, rd1, budget)

/-- [aggregate_verify::table::decode::sections::read_patterns]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_patterns_loop.body
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (coefs : Slice (field.E D)) (iter : core.ops.range.Range Std.Usize)
  (rd : table.decode.coder.Rd S) (budget : Std.U64)
  (pats : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × (field.E D)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × Std.U64 × (alloc.vec.Vec (alloc.vec.Vec
    (Std.U64 × (field.E D))))) ((core.result.Result (alloc.vec.Vec
    (alloc.vec.Vec (Std.U64 × (field.E D)))) base.Error) ×
    (table.decode.coder.Rd S) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok pats, rd, budget))
  | some _ =>
    let (r, rd1, budget1) ←
      table.decode.sections.read_paid_pattern coderSrcInst rd coefs budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let pats1 ← alloc.vec.Vec.push pats val
      ok (cont (iter1, rd1, budget1, pats1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec (Std.U64 × (field.E D))))
          (core.convert.FromSame base.Error) residual
      ok (done (r1, rd1, budget1))

/-- [aggregate_verify::table::decode::sections::read_patterns]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_patterns_loop
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (coefs : Slice (field.E D)) (budget : Std.U64)
  (pats : alloc.vec.Vec (alloc.vec.Vec (Std.U64 × (field.E D)))) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Std.U64 × (field.E
    D)))) base.Error) × (table.decode.coder.Rd S) × Std.U64)
  := do
  loop
    (fun (iter1, rd1, budget1, pats1) =>
      table.decode.sections.read_patterns_loop.body coderSrcInst coefs iter1
      rd1 budget1 pats1)
    (iter, rd, budget, pats)

/-- [aggregate_verify::table::decode::sections::read_patterns]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_patterns
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (coefs : Slice (field.E D)) (budget : Std.U64)
  :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Std.U64 × (field.E
    D)))) base.Error) × (table.decode.coder.Rd S) × Std.U64)
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pats :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (Std.U64 × (field.E D))) val
    table.decode.sections.read_patterns_loop coderSrcInst
      { start := 0#usize, «end» := val } rd1 coefs budget pats
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec (Std.U64 × (field.E D))))
        (core.convert.FromSame base.Error) residual
    ok (r1, rd1, budget)

/-- [aggregate_verify::table::decode::sections::k_at]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.k_at
  (kv : Slice Std.U64) (i : Std.U64) :
  Result (core.result.Result Std.U64 base.Error)
  := do
  let r ← table.decode.ix i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len kv
    if val < i1
    then let i2 ← Slice.index_usize kv val
         ok (core.result.Result.Ok i2)
    else ok (core.result.Result.Err table.decode.BAD)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U64 (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::decode::sections::read_limb]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_limb
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (kv : Slice Std.U64) :
  Result ((core.result.Result Std.U64 base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 5#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val = 0#u64
    then ok (core.result.Result.Ok 0#u64, rd1)
    else
      let i ← val - 1#u64
      let r1 ← table.decode.sections.k_at kv i
      ok (r1, rd1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_limbs]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_limbs
  {S : Type} (D : Std.Usize) (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (kv : Slice Std.U64) :
  Result ((core.result.Result (field.E D) base.Error) × (table.decode.coder.Rd
    S))
  := do
  let (r, rd1) ← table.decode.sections.read_limb coderSrcInst rd kv
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, rd2) ← table.decode.sections.read_limb coderSrcInst rd1 kv
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, rd3) ← table.decode.sections.read_limb coderSrcInst rd2 kv
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if D > 3#usize
        then
          let (r3, rd4) ← table.decode.sections.read_limb coderSrcInst rd3 kv
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let e ←
              table.terms.from_four D
                (Array.make 4#usize [ val, val1, val2, val3 ])
            ok (core.result.Result.Ok e, rd4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (field.E D) (core.convert.FromSame base.Error) residual
            ok (r4, rd4)
        else
          let e ←
            table.terms.from_four D
              (Array.make 4#usize [ val, val1, val2, 0#u64 ])
          ok (core.result.Result.Ok e, rd3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (field.E D) (core.convert.FromSame base.Error) residual
        ok (r3, rd3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (field.E D) (core.convert.FromSame base.Error) residual
      ok (r2, rd2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (field.E D) (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_coef]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_coef
  {S : Type} (D : Std.Usize) (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (kv : Slice Std.U64) :
  Result ((core.result.Result (field.E D) base.Error) × (table.decode.coder.Rd
    S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 4#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .U64 D)
    if val < i
    then
      let e ← field.E.ZERO D
      let (r1, rd2) ← table.decode.coder.Rd.v coderSrcInst rd1 5#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← table.decode.sections.k_at kv val1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i1 ← lift (UScalar.cast .Usize val)
          let a ← Array.update e i1 val2
          let b ← field.E.is_zero a
          if b
          then ok (core.result.Result.Err table.decode.BAD, rd2)
          else
            let e1 ← field.E.ONE D
            let b1 ← field.E.Insts.CoreCmpPartialEqE.eq a e1
            if b1
            then ok (core.result.Result.Err table.decode.BAD, rd2)
            else ok (core.result.Result.Ok a, rd2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (field.E D) (core.convert.FromSame base.Error) residual
          ok (r3, rd2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (field.E D) (core.convert.FromSame base.Error) residual
        ok (r2, rd2)
    else
      let i1 ← lift (UScalar.cast .U64 D)
      if val = i1
      then
        let (r1, rd2) ← table.decode.sections.read_limbs D coderSrcInst rd1 kv
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b ← field.E.is_zero val1
          if b
          then ok (core.result.Result.Err table.decode.BAD, rd2)
          else
            let e ← field.E.ONE D
            let b1 ← field.E.Insts.CoreCmpPartialEqE.eq val1 e
            if b1
            then ok (core.result.Result.Err table.decode.BAD, rd2)
            else ok (core.result.Result.Ok val1, rd2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (field.E D) (core.convert.FromSame base.Error) residual
          ok (r2, rd2)
      else ok (core.result.Result.Err table.decode.BAD, rd1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (field.E D) (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_coefs]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_coefs_loop.body
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (kv : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (rd : table.decode.coder.Rd S) (coefs : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec (field.E D)))
    ((core.result.Result (alloc.vec.Vec (field.E D)) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok coefs, rd))
  | some _ =>
    let (r, rd1) ← table.decode.sections.read_coef D coderSrcInst rd kv
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let coefs1 ← alloc.vec.Vec.push coefs val
      ok (cont (iter1, rd1, coefs1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (field.E D)) (core.convert.FromSame base.Error)
          residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_coefs]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_coefs_loop
  {S : Type} {D : Std.Usize} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (kv : Slice Std.U64) (coefs : alloc.vec.Vec (field.E D)) :
  Result ((core.result.Result (alloc.vec.Vec (field.E D)) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, coefs1) => table.decode.sections.read_coefs_loop.body
      coderSrcInst kv iter1 rd1 coefs1)
    (iter, rd, coefs)

/-- [aggregate_verify::table::decode::sections::read_coefs]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_coefs
  {S : Type} (D : Std.Usize) (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (kv : Slice Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec (field.E D)) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let coefs := alloc.vec.Vec.with_capacity (field.E D) val
    table.decode.sections.read_coefs_loop coderSrcInst
      { start := 0#usize, «end» := val } rd1 kv coefs
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (field.E D)) (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::top_bit]: loop body 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.top_bit_loop.body
  (v : Std.U64) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if k > 0#usize
  then
    let i ← v >>> k
    if i = 0#u64
    then let k1 ← k - 1#usize
         ok (cont k1)
    else ok (done k)
  else ok (done k)

/-- [aggregate_verify::table::decode::top_bit]: loop 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.top_bit_loop
  (v : Std.U64) (k : Std.Usize) : Result Std.Usize := do
  loop
    (fun k1 => table.decode.top_bit_loop.body v k1)
    k

/-- [aggregate_verify::table::decode::top_bit]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[reducible]
def _root_.aggregate_verify.table.decode.top_bit (v : Std.U64) : Result Std.Usize := do
  table.decode.top_bit_loop v 63#usize

/-- [aggregate_verify::table::decode::eliminate]: loop body 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.eliminate_loop.body
  (pivots : Array (Std.U64 × Std.U64) 64#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Std.U64) (p : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, p))
  | some k =>
    let i ← 63#usize - k
    let i1 ← v >>> i
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let i3 ← 63#usize - k
      let (bv, _) ← Array.index_usize pivots i3
      let (_, bp) ← Array.index_usize pivots i3
      let v1 ← lift (v ^^^ bv)
      let p1 ← lift (p ^^^ bp)
      ok (cont (iter1, v1, p1))
    else ok (cont (iter1, v, p))

/-- [aggregate_verify::table::decode::eliminate]: loop 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.eliminate_loop
  (iter : core.ops.range.Range Std.Usize)
  (pivots : Array (Std.U64 × Std.U64) 64#usize) (v : Std.U64) (p : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, v1, p1) => table.decode.eliminate_loop.body pivots iter1 v1
      p1)
    (iter, v, p)

/-- [aggregate_verify::table::decode::eliminate]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[reducible]
def _root_.aggregate_verify.table.decode.eliminate
  (pivots : Array (Std.U64 × Std.U64) 64#usize) (v : Std.U64) (p : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  table.decode.eliminate_loop { start := 0#usize, «end» := 64#usize } pivots v
    p

/-- [aggregate_verify::table::decode::cantor_basis]: loop body 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.cantor_basis_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (pivots : Array (Std.U64 × Std.U64) 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Std.U64 ×
    Std.U64) 64#usize)) (Array (Std.U64 × Std.U64) 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pivots)
  | some j =>
    let x ← 1#u64 <<< j
    let i ← field.kmul x x
    let i1 ← lift (i ^^^ x)
    let (v, p) ← table.decode.eliminate pivots i1 x
    let i2 ← table.decode.top_bit v
    let a ← Array.update pivots i2 (v, p)
    ok (cont (iter1, a))

/-- [aggregate_verify::table::decode::cantor_basis]: loop 0:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.cantor_basis_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pivots : Array (Std.U64 × Std.U64) 64#usize) :
  Result (Array (Std.U64 × Std.U64) 64#usize)
  := do
  loop
    (fun (iter1, pivots1) => table.decode.cantor_basis_loop0.body iter1
      pivots1)
    (iter, pivots)

/-- [aggregate_verify::table::decode::cantor_basis]: loop body 1:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.cantor_basis_loop1.body
  (pivots : Array (Std.U64 × Std.U64) 64#usize)
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    64#usize)) (Array Std.U64 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize b i1
    let (_, x) ← table.decode.eliminate pivots i2 0#u64
    let a ← Array.update b i x
    ok (cont (iter1, a))

/-- [aggregate_verify::table::decode::cantor_basis]: loop 1:
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.cantor_basis_loop1
  (iter : core.ops.range.Range Std.Usize)
  (pivots : Array (Std.U64 × Std.U64) 64#usize) (b : Array Std.U64 64#usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (iter1, b1) => table.decode.cantor_basis_loop1.body pivots iter1 b1)
    (iter, b)

/-- [aggregate_verify::table::decode::cantor_basis]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.cantor_basis : Result (Array Std.U64 64#usize) := do
  let pivots := Array.repeat 64#usize (0#u64, 0#u64)
  let pivots1 ←
    table.decode.cantor_basis_loop0 { start := 1#usize, «end» := 64#usize }
      pivots
  let b := Array.repeat 64#usize 1#u64
  table.decode.cantor_basis_loop1 { start := 1#usize, «end» := 64#usize }
    pivots1 b

/-- [aggregate_verify::table::decode::sections::read_k_value]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_k_value
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (cantor : Array Std.U64 64#usize) :
  Result ((core.result.Result Std.U64 base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, rd1) ← table.decode.coder.Rd.v coderSrcInst rd 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, rd2) ← table.decode.coder.Rd.v coderSrcInst rd1 2#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val = 0#u64
      then ok (core.result.Result.Ok val1, rd2)
      else
        if val = 1#u64
        then
          if val1 < 64#u64
          then let i ← 1#u64 <<< val1
               ok (core.result.Result.Ok i, rd2)
          else
            if val = 2#u64
            then
              if val1 < 64#u64
              then
                let i ← lift (UScalar.cast .Usize val1)
                let i1 ← Array.index_usize cantor i
                ok (core.result.Result.Ok i1, rd2)
              else
                if val = 3#u64
                then
                  if val1 < 4096#u64
                  then
                    let i ← val1 / 64#u64
                    let i1 ← 1#u64 <<< i
                    let i2 ← val1 % 64#u64
                    let i3 ← lift (UScalar.cast .U32 i2)
                    let i4 ← table.decode.frob_inv i1 i3
                    ok (core.result.Result.Ok i4, rd2)
                  else ok (core.result.Result.Err table.decode.BAD, rd2)
                else ok (core.result.Result.Err table.decode.BAD, rd2)
            else
              if val = 3#u64
              then
                if val1 < 4096#u64
                then
                  let i ← val1 / 64#u64
                  let i1 ← 1#u64 <<< i
                  let i2 ← val1 % 64#u64
                  let i3 ← lift (UScalar.cast .U32 i2)
                  let i4 ← table.decode.frob_inv i1 i3
                  ok (core.result.Result.Ok i4, rd2)
                else ok (core.result.Result.Err table.decode.BAD, rd2)
              else ok (core.result.Result.Err table.decode.BAD, rd2)
        else
          if val = 2#u64
          then
            if val1 < 64#u64
            then
              let i ← lift (UScalar.cast .Usize val1)
              let i1 ← Array.index_usize cantor i
              ok (core.result.Result.Ok i1, rd2)
            else
              if val = 3#u64
              then
                if val1 < 4096#u64
                then
                  let i ← val1 / 64#u64
                  let i1 ← 1#u64 <<< i
                  let i2 ← val1 % 64#u64
                  let i3 ← lift (UScalar.cast .U32 i2)
                  let i4 ← table.decode.frob_inv i1 i3
                  ok (core.result.Result.Ok i4, rd2)
                else ok (core.result.Result.Err table.decode.BAD, rd2)
              else ok (core.result.Result.Err table.decode.BAD, rd2)
          else
            if val = 3#u64
            then
              if val1 < 4096#u64
              then
                let i ← val1 / 64#u64
                let i1 ← 1#u64 <<< i
                let i2 ← val1 % 64#u64
                let i3 ← lift (UScalar.cast .U32 i2)
                let i4 ← table.decode.frob_inv i1 i3
                ok (core.result.Result.Ok i4, rd2)
              else ok (core.result.Result.Err table.decode.BAD, rd2)
            else ok (core.result.Result.Err table.decode.BAD, rd2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U64 (core.convert.FromSame base.Error) residual
      ok (r2, rd2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::sections::read_k_values]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_k_values_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (cantor : Array Std.U64 64#usize) (iter : core.ops.range.Range Std.Usize)
  (rd : table.decode.coder.Rd S) (kv : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec Std.U64)) ((core.result.Result
    (alloc.vec.Vec Std.U64) base.Error) × (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok kv, rd))
  | some _ =>
    let (r, rd1) ← table.decode.sections.read_k_value coderSrcInst rd cantor
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let kv1 ← alloc.vec.Vec.push kv val
      ok (cont (iter1, rd1, kv1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_k_values]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_k_values_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (cantor : Array Std.U64 64#usize) (kv : alloc.vec.Vec Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, kv1) => table.decode.sections.read_k_values_loop.body
      coderSrcInst cantor iter1 rd1 kv1)
    (iter, rd, kv)

/-- [aggregate_verify::table::decode::sections::read_k_values]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_k_values
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    (table.decode.coder.Rd S))
  := do
  let cantor ← table.decode.cantor_basis
  let (r, rd1) ← table.decode.coder.Rd.count coderSrcInst rd 3#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let kv := alloc.vec.Vec.with_capacity Std.U64 val
    table.decode.sections.read_k_values_loop coderSrcInst
      { start := 0#usize, «end» := val } rd1 cantor kv
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
    ok (r1, rd1)

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Rd<S>}::u32]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Rd.u32
  {S : Type} (SrcInst : table.decode.coder.Src S)
  (self : table.decode.coder.Rd S) (ch : Std.Usize) :
  Result ((core.result.Result Std.U32 base.Error) × (table.decode.coder.Rd S))
  := do
  let (r, self1) ← table.decode.coder.Rd.v SrcInst self ch
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .U64 core.num.U32.MAX)
    if val > i
    then ok (core.result.Result.Err table.decode.BAD, self1)
    else
      let i1 ← lift (UScalar.cast .U32 val)
      ok (core.result.Result.Ok i1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::table::decode::sections::read_types]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.sections.read_types_loop.body
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (types : alloc.vec.Vec table.terms.TypeDims) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (table.decode.coder.Rd S) × (alloc.vec.Vec table.terms.TypeDims))
    ((core.result.Result (alloc.vec.Vec table.terms.TypeDims) base.Error) ×
    (table.decode.coder.Rd S)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok types, rd))
  | some _ =>
    let (r, rd1) ← table.decode.coder.Rd.u32 coderSrcInst rd 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, rd2) ← table.decode.coder.Rd.u32 coderSrcInst rd1 0#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, rd3) ← table.decode.coder.Rd.u32 coderSrcInst rd2 0#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let types1 ←
            alloc.vec.Vec.push types ({ mu := val, m := val1, rb := val2 } :
              table.terms.TypeDims)
          ok (cont (iter1, rd3, types1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec table.terms.TypeDims) (core.convert.FromSame
              base.Error) residual
          ok (done (r3, rd3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec table.terms.TypeDims) (core.convert.FromSame
            base.Error) residual
        ok (done (r2, rd2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec table.terms.TypeDims) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, rd1))

/-- [aggregate_verify::table::decode::sections::read_types]: loop 0:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.sections.read_types_loop
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (iter : core.ops.range.Range Std.Usize) (rd : table.decode.coder.Rd S)
  (types : alloc.vec.Vec table.terms.TypeDims) :
  Result ((core.result.Result (alloc.vec.Vec table.terms.TypeDims) base.Error)
    × (table.decode.coder.Rd S))
  := do
  loop
    (fun (iter1, rd1, types1) => table.decode.sections.read_types_loop.body
      coderSrcInst iter1 rd1 types1)
    (iter, rd, types)

/-- [aggregate_verify::table::decode::sections::read_types]:
    Source: 'aggregate/verify/src/table/decode/sections.rs' -/
def _root_.aggregate_verify.table.decode.sections.read_types
  {S : Type} (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (ntypes : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec table.terms.TypeDims) base.Error)
    × (table.decode.coder.Rd S))
  := do
  let types := alloc.vec.Vec.with_capacity table.terms.TypeDims ntypes
  table.decode.sections.read_types_loop coderSrcInst
    { start := 0#usize, «end» := ntypes } rd types

/-- [aggregate_verify::table::decode::decode_from]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.decode_from
  {S : Type} (D : Std.Usize) (coderSrcInst : table.decode.coder.Src S)
  (rd : table.decode.coder.Rd S) (nbytes : Std.Usize) (max_terms : Std.Usize)
  (max_entries : Std.Usize) :
  Result (core.result.Result ((table.terms.Terms D) × (table.decode.coder.Rd
    S)) base.Error)
  := do
  let i ← lift (UScalar.cast .U64 nbytes)
  let i1 ← 4#u64 * i
  let i2 ← 1#u64 <<< 16#i32
  let budget ← i1 + i2
  let (r, rd1) ← table.decode.coder.Rd.u32 coderSrcInst rd 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, rd2) ← table.decode.coder.Rd.u32 coderSrcInst rd1 0#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, rd3) ← table.decode.coder.Rd.u32 coderSrcInst rd2 0#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if val > 29#u32
        then ok (core.result.Result.Err table.decode.BAD)
        else
          if val1 > 30#u32
          then ok (core.result.Result.Err table.decode.BAD)
          else
            if val2 > 16#u32
            then ok (core.result.Result.Err table.decode.BAD)
            else
              let (r3, rd4) ←
                table.decode.coder.Rd.count coderSrcInst rd3 0#usize
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let i3 ← 1#usize <<< val2
                if val3 != i3
                then ok (core.result.Result.Err table.decode.BAD)
                else
                  let (r4, rd5) ←
                    table.decode.sections.read_types coderSrcInst rd4 val3
                  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
                  match cf4 with
                  | core.ops.control_flow.ControlFlow.Continue val4 =>
                    let (r5, rd6) ←
                      table.decode.sections.read_k_values coderSrcInst rd5
                    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                    match cf5 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      let s := alloc.vec.Vec.deref val5
                      let (r6, rd7) ←
                        table.decode.sections.read_coefs D coderSrcInst rd6 s
                      let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                      match cf6 with
                      | core.ops.control_flow.ControlFlow.Continue val6 =>
                        let s1 := alloc.vec.Vec.deref val6
                        let (r7, rd8, budget1) ←
                          table.decode.sections.read_patterns coderSrcInst rd7
                            s1 budget
                        let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                        match cf7 with
                        | core.ops.control_flow.ControlFlow.Continue val7 =>
                          let i4 := alloc.vec.Vec.len val7
                          let i5 ← lift (UScalar.cast .U64 max_entries)
                          let (r8, rd9, budget2) ←
                            table.decode.sections.read_templates coderSrcInst
                              rd8 i4 i5 budget1
                          let cf8 ←
                            core.result.Result.Insts.CoreOpsTry.branch r8
                          match cf8 with
                          | core.ops.control_flow.ControlFlow.Continue val8 =>
                            let s2 := alloc.vec.Vec.deref val8
                            let s3 := alloc.vec.Vec.deref val7
                            let i6 ← lift (UScalar.cast .U64 max_entries)
                            let (r9, _) ←
                              table.decode.sections.built_templates s2 s3 i6
                                budget2
                            let cf9 ←
                              core.result.Result.Insts.CoreOpsTry.branch r9
                            match cf9 with
                            | core.ops.control_flow.ControlFlow.Continue val9
                              =>
                              let (r10, rd10) ←
                                table.decode.sections.read_sets coderSrcInst
                                  rd9 val3
                              let cf10 ←
                                core.result.Result.Insts.CoreOpsTry.branch r10
                              match cf10 with
                              | core.ops.control_flow.ControlFlow.Continue
                                val10 =>
                                let i7 := alloc.vec.Vec.len val8
                                let s4 := alloc.vec.Vec.deref val10
                                let s5 := alloc.vec.Vec.deref val6
                                let (r11, rd11) ←
                                  table.decode.walk.read_terms coderSrcInst
                                    rd10 i7 s4 s5 max_terms
                                let cf11 ←
                                  core.result.Result.Insts.CoreOpsTry.branch
                                    r11
                                match cf11 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val11 =>
                                  let val12 ← table.terms.sort_keys val11
                                  let s6 := alloc.vec.Vec.deref val12
                                  let v ← table.decode.walk.terms_of D s6
                                  let r12 ←
                                    table.terms.Terms.check_form
                                      {
                                        mu_max := val,
                                        m_max := val1,
                                        lty := val2,
                                        types := val4,
                                        templates := val9,
                                        terms := v
                                      }
                                  let cf12 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r12
                                  match cf12 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    _ =>
                                    ok (core.result.Result.Ok
                                      ({
                                         mu_max := val,
                                         m_max := val1,
                                         lty := val2,
                                         types := val4,
                                         templates := val9,
                                         terms := v
                                       }, rd11))
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      ((table.terms.Terms D) ×
                                      (table.decode.coder.Rd S))
                                      (core.convert.FromSame base.Error)
                                      residual
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    ((table.terms.Terms D) ×
                                    (table.decode.coder.Rd S))
                                    (core.convert.FromSame base.Error) residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                  ((table.terms.Terms D) ×
                                  (table.decode.coder.Rd S))
                                  (core.convert.FromSame base.Error) residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                ((table.terms.Terms D) × (table.decode.coder.Rd
                                S)) (core.convert.FromSame base.Error) residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              ((table.terms.Terms D) × (table.decode.coder.Rd
                              S)) (core.convert.FromSame base.Error) residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            ((table.terms.Terms D) × (table.decode.coder.Rd S))
                            (core.convert.FromSame base.Error) residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          ((table.terms.Terms D) × (table.decode.coder.Rd S))
                          (core.convert.FromSame base.Error) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        ((table.terms.Terms D) × (table.decode.coder.Rd S))
                        (core.convert.FromSame base.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      ((table.terms.Terms D) × (table.decode.coder.Rd S))
                      (core.convert.FromSame base.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((table.terms.Terms D) × (table.decode.coder.Rd S))
                  (core.convert.FromSame base.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((table.terms.Terms D) × (table.decode.coder.Rd S))
          (core.convert.FromSame base.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((table.terms.Terms D) × (table.decode.coder.Rd S))
        (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((table.terms.Terms D) × (table.decode.coder.Rd S))
      (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::decode::MAX_ENTRIES]
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.decode.MAX_ENTRIES : Result Std.Usize := 1#usize <<< 22#i32

/-- [aggregate_verify::table::decode::MAX_TERMS]
    Source: 'aggregate/verify/src/table/decode.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.decode.MAX_TERMS : Result Std.Usize := 1#usize <<< 22#i32

/-- [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Coded<'a>}::left]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.left
  (self : table.decode.coder.Coded) : Result Std.Usize := do
  self.n - self.done

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Coded<'a>}::moved]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Coded.moved
  (weight : Std.U16) (one : Bool) : Result Std.U16 := do
  if one
  then let i ← weight / 32#u16
       weight - i
  else let i ← 2048#u16 - weight
       let i1 ← i / 32#u16
       weight + i1

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Coded<'a>}::next]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Coded.next
  (self : table.decode.coder.Coded) :
  Result ((core.result.Result Std.U32 base.Error) × table.decode.coder.Coded)
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.body self.pos
  let r ← core.option.Option.ok_or o table.decode.BAD
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← self.pos + 1#usize
    let i1 ← lift (UScalar.cast .U32 val)
    ok (core.result.Result.Ok i1, { self with pos := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame base.Error) residual
    ok (r1, self)

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Coded<'a>}::widen]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Coded.widen
  (self : table.decode.coder.Coded) :
  Result ((core.result.Result Unit base.Error) × table.decode.coder.Coded)
  := do
  let i ← 1#u32 <<< 24#i32
  if self.width >= i
  then ok (core.result.Result.Ok (), self)
  else
    let (r, self1) ← table.decode.coder.Coded.next self
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← self1.width * 256#u32
      let i2 ← 1#u32 <<< 24#i32
      let i3 ← self1.offset % i2
      let i4 ← i3 * 256#u32
      let i5 ← lift (i4 ||| val)
      ok (core.result.Result.Ok (), { self1 with offset := i5, width := i1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual
      ok (r1, self1)

/-- [aggregate_verify::table::decode::coder::{aggregate_verify::table::decode::coder::Coded<'a>}::decide]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Coded.decide
  (self : table.decode.coder.Coded) (node : Std.Usize) :
  Result ((core.result.Result Bool base.Error) × table.decode.coder.Coded)
  := do
  let (r, self1) ← table.decode.coder.Coded.widen self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let weight ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self1.probs node
    let i ← self1.width / 2048#u32
    let i1 ← lift (UScalar.cast .U32 weight)
    let lower ← i * i1
    let (one, lower1) ←
      if self1.offset >= lower
      then ok (true, lower)
      else ok (false, 0#u32)
    let i2 ← self1.offset - lower1
    let lower2 ← if one
                 then self1.width - lower
                 else ok lower
    let i3 ← table.decode.coder.Coded.moved weight one
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self1.probs node
    let v := index_mut_back i3
    ok (core.result.Result.Ok one,
      { self1 with offset := i2, width := lower2, probs := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame base.Error) residual
    ok (r1, self1)

/-- [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Coded<'a>}::byte]: loop body 0:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop.body
  (ctx : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : table.decode.coder.Coded) (b : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    table.decode.coder.Coded × Std.U8) ((core.result.Result Std.U8 base.Error)
    × table.decode.coder.Coded))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i ← self.done + 1#usize
    match self.out with
    | none => ok (done (core.result.Result.Ok b, { self with done := i }))
    | some o1 =>
      let o2 ← alloc.vec.Vec.push o1 b
      ok (done (core.result.Result.Ok b,
        { self with done := i, out := (some o2) }))
  | some depth =>
    let i ← 256#usize * ctx
    let i1 ← 1#usize <<< depth
    let i2 ← i + i1
    let i3 ← lift (UScalar.cast .Usize b)
    let i4 ← i2 + i3
    let (r, self1) ← table.decode.coder.Coded.decide self i4
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i5 ← 2#u8 * b
      let i6 ← lift (UScalar.cast_fromBool .U8 val)
      let b1 ← i5 + i6
      ok (cont (iter1, self1, b1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U8 (core.convert.FromSame base.Error) residual
      ok (done (r1, self1))

/-- [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Coded<'a>}::byte]: loop 0:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop
  (iter : core.ops.range.Range Std.Usize) (self : table.decode.coder.Coded)
  (ctx : Std.Usize) (b : Std.U8) :
  Result ((core.result.Result Std.U8 base.Error) × table.decode.coder.Coded)
  := do
  loop
    (fun (iter1, self1, b1) =>
      table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop.body
      ctx iter1 self1 b1)
    (iter, self, b)

/-- [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Coded<'a>}::byte]:
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
def _root_.aggregate_verify.table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte
  (self : table.decode.coder.Coded) (ch : Std.Usize) (place : Std.Usize) :
  Result ((core.result.Result Std.U8 base.Error) × table.decode.coder.Coded)
  := do
  if self.done >= self.n
  then ok (core.result.Result.Err table.decode.BAD, self)
  else
    if ch >= table.decode.coder.CHANNELS
    then ok (core.result.Result.Err table.decode.BAD, self)
    else
      let i ← 3#usize * ch
      let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize place 2#usize
      let ctx ← i + i1
      table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte_loop
        { start := 0#usize, «end» := 8#usize } self ctx 0#u8

/-- Trait implementation: [aggregate_verify::table::decode::coder::{impl aggregate_verify::table::decode::coder::Src for aggregate_verify::table::decode::coder::Coded<'a>}]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
@[reducible]
def _root_.aggregate_verify.table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc :
  table.decode.coder.Src table.decode.coder.Coded := {
  byte :=
    table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.byte
  left :=
    table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.left
}

/-- [aggregate_verify::table::decode::decode]:
    Source: 'aggregate/verify/src/table/decode.rs' -/
def _root_.aggregate_verify.table.decode.decode
  (D : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result (table.terms.Terms D) base.Error)
  := do
  let r ← table.decode.coded b false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue c =>
    let i ← table.decode.MAX_TERMS
    let i1 ← table.decode.MAX_ENTRIES
    let r1 ←
      table.decode.decode_from D
        table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc
        { s := c } c.n i i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue p =>
      let (t, r2) := p
      let i2 ←
        table.decode.coder.Coded.Insts.Aggregate_verifyTableDecodeCoderSrc.left
          r2.s
      if i2 != 0#usize
      then ok (core.result.Result.Err table.decode.BAD)
      else ok (core.result.Result.Ok t)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (table.terms.Terms D) (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (table.terms.Terms D) (core.convert.FromSame base.Error) residual

end aggregate_verify
