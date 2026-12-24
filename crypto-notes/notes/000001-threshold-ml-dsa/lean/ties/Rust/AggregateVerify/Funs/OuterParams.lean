-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Layout
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OuterKeccakLayers
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterParams
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::params::nonce_width]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.nonce_width (grind : Std.U32) : Result Std.U32 := do
  let i ← grind % 64#u32
  let i1 ← if grind < 64#u32
           then ok 5#u32
           else ok 6#u32
  i + i1

/-- [aggregate_verify::outer::params::POW_BITS]
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.outer.params.POW_BITS : Std.U32 := 14#u32

/-- [aggregate_verify::outer::params::pow_grind]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.pow_grind (deg : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.saturating_sub deg 1#u32)
  let i1 ← lift (core.num.U32.leading_zeros i)
  let i2 ← core.num.U32.BITS - i1
  i2 + outer.params.POW_BITS

/-- [aggregate_verify::outer::params::pow_width]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.pow_width (deg : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U32 deg)
  let i1 ← outer.params.pow_grind i
  let i2 ← outer.params.nonce_width i1
  ok (UScalar.cast .Usize i2)

/-- [aggregate_verify::outer::params::front_nonce_bits]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.front_nonce_bits
  (lay : base.Layout) : Result (core.result.Result Std.Usize base.Error) := do
  let r ← outer.keccak_layers.Sizes.of lay
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 13#usize + val.v
    let i1 ← outer.params.pow_width i
    let i2 ← 6#usize + val.lu
    let i3 ← outer.params.pow_width 2#usize
    let i4 ← i2 * i3
    let i5 ← i1 + i4
    let i6 ← 4#usize + val.lf
    let i7 ← outer.params.pow_width 3#usize
    let i8 ← i6 * i7
    let i9 ← i5 + i8
    let i10 ← outer.params.pow_width 5#usize
    let top ← i9 + i10
    let i11 ← outer.params.pow_width 3#usize
    let i12 ← 9#usize * i11
    let i13 ← outer.params.pow_width 2#usize
    let i14 ← val.v * i13
    let i15 ← i12 + i14
    let i16 ← outer.params.pow_width 5#usize
    let lower ← i15 + i16
    let i17 ← 5#usize * lower
    let i18 ← top + i17
    let i19 ← 6#usize + val.lf
    let i20 ← outer.params.pow_width 2#usize
    let i21 ← i19 * i20
    let i22 ← i18 + i21
    ok (core.result.Result.Ok i22)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::outer::params::grinding]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.grinding
  (w : Std.U64) : Result (core.result.Result Std.U32 base.Error) := do
  let i ← w % 64#u64
  if i >= 1#u64
  then
    let i1 ← w % 64#u64
    if i1 <= 56#u64
    then
      let i2 ← w / 64#u64
      if i2 < 8#u64
      then let i3 ← lift (UScalar.cast .U32 w)
           ok (core.result.Result.Ok i3)
      else ok (core.result.Result.Err base.Error.Encoding)
    else ok (core.result.Result.Err base.Error.Encoding)
  else ok (core.result.Result.Err base.Error.Encoding)

/-- [aggregate_verify::outer::params::read_level]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.read_level
  (lay : base.Layout) (first : Bool) (before : Std.U64)
  (w : Array Std.U64 4#usize) :
  Result (core.result.Result outer.params.Level base.Error)
  := do
  let k ← Array.index_usize w 0#usize
  let rate ← Array.index_usize w 1#usize
  let gq ← Array.index_usize w 2#usize
  let t ← Array.index_usize w 3#usize
  let most ← if first
             then ok 26#u64
             else ok 27#u64
  if k < 1#u64
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    if k > 8#u64
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      let i ← k + 3#u64
      if i > before
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        if rate < 1#u64
        then ok (core.result.Result.Err base.Error.Encoding)
        else
          if rate > most
          then ok (core.result.Result.Err base.Error.Encoding)
          else
            if t < 1#u64
            then ok (core.result.Result.Err base.Error.Encoding)
            else
              if t > 256#u64
              then ok (core.result.Result.Err base.Error.Encoding)
              else
                let n ← before - k
                let words ←
                  if first
                  then do
                       let i1 ← base.Layout.top lay
                       i1 >>> n
                  else 2#u64 <<< k
                let i1 ← n + rate
                if i1 > most
                then ok (core.result.Result.Err base.Error.Encoding)
                else
                  if first
                  then
                    let i2 ← 1#u64 <<< n
                    let b ← core.num.U64.is_multiple_of lay.cut i2
                    if b
                    then
                      if words >= 1#u64
                      then
                        if words <= 64#u64
                        then
                          let i3 ← lift (UScalar.cast .Usize k)
                          let i4 ← lift (UScalar.cast .Usize n)
                          let i5 ← n + rate
                          let i6 ← lift (UScalar.cast .Usize i5)
                          let i7 ← lift (UScalar.cast .Usize words)
                          let r ← outer.params.grinding gq
                          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                          match cf with
                          | core.ops.control_flow.ControlFlow.Continue val =>
                            let i8 ← lift (UScalar.cast .Usize t)
                            ok (core.result.Result.Ok
                              {
                                k := i3,
                                n := i4,
                                depth := i6,
                                words := i7,
                                gq := val,
                                t := i8
                              })
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              outer.params.Level (core.convert.FromSame
                              base.Error) residual
                        else ok (core.result.Result.Err base.Error.Encoding)
                      else ok (core.result.Result.Err base.Error.Encoding)
                    else ok (core.result.Result.Err base.Error.Encoding)
                  else
                    let i2 ← lift (UScalar.cast .Usize k)
                    let i3 ← lift (UScalar.cast .Usize n)
                    let i4 ← n + rate
                    let i5 ← lift (UScalar.cast .Usize i4)
                    let i6 ← lift (UScalar.cast .Usize words)
                    let r ← outer.params.grinding gq
                    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      let i7 ← lift (UScalar.cast .Usize t)
                      ok (core.result.Result.Ok
                        {
                          k := i2,
                          n := i3,
                          depth := i5,
                          words := i6,
                          gq := val,
                          t := i7
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        outer.params.Level (core.convert.FromSame base.Error)
                        residual

/-- [aggregate_verify::outer::params::read_levels]: loop body 0:
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.params.read_levels_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.U64)
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (levels : alloc.vec.Vec outer.params.Level) (before : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    outer.params.Level) × Std.U64) (core.result.Result (alloc.vec.Vec
    outer.params.Level) base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok levels))
  | some i8 =>
    let i9 ← 4#usize * i8
    let i10 ← Slice.index_usize w i9
    let i11 ← 4#usize * i8
    let i12 ← i11 + 1#usize
    let i13 ← Slice.index_usize w i12
    let i14 ← 4#usize * i8
    let i15 ← i14 + 2#usize
    let i16 ← Slice.index_usize w i15
    let i17 ← 4#usize * i8
    let i18 ← i17 + 3#usize
    let i19 ← Slice.index_usize w i18
    let r ←
      outer.params.read_level
        {
          mu := i,
          lu := i1,
          nn := i2,
          nb := i3,
          na := i4,
          mi := i5,
          sl := i6,
          cut := i7
        } (i8 = 0#usize) before (Array.make 4#usize [ i10, i13, i16, i19 ])
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let before1 ← lift (UScalar.cast .U64 val.n)
      let levels1 ← alloc.vec.Vec.push levels val
      ok (cont (iter1, levels1, before1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec outer.params.Level) (core.convert.FromSame base.Error)
          residual
      ok (done r1)

/-- [aggregate_verify::outer::params::read_levels]: loop 0:
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.params.read_levels_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.U64) (w : Slice Std.U64)
  (levels : alloc.vec.Vec outer.params.Level) (before : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec outer.params.Level) base.Error)
  := do
  loop
    (fun (iter1, levels1, before1) => outer.params.read_levels_loop.body i i1
      i2 i3 i4 i5 i6 i7 w iter1 levels1 before1)
    (iter, levels, before)

/-- [aggregate_verify::outer::params::read_levels]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.read_levels
  (lay : base.Layout) (w : Slice Std.U64) :
  Result (core.result.Result (alloc.vec.Vec outer.params.Level) base.Error)
  := do
  let before ← lift (UScalar.cast .U64 lay.mu)
  let i := Slice.len w
  let i1 ← i / 4#usize
  outer.params.read_levels_loop { start := 0#usize, «end» := i1 } lay.mu 
    lay.lu lay.nn lay.nb lay.na lay.mi lay.sl lay.cut w (alloc.vec.Vec.new
    outer.params.Level) before

/-- [aggregate_verify::outer::params::{aggregate_verify::outer::params::Params}::nonce_bits_after_front]: loop body 0:
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.params.Params.nonce_bits_after_front_loop.body
  (v : alloc.vec.Vec outer.params.Level)
  (iter : core.ops.range.Range Std.Usize) (levels : Std.Usize)
  (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (levels, last))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        outer.params.Level) v i
    let i1 ← outer.params.pow_width 4#usize
    let i2 ← l.k * i1
    let i3 ← lift (core.num.Usize.saturating_sub l.k 1#usize)
    let i4 ← outer.params.pow_width 1#usize
    let i5 ← i3 * i4
    let i6 ← i2 + i5
    let i7 ← outer.params.nonce_width l.gq
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← i6 + i8
    let levels1 ← levels + i9
    ok (cont (iter1, levels1, l.n))

/-- [aggregate_verify::outer::params::{aggregate_verify::outer::params::Params}::nonce_bits_after_front]: loop 0:
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.params.Params.nonce_bits_after_front_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec outer.params.Level) (levels : Std.Usize)
  (last : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, levels1, last1) =>
      outer.params.Params.nonce_bits_after_front_loop.body v iter1 levels1
      last1)
    (iter, levels, last)

/-- [aggregate_verify::outer::params::{aggregate_verify::outer::params::Params}::nonce_bits_after_front]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.Params.nonce_bits_after_front
  (self : outer.params.Params) : Result Std.Usize := do
  let m ← base.Layout.m self.lay
  let i ← m + 7#usize
  let i1 ← outer.params.pow_width i
  let i2 ← m - 5#usize
  let i3 ← outer.params.pow_width 3#usize
  let i4 ← i2 * i3
  let i5 ← i1 + i4
  let i6 ← outer.params.pow_width 4#usize
  let i7 ← 5#usize * i6
  let rows ← i5 + i7
  let i8 := alloc.vec.Vec.len self.levels
  let (levels, last) ←
    outer.params.Params.nonce_bits_after_front_loop
      { start := 0#usize, «end» := i8 } self.levels 0#usize 0#usize
  let i9 ← outer.params.nonce_width self.gm
  let i10 ← lift (UScalar.cast .Usize i9)
  let i11 ← rows + i10
  let i12 ← i11 + levels
  let i13 ← outer.params.pow_width 2#usize
  let i14 ← last * i13
  i12 + i14

/-- [aggregate_verify::outer::params::FORMAT]
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.outer.params.FORMAT : Std.U64 := 5#u64

/-- [aggregate_verify::outer::params::{aggregate_verify::outer::params::Params}::from_words]:
    Source: 'aggregate/verify/src/outer/params.rs' -/
def _root_.aggregate_verify.outer.params.Params.from_words
  (w : Slice Std.U64) (stack : layout.Stack) :
  Result (core.result.Result outer.params.Params base.Error)
  := do
  let i := Slice.len w
  if i < 8#usize
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) w
        { «end» := 8#usize }
    let r ← base.Layout.from_words s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← layout.check_layout val stack
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 := Slice.len w
        if i1 < 14#usize
        then ok (core.result.Result.Err base.Error.Encoding)
        else
          let i2 ← Slice.index_usize w 8#usize
          if i2 != outer.params.FORMAT
          then ok (core.result.Result.Err base.Error.Encoding)
          else
            let i3 ← Slice.index_usize w 10#usize
            if i3 < 2#u64
            then ok (core.result.Result.Err base.Error.Encoding)
            else
              let i4 ← Slice.index_usize w 10#usize
              if i4 > 4#u64
              then ok (core.result.Result.Err base.Error.Encoding)
              else
                let i5 := Slice.len w
                let «end» ← i5 - 3#usize
                let gm ← Slice.index_usize w 9#usize
                let nl ← Slice.index_usize w 10#usize
                let acc_vars ← Slice.index_usize w «end»
                let i6 ← «end» + 1#usize
                let payload ← Slice.index_usize w i6
                let i7 ← «end» + 2#usize
                let ix ← Slice.index_usize w i7
                let i8 ← «end» - 11#usize
                let i9 ← lift (UScalar.cast .U64 i8)
                let i10 ← 4#u64 * nl
                if i9 != i10
                then ok (core.result.Result.Err base.Error.Encoding)
                else
                  let i11 ← 1#u64 <<< 10#i32
                  if acc_vars > i11
                  then ok (core.result.Result.Err base.Error.Encoding)
                  else
                    let i12 ← 1#u64 <<< 16#i32
                    if payload > i12
                    then ok (core.result.Result.Err base.Error.Encoding)
                    else
                      if ix >= layout.MAX_KINDS
                      then ok (core.result.Result.Err base.Error.Encoding)
                      else
                        let s1 ←
                          core.slice.index.Slice.index
                            (core.slice.index.SliceIndexRangeUsizeSlice
                            Std.U64) w { start := 11#usize, «end» }
                        let r2 ← outer.params.read_levels val s1
                        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                        match cf2 with
                        | core.ops.control_flow.ControlFlow.Continue val1 =>
                          let r3 ← outer.params.grinding gm
                          let cf3 ←
                            core.result.Result.Insts.CoreOpsTry.branch r3
                          match cf3 with
                          | core.ops.control_flow.ControlFlow.Continue val2 =>
                            let i13 ← lift (UScalar.cast .Usize acc_vars)
                            let i14 ← lift (UScalar.cast .Usize payload)
                            let r4 ← outer.params.front_nonce_bits val
                            let cf4 ←
                              core.result.Result.Insts.CoreOpsTry.branch r4
                            match cf4 with
                            | core.ops.control_flow.ControlFlow.Continue val3
                              =>
                              let i15 ←
                                outer.params.Params.nonce_bits_after_front
                                  {
                                    ix,
                                    lay := val,
                                    gm := val2,
                                    levels := val1,
                                    acc_vars := i13,
                                    payload := i14,
                                    nonce_bits := 0#usize
                                  }
                              let i16 ← val3 + i15
                              ok (core.result.Result.Ok
                                {
                                  ix,
                                  lay := val,
                                  gm := val2,
                                  levels := val1,
                                  acc_vars := i13,
                                  payload := i14,
                                  nonce_bits := i16
                                })
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                outer.params.Params (core.convert.FromSame
                                base.Error) residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              outer.params.Params (core.convert.FromSame
                              base.Error) residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            outer.params.Params (core.convert.FromSame
                            base.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          outer.params.Params (core.convert.FromSame base.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.params.Params (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::outer::params::SAMPLES]
    Source: 'aggregate/verify/src/outer/params.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.outer.params.SAMPLES : Std.Usize := 5#usize

end aggregate_verify
