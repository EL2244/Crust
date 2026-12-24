-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
import Rust.PingoKeys.Funs.AllocSrcAlloc
import Rust.PingoKeys.Funs.CoreSrcOption
import Rust.PingoKeys.Funs.Memory
import Rust.PingoKeys.Funs.Ramp
import Rust.PingoKeys.Funs.Shape
import Rust.PingoKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::key::FRACTION]
    Source: 'glaze/shared/src/key.rs' -/
@[global_simps, irreducible]
def _root_.pingo.key.FRACTION : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize ramp.GRID)
  let i1 ← ramp.SIZE
  let i2 ← i1 * i
  i2 / 8#usize

/-- [pingo::key::IMAGE]
    Source: 'glaze/shared/src/key.rs' -/
@[global_simps, irreducible]
def _root_.pingo.key.IMAGE : Result Std.Usize := do
  let i ← params.K
  let i1 ← 256#usize * i
  let i2 ← i1 * 23#usize
  i2 / 8#usize

/-- [pingo::key::inverse]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.inverse_loop.body
  (x : Std.U32)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (out : Std.U32) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.I32)) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      iter
  match o with
  | none => ok (done out)
  | some bit =>
    let out1 ← mldsa.ring.mul out out
    let i ← mldsa.ring.Q - 2#u32
    let i1 ← i >>> bit
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then let out2 ← mldsa.ring.mul out1 x
         ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [pingo::key::inverse]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.inverse_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (x : Std.U32) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => key.inverse_loop.body x iter1 out1)
    (iter, out)

/-- [pingo::key::inverse]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.inverse (x : Std.U32) : Result Std.U32 := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      { start := 0#i32, «end» := 23#i32 }
  key.inverse_loop iter x 1#u32

/-- [pingo::key::image]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.image_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (core.result.Result (alloc.vec.Vec (Array Std.U32
    256#usize)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
    if i >= mldsa.ring.Q
    then ok (done (core.result.Result.Err Abort.Malformed))
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          values c
      let i2 ← c / 256#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) out i2
      let i3 ← c % 256#usize
      let a1 ← Array.update a i3 i1
      let v := index_mut_back a1
      ok (cont (iter1, v))

/-- [pingo::key::image]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.image_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U32 256#usize)) Abort)
  := do
  loop
    (fun (iter1, out1) => key.image_loop.body values iter1 out1)
    (iter, out)

/-- [pingo::key::image]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.image
  (bytes : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U32 256#usize)) Abort)
  := do
  let i ← params.K
  let i1 ← 256#usize * i
  let r ← wire.unpack bytes 23#u32 i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 256#usize 0#u32
    let i2 ← params.K
    let out ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
        a i2
    let i3 ← params.K
    let i4 ← 256#usize * i3
    key.image_loop { start := 0#usize, «end» := i4 } val out
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U32 256#usize)) (core.convert.FromSame Abort)
      residual

/-- [pingo::key::rest_of_record]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.rest_of_record_loop.body
  (t : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize t j
    let s ← lift (Array.to_slice a)
    let out1 ← wire.pack s 23#u32 out
    ok (cont (iter1, out1))

/-- [pingo::key::rest_of_record]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.rest_of_record_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.rest_of_record_loop.body t iter1 out1)
    (iter, out)

/-- [pingo::key::rest_of_record]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.rest_of_record
  (rho : Array Std.U8 32#usize) (fraction : Slice Std.U32)
  (t : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice rho)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let out2 ← wire.pack fraction ramp.GRID out1
  let i ← params.K
  key.rest_of_record_loop { start := 0#usize, «end» := i } t out2

/-- [pingo::key::record]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.record
  (names1 : Array (Array Std.U8 64#usize) 4#usize)
  (rho : Array Std.U8 32#usize) (fraction : Slice Std.U32)
  (t : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← key.FRACTION
  let i1 ← 288#usize + i
  let i2 ← key.IMAGE
  let i3 ← i1 + i2
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let a ← Array.index_usize names1 0#usize
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a1 ← Array.index_usize names1 1#usize
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let a2 ← Array.index_usize names1 2#usize
  let s2 ← lift (Array.to_slice a2)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let a3 ← Array.index_usize names1 3#usize
  let s3 ← lift (Array.to_slice a3)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  key.rest_of_record rho fraction t out4

/-- [pingo::key::split]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.split_loop.body
  (high : Array Std.U32 256#usize) (low : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (t1 : Array Std.I64 256#usize)
  (t0 : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize) × (Array Std.I64 256#usize)) ((Array Std.I64 256#usize) × (Array
    Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some i =>
    let i1 ← Array.index_usize high i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a ← Array.update t1 i i2
    let i3 ← Array.index_usize low i
    let i4 ← lift (IScalar.cast .I64 i3)
    let a1 ← Array.update t0 i i4
    ok (cont (iter1, a, a1))

/-- [pingo::key::split]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.split_loop
  (iter : core.ops.range.Range Std.Usize) (t1 : Array Std.I64 256#usize)
  (t0 : Array Std.I64 256#usize) (high : Array Std.U32 256#usize)
  (low : Array Std.I32 256#usize) :
  Result ((Array Std.I64 256#usize) × (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, t11, t01) => key.split_loop.body high low iter1 t11 t01)
    (iter, t1, t0)

/-- [pingo::key::split]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.split
  (t : Array Std.U32 256#usize) (t1 : Array Std.I64 256#usize)
  (t0 : Array Std.I64 256#usize) :
  Result ((Array Std.I64 256#usize) × (Array Std.I64 256#usize))
  := do
  let (high, low) ← mldsa.round.power2rounds t
  key.split_loop { start := 0#usize, «end» := 256#usize } t1 t0 high low

/-- [pingo::key::public]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.public_loop.body
  (t : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some j =>
    let a ← Slice.index_usize t j
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t1 j
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) t0 j
    let (a3, a4) ← key.split a a1 a2
    let t01 := index_mut_back1 a4
    let t11 := index_mut_back a3
    ok (cont (iter1, t11, t01))

/-- [pingo::key::public]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.public_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => key.public_loop.body t iter1 t11 t01)
    (iter, t1, t0)

/-- [pingo::key::public]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.public
  (rho : Array Std.U8 32#usize) (t : Slice (Array Std.U32 256#usize)) :
  Result glaze.fips.Public
  := do
  let a := Array.repeat 256#usize 0#i64
  let i ← params.K
  let t1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let a1 := Array.repeat 256#usize 0#i64
  let i1 ← params.K
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 i1
  let i2 ← params.K
  let (t11, t01) ← key.public_loop { start := 0#usize, «end» := i2 } t t1 t0
  let s := alloc.vec.Vec.deref t11
  let s1 := alloc.vec.Vec.deref t01
  glaze.fips.Public.from_parts params.FORMAT rho s s1

/-- [pingo::key::fraction]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.fraction_loop.body
  (steps : Slice Std.U32) (step : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize steps c
    let i1 ← mldsa.ring.mul i step
    let i2 ← c / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i2
    let i3 ← c % 256#usize
    let a1 ← Array.update a i3 i1
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [pingo::key::fraction]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.fraction_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice Std.U32)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (step : Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => key.fraction_loop.body steps step iter1 out1)
    (iter, out)

/-- [pingo::key::fraction]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.fraction
  (steps : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.L
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 ← 1#u32 <<< ramp.GRID
  let step ← key.inverse i1
  let i2 ← params.L
  let i3 ← 256#usize * i2
  key.fraction_loop { start := 0#usize, «end» := i3 } steps out step

/-- [pingo::key::kid]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.kid (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 105#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x record
  mldsa.keccak.Xof.digest64 x1

/-- [pingo::key::{pingo::key::Group}::read]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Group.read
  (row : params.Row) (did : Array Std.U8 64#usize) (record : Slice Std.U8) :
  Result (core.result.Result key.Group Abort)
  := do
  let r ← wire.Reader.new record
  let (r1, r2) ← wire.Reader.array 64#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← wire.Reader.array 64#usize r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← wire.Reader.take r4 64#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r7, r8) ← wire.Reader.array 64#usize r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r9, r10) ← wire.Reader.array 32#usize r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let i ← key.FRACTION
            let (r11, r12) ← wire.Reader.take r10 i
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let i1 ← ramp.SIZE
              let r13 ← wire.unpack val4 ramp.GRID i1
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let i2 ← key.IMAGE
                let (r14, r15) ← wire.Reader.take r12 i2
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val6 =>
                  let r16 ← key.image val6
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r16
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val7 =>
                    let r17 ← wire.Reader.done r15
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r17
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let b ←
                        core.array.equality.PartialEqArray.ne
                          core.cmp.PartialEqU8 val did
                      if b
                      then ok (core.result.Result.Err Abort.Refused)
                      else
                        let o ← params.row row.t row.n row.active
                        let b1 ←
                          core.cmp.PartialEq.ne.trait_default
                            (core.option.Option.Insts.CoreCmpPartialEqOption
                            params.Row.Insts.CoreCmpPartialEqRow) o (some row)
                        if b1
                        then ok (core.result.Result.Err Abort.Refused)
                        else
                          let s := alloc.vec.Vec.deref val5
                          let fraction ← key.fraction s
                          let s1 := alloc.vec.Vec.deref val7
                          let «public» ← key.public val3 s1
                          let d ← params.derive row
                          let a ← key.kid record
                          let t ← steer.Table.new «public» row.dev2
                          let s2 ← nonce.Samplers.new row
                          let o1 ← ramp.Ramp.new row
                          let r18 ← core.option.Option.ok_or o1 Abort.Refused
                          let cf10 ←
                            core.result.Result.Insts.CoreOpsTry.branch r18
                          match cf10 with
                          | core.ops.control_flow.ControlFlow.Continue val8 =>
                            ok (core.result.Result.Ok
                              {
                                d,
                                kid := a,
                                «public»,
                                fraction,
                                steering := t,
                                samplers := s2,
                                ramp := val8,
                                sid := val1,
                                salt := val2,
                                did := val
                              })
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                              key.Group (core.convert.FromSame Abort) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        key.Group (core.convert.FromSame Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.Group (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.Group (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.Group (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Group (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Group (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Group (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Group (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Group (core.convert.FromSame Abort) residual

/-- [pingo::key::{pingo::key::Group}::admits]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Group.admits_loop.body
  (i : Std.Usize) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some i1 =>
    let i2 ← Slice.index_usize set i1
    let (iter2, b) ←
      if i2 < i
      then
        do
        let b1 : Bool ←
          if i1 = 0#usize
          then ok true
          else
            do
            let i3 ← i1 - 1#usize
            let i4 ← Slice.index_usize set i3
            let i5 ← Slice.index_usize set i1
            ok (i4 < i5)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, fine && b))

/-- [pingo::key::{pingo::key::Group}::admits]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Group.admits_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (set : Slice Std.Usize) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => key.Group.admits_loop.body i set iter1 fine1)
    (iter, fine)

/-- [pingo::key::{pingo::key::Group}::admits]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Group.admits
  (self : key.Group) (set : Slice Std.Usize) : Result Bool := do
  let i := Slice.len set
  let i1 := Slice.len set
  key.Group.admits_loop { start := 0#usize, «end» := i1 } self.d.row.n set (i =
    self.d.row.t)

/-- [pingo::key::{pingo::key::Group}::active]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Group.active_loop.body
  (set : Slice Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let i1 ← Slice.index_usize set i
    let i2 ← 1#u64 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [pingo::key::{pingo::key::Group}::active]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Group.active_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => key.Group.active_loop.body set places iter1 out1)
    (iter, out)

/-- [pingo::key::{pingo::key::Group}::active]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Group.active
  (self : key.Group) (set : Slice Std.Usize) (turn : Std.Usize) :
  Result Std.U64
  := do
  let places ← params.Row.actives self.d.row turn
  let i := alloc.vec.Vec.len places
  key.Group.active_loop { start := 0#usize, «end» := i } set places 0#u64

/-- [pingo::key::{impl core::ops::drop::Drop for pingo::key::Turn}::drop]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Turn.Insts.CoreOpsDropDrop.drop
  (self : key.Turn) : Result key.Turn := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.share
  ok { self with share := v }

/-- [pingo::key::{pingo::key::Turn}::new::{impl core::ops::function::FnOnce<(glaze::key::KeyCheck,), pingo::Abort> for pingo::key::{pingo::key::Turn}::new::{closure}}::call_once]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort.call_once
  (c : key.Turn.new.closure) (tupled_args : glaze.key.KeyCheck) :
  Result Abort
  := do
  ok Abort.Own

/-- Trait implementation: [pingo::key::{pingo::key::Turn}::new::{impl core::ops::function::FnOnce<(glaze::key::KeyCheck,), pingo::Abort> for pingo::key::{pingo::key::Turn}::new::{closure}}]
    Source: 'glaze/shared/src/key.rs' -/
@[reducible]
def _root_.pingo.key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort :
  core.ops.function.FnOnce key.Turn.new.closure glaze.key.KeyCheck Abort := {
  call_once :=
    key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort.call_once
}

/-- [pingo::key::{pingo::key::Turn}::new]: loop body 1:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Turn.new_loop0_loop0.body
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← Slice.index_usize share j
    let i1 ← Array.index_usize a i
    let i2 ← mldsa.ring.reduce_signed i1
    let i3 ← mldsa.ring.mul i2 inverse
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v j
    let a2 ← Array.update a1 i i3
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [pingo::key::{pingo::key::Turn}::new]: loop 1:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Turn.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => key.Turn.new_loop0_loop0.body share inverse j iter1 v1)
    (iter, v)

/-- [pingo::key::{pingo::key::Turn}::new]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Turn.new_loop0.body
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let v1 ←
      key.Turn.new_loop0_loop0 { start := 0#usize, «end» := 256#usize } share
        inverse v j
    ok (cont (iter1, v1))

/-- [pingo::key::{pingo::key::Turn}::new]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Turn.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.I64 256#usize)) (inverse : Std.U32)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => key.Turn.new_loop0.body share inverse iter1 v1)
    (iter, v)

/-- [pingo::key::{pingo::key::Turn}::new]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Turn.new
  (g : key.Group) (share : Slice (Array Std.I64 256#usize))
  (rest : Slice (Array Std.I64 256#usize)) :
  Result (core.result.Result key.Turn Abort)
  := do
  let i := Slice.len share
  let i1 ← params.L
  let i2 ← params.K
  let i3 ← i1 + i2
  if i != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 := Slice.len rest
    let i5 ← params.L
    let i6 ← params.K
    let i7 ← i5 + i6
    if i4 != i7
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let scale ← ramp.Ramp.scale g.ramp
      let i8 ← lift (IScalar.hcast .U32 scale)
      let inverse ← key.inverse i8
      let r ← shape.shape g.d rest scale
      let r1 ←
        core.result.Result.map_err
          key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort r
          ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a := Array.repeat 256#usize 0#u32
        let i9 ← params.L
        let v ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a i9
        let i10 ← params.L
        let v1 ←
          key.Turn.new_loop0 { start := 0#usize, «end» := i10 } share inverse v
        ok (core.result.Result.Ok { share := v1, shape := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Turn (core.convert.FromSame Abort) residual

/-- [pingo::key::{impl core::ops::drop::Drop for pingo::key::Key}::drop]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Key.Insts.CoreOpsDropDrop.drop (self : key.Key) : Result key.Key := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  ok { self with pairs := v }

/-- [pingo::key::{impl core::ops::drop::Drop for pingo::key::Store}::drop]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.Insts.CoreOpsDropDrop.drop
  (self : key.Store) : Result key.Store := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seeds
  ok { self with seeds := v }

/-- [pingo::key::held]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.held_loop.body
  (party : Std.Usize) (all : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all m
    let i1 ← i >>> party
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all
          m
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::key::held]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.held_loop
  (iter : core.ops.range.Range Std.Usize) (party : Std.Usize)
  (all : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => key.held_loop.body party all iter1 out1)
    (iter, out)

/-- [pingo::key::held]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.held
  (ramp1 : ramp.Ramp) (party : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let r ← ramp.Ramp.holders ramp1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← ramp.Ramp.held ramp1
    let r1 ← memory.space Std.U64 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := alloc.vec.Vec.len val
      let out ← key.held_loop { start := 0#usize, «end» := i1 } party val val1
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual

/-- [pingo::key::root]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.root_loop.body
  (group : Std.U64) (held : Slice Std.U64) (seeds1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let i ← Slice.index_usize held m
    let i1 ← lift (i &&& group)
    if i1 = group
    then
      let i2 ← 32#usize * m
      let i3 ← 32#usize * m
      let i4 ← i3 + 32#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds1
          { start := i2, «end» := i4 }
      let x1 ← mldsa.keccak.Xof.absorb x s
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [pingo::key::root]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.root_loop
  (iter : core.ops.range.Range Std.Usize) (group : Std.U64)
  (held : Slice Std.U64) (seeds1 : Slice Std.U8) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => key.root_loop.body group held seeds1 iter1 x1)
    (iter, x)

/-- [pingo::key::root]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.root
  (sid : Array Std.U8 64#usize) (group : Std.U64) (held : Slice Std.U64)
  (seeds1 : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let x ← ramp.root sid group
  let i := Slice.len held
  let x1 ← key.root_loop { start := 0#usize, «end» := i } group held seeds1 x
  let a ← mldsa.keccak.Xof.digest64 x1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [pingo::key::noises_under]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.noises_under_loop.body
  (ramp1 : ramp.Ramp) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (party : Std.Usize) (held : Slice Std.U64)
  (seeds1 : Slice Std.U8) (groups : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
  Std.I32 256#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
    256#usize)))))) (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec
    (Std.U64 × (alloc.vec.Vec (Array Std.I32 256#usize))))) × Bool) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (out, good)))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        groups m
    let i1 ← i >>> party
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))))) out
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          groups m
      let i4 ← params.L
      let i5 ← params.K
      let i6 ← i4 + i5
      let a := Array.repeat 256#usize 0#i32
      let r ←
        memory.zeros (core.clone.CloneArray 256#usize core.clone.CloneI32) i6 a
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v1 ← alloc.vec.Vec.push v (i3, val)
        let out1 := deref_mut_back v1
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I32.Insts.ZeroizeDefaultIsZeroes))))) out1
        let i7 := alloc.vec.Vec.len v2
        let last ← i7 - 1#usize
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            groups m
        let i9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            groups m
        let z ← key.root sid i9 held seeds1
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let (v3, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I32.Insts.ZeroizeDefaultIsZeroes))))) out1
        let ((i10, v4), index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Std.U64 × (alloc.vec.Vec (Array Std.I32 256#usize)))) v3 last
        let (s, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v4)
        let (b, s1) ← ramp.Ramp.impl.noise ramp1 salt i8 a1 s
        let v5 := deref_mut_back2 s1
        let v6 := index_mut_back (i10, v5)
        let out2 := deref_mut_back1 v6
        ok (cont (iter1, good && b, out2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
            Std.I32 256#usize))))) × Bool) (core.convert.FromSame Abort)
            residual
        ok (done r1)
    else ok (cont (iter1, good, out))

/-- [pingo::key::noises_under]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.noises_under_loop
  (iter : core.ops.range.Range Std.Usize) (ramp1 : ramp.Ramp)
  (sid : Array Std.U8 64#usize) (salt : Array Std.U8 64#usize)
  (party : Std.Usize) (held : Slice Std.U64) (seeds1 : Slice Std.U8)
  (groups : alloc.vec.Vec Std.U64) (good : Bool)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
  Std.I32 256#usize))))) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Std.U64 ×
    (alloc.vec.Vec (Array Std.I32 256#usize))))) × Bool) Abort)
  := do
  loop
    (fun (iter1, good1, out1) => key.noises_under_loop.body ramp1 sid salt
      party held seeds1 groups iter1 good1 out1)
    (iter, good, out)

/-- [pingo::key::noises_under]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.noises_under
  (ramp1 : ramp.Ramp) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (party : Std.Usize) (held : Slice Std.U64)
  (seeds1 : Slice Std.U8) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Std.U64 ×
    (alloc.vec.Vec (Array Std.I32 256#usize))))) × Bool) Abort)
  := do
  let r ← ramp.Ramp.groups ramp1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let r1 ←
      memory.space (Std.U64 × (alloc.vec.Vec (Array Std.I32 256#usize))) i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let out ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes))))) val1
      let i1 := alloc.vec.Vec.len val
      key.noises_under_loop { start := 0#usize, «end» := i1 } ramp1 sid salt
        party held seeds1 val true out
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
        Std.I32 256#usize))))) × Bool) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
      Std.I32 256#usize))))) × Bool) (core.convert.FromSame Abort) residual

/-- [pingo::key::noises]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.noises
  (ramp1 : ramp.Ramp) (names1 : Array (Array Std.U8 64#usize) 2#usize)
  (party : Std.Usize) (held : Slice Std.U64) (seeds1 : Slice Std.U8) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Std.U64 ×
    (alloc.vec.Vec (Array Std.I32 256#usize))))) × Bool) Abort)
  := do
  let a ← Array.index_usize names1 0#usize
  let a1 ← Array.index_usize names1 1#usize
  key.noises_under ramp1 a a1 party held seeds1

/-- [pingo::key::seed_of]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.seed_of
  (kid : Array Std.U8 64#usize) (group : Std.U64) (root : mldsa.keccak.Xof) :
  Result (Array Std.U8 32#usize)
  := do
  let a ← mldsa.keccak.Xof.digest64 root
  let root1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 105#u8, 103#u8, 109#u8, 97#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice kid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a1 ← lift (core.num.U64.to_le_bytes group)
  let s2 ← lift (Array.to_slice a1)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) root1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest32 x3

/-- [pingo::key::CHUNK]
    Source: 'glaze/shared/src/key.rs' -/
@[global_simps, irreducible] def _root_.pingo.key.CHUNK : Std.Usize := 32#usize

/-- [pingo::key::{pingo::key::Store}::new]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.new
  (group : alloc.sync.Arc key.Group) (party : Std.Usize)
  (seeds1 : alloc.vec.Vec Std.U8) :
  Result (core.result.Result key.Store Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
  if party >= g.d.row.n
  then ok (core.result.Result.Err Abort.Refused)
  else
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
    let r ← key.held g1.ramp party
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := alloc.vec.Vec.len seeds1
      let i1 := alloc.vec.Vec.len val
      let i2 ← 32#usize * i1
      if i = i2
      then
        ok (core.result.Result.Ok
          { group, party, held := val, seeds := seeds1 })
      else ok (core.result.Result.Err Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Store (core.convert.FromSame Abort) residual

/-- [pingo::key::{pingo::key::Store}::place]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.place_loop.body
  (self : key.Store) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    Std.Usize Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Err Abort.Refused))
  | some p =>
    let i ← Slice.index_usize set p
    if i = self.party
    then
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let b ← key.Group.admits g set
      if b
      then ok (done (core.result.Result.Ok p))
      else ok (cont iter1)
    else ok (cont iter1)

/-- [pingo::key::{pingo::key::Store}::place]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.place_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Store)
  (set : Slice Std.Usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  loop
    (fun iter1 => key.Store.place_loop.body self set iter1)
    iter

/-- [pingo::key::{pingo::key::Store}::place]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.place
  (self : key.Store) (set : Slice Std.Usize) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let i := Slice.len set
  key.Store.place_loop { start := 0#usize, «end» := i } self set

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop0.body
  (set : Slice Std.Usize) (sid : Array Std.U8 64#usize)
  (sets : alloc.vec.Vec Std.U32) (all : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (index : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec mldsa.keccak.Xof)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec mldsa.keccak.Xof)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (index, groups))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        a
    let i1 ← lift (all ^^^ i)
    let i2 ← lift (UScalar.cast .Usize i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        index i2
    let i3 ← lift (UScalar.cast .U32 a)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        a
    let i5 ← seeds.group set i4
    let x ← ramp.root sid i5
    let groups1 ← alloc.vec.Vec.push groups x
    let index1 := index_mut_back i3
    ok (cont (iter1, index1, groups1))

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop0
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (sid : Array Std.U8 64#usize) (sets : alloc.vec.Vec Std.U32) (all : Std.U32)
  (index : alloc.vec.Vec Std.U32) (groups : alloc.vec.Vec mldsa.keccak.Xof) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  loop
    (fun (iter1, index1, groups1) => key.Store.seeds_of_loop0.body set sid sets
      all iter1 index1 groups1)
    (iter, index, groups)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 1:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop1.body
  (i : Std.Usize) (set : Slice Std.Usize) (sid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some p =>
    let i1 ← 1#u64 <<< i
    let i2 ← Slice.index_usize set p
    let i3 ← 1#u64 <<< i2
    let i4 ← lift (i1 ||| i3)
    let x ← ramp.root sid i4
    let pairs1 ← alloc.vec.Vec.push pairs x
    ok (cont (iter1, pairs1))

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 1:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (set : Slice Std.Usize) (sid : Array Std.U8 64#usize)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, pairs1) => key.Store.seeds_of_loop1.body i set sid iter1
      pairs1)
    (iter, pairs)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 3:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop2_loop0.body
  (v : alloc.vec.Vec Std.U64) (set : Slice Std.Usize) (me : Std.Usize)
  (m : Std.Usize) (seed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof) (inside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof) × Std.U32) ((alloc.vec.Vec mldsa.keccak.Xof) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, inside))
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i1 ← Slice.index_usize set p
    let i2 ← i >>> i1
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let i4 ← lift (core.convert.num.FromU32Bool.from (p != me))
      let i5 ← i4 <<< p
      let inside1 ← lift (inside ||| i5)
      let (x, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          mldsa.keccak.Xof) pairs p
      let x1 ← mldsa.keccak.Xof.absorb x seed
      let pairs1 := index_mut_back x1
      ok (cont (iter1, pairs1, inside1))
    else ok (cont (iter1, pairs, inside))

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 3:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (set : Slice Std.Usize) (me : Std.Usize)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof) (m : Std.Usize)
  (seed : Slice Std.U8) (inside : Std.U32) :
  Result ((alloc.vec.Vec mldsa.keccak.Xof) × Std.U32)
  := do
  loop
    (fun (iter1, pairs1, inside1) => key.Store.seeds_of_loop2_loop0.body v set
      me m seed iter1 pairs1 inside1)
    (iter, pairs, inside)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 4:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop2_loop1.body
  (me : Std.Usize) (index : alloc.vec.Vec Std.U32) (seed : Slice Std.U8)
  (inside : Std.U32) (want : Std.U32) (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (some1 : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec mldsa.keccak.Xof) × Std.U32)
    (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  if some1 != 0#u32
  then
    let i ← core.num.U32.count_ones some1
    let groups1 ←
      if i = want
      then
        do
        let i1 ← 1#u32 <<< me
        let i2 ← lift (some1 ||| i1)
        let i3 ← lift (UScalar.cast .Usize i2)
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            index i3
        let i5 ← lift (UScalar.cast .Usize i4)
        let (x, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            mldsa.keccak.Xof) groups i5
        let x1 ← mldsa.keccak.Xof.absorb x seed
        ok (index_mut_back x1)
      else ok groups
    let i1 ← some1 - 1#u32
    let some2 ← lift (i1 &&& inside)
    ok (cont (groups1, some2))
  else ok (done groups)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 4:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop2_loop1
  (me : Std.Usize) (index : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof) (seed : Slice Std.U8)
  (inside : Std.U32) (want : Std.U32) (some1 : Std.U32) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (groups1, some2) => key.Store.seeds_of_loop2_loop1.body me index seed
      inside want groups1 some2)
    (groups, some1)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 2:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop2.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (set : Slice Std.Usize) (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (index : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof) × (alloc.vec.Vec mldsa.keccak.Xof)) ((alloc.vec.Vec
    mldsa.keccak.Xof) × (alloc.vec.Vec mldsa.keccak.Xof)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (groups, pairs))
  | some m =>
    let i2 ← 32#usize * m
    let i3 ← 32#usize * m
    let i4 ← i3 + 32#usize
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i2, «end» := i4 }
    let (pairs1, inside) ←
      key.Store.seeds_of_loop2_loop0 { start := 0#usize, «end» := i } v set me
        pairs m seed 0#u32
    let i5 ← i - i1
    let i6 ← i5 - 1#usize
    let want ← lift (UScalar.cast .U32 i6)
    let i7 ← core.num.U32.count_ones inside
    let some1 ← if i7 >= want
                then ok inside
                else ok 0#u32
    let groups1 ←
      key.Store.seeds_of_loop2_loop1 me index groups seed inside want some1
    ok (cont (iter1, groups1, pairs1))

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 2:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U8) (set : Slice Std.Usize) (me : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (index : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof) :
  Result ((alloc.vec.Vec mldsa.keccak.Xof) × (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  loop
    (fun (iter1, groups1, pairs1) => key.Store.seeds_of_loop2.body v v1 set me
      i i1 index iter1 groups1 pairs1)
    (iter, groups, pairs)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 5:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop3.body
  (set : Slice Std.Usize) (kid : Array Std.U8 64#usize)
  (sets : alloc.vec.Vec Std.U32) (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (iter : core.ops.range.Range Std.Usize)
  (of_sets : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done of_sets)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        a
    let i1 ← seeds.group set i
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Xof) groups a
    let x1 ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x
    let a1 ← key.seed_of kid i1 x1
    let of_sets1 ← alloc.vec.Vec.push of_sets a1
    ok (cont (iter1, of_sets1))

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 5:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop3
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (kid : Array Std.U8 64#usize) (sets : alloc.vec.Vec Std.U32)
  (groups : alloc.vec.Vec mldsa.keccak.Xof)
  (of_sets : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, of_sets1) => key.Store.seeds_of_loop3.body set kid sets groups
      iter1 of_sets1)
    (iter, of_sets)

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop body 6:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.seeds_of_loop4.body
  (i : Std.Usize) (set : Slice Std.Usize) (kid : Array Std.U8 64#usize)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof)
  (iter : core.ops.range.Range Std.Usize)
  (of_pairs : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done of_pairs)
  | some p =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        of_pairs
    let i1 ← 1#u64 <<< i
    let i2 ← Slice.index_usize set p
    let i3 ← 1#u64 <<< i2
    let i4 ← lift (i1 ||| i3)
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.keccak.Xof) pairs p
    let x1 ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x
    let a ← key.seed_of kid i4 x1
    let v1 ← alloc.vec.Vec.push v a
    let of_pairs1 := deref_mut_back v1
    ok (cont (iter1, of_pairs1))

/-- [pingo::key::{pingo::key::Store}::seeds_of]: loop 6:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.seeds_of_loop4
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (set : Slice Std.Usize) (kid : Array Std.U8 64#usize)
  (pairs : alloc.vec.Vec mldsa.keccak.Xof)
  (of_pairs : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, of_pairs1) => key.Store.seeds_of_loop4.body i set kid pairs
      iter1 of_pairs1)
    (iter, of_pairs)

/-- [pingo::key::{pingo::key::Store}::seeds_of]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.seeds_of
  (self : key.Store) (set : Slice Std.Usize) :
  Result (core.result.Result (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize)))) Abort)
  := do
  let r ← key.Store.place self set
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let sets ← seeds.sets g.d.row.t g.d.row.f val
    let i ← 1#u32 <<< g.d.row.t
    let all ← i - 1#u32
    let i1 ← 1#usize <<< g.d.row.t
    let r1 ← memory.zeros core.clone.CloneU32 i1 0#u32
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 := alloc.vec.Vec.len sets
      let r2 ← memory.space mldsa.keccak.Xof i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← memory.space mldsa.keccak.Xof g.d.row.t
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i3 := alloc.vec.Vec.len sets
          let (index, groups) ←
            key.Store.seeds_of_loop0 { start := 0#usize, «end» := i3 } set
              g2.sid sets all val1 val2
          let pairs ←
            key.Store.seeds_of_loop1 { start := 0#usize, «end» := g.d.row.t }
              self.party set g2.sid val3
          let i4 := alloc.vec.Vec.len self.held
          let (groups1, pairs1) ←
            key.Store.seeds_of_loop2 { start := 0#usize, «end» := i4 }
              self.held self.seeds set val g.d.row.t g.d.row.f index groups
              pairs
          let i5 := alloc.vec.Vec.len groups1
          let r4 ← memory.space (Array Std.U8 32#usize) i5
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let v :=
              alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) g.d.row.t
            let of_pairs ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) v
            let i6 := alloc.vec.Vec.len sets
            let of_sets ←
              key.Store.seeds_of_loop3 { start := 0#usize, «end» := i6 } set
                g1.kid sets groups1 val4
            let of_pairs1 ←
              key.Store.seeds_of_loop4 { start := 0#usize, «end» := g.d.row.t }
                self.party set g1.kid pairs1 of_pairs
            let o ← seeds.Seeds.new set g.d.row.f val of_sets
            let r5 ← core.option.Option.ok_or o Abort.Refused
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              ok (core.result.Result.Ok (val5, of_pairs1))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
                32#usize)))) (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
              32#usize)))) (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
            32#usize)))) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
          32#usize)))) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
        32#usize)))) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (seeds.Seeds × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
      32#usize)))) (core.convert.FromSame Abort) residual

/-- [pingo::key::{pingo::key::Store}::shares_in]: loop body 1:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.shares_in_loop0_loop0.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (list : Slice Std.U64) (g : alloc.sync.Arc key.Group)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (pieces : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (lanes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (good : Bool) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) × Bool)
    ((zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (sums, good))
  | some «from» =>
    let i := alloc.vec.Vec.len v
    let i1 ← «from» + key.CHUNK
    let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let g3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v { start := «from», «end» := «to» }
    let i2 ← 32#usize * «from»
    let i3 ← 32#usize * «to»
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i2, «end» := i3 }
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        pieces
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (b, lanes1, s3) ← ramp.Ramp.pieces g1.ramp g2.sid g3.salt s s1 lanes s2
    let g4 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v { start := «from», «end» := «to» }
    let v3 := deref_mut_back1 s3
    let pieces1 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        pieces1
    let s5 := alloc.vec.Vec.deref v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sums
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let s7 ← ramp.Ramp.add_pieces g4.ramp list s4 s5 s6
    let v6 := deref_mut_back3 s7
    let sums1 := deref_mut_back2 v6
    ok (cont (iter1, sums1, pieces1, lanes1, good && b))

/-- [pingo::key::{pingo::key::Store}::shares_in]: loop 1:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.shares_in_loop0_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (list : Slice Std.U64) (g : alloc.sync.Arc key.Group)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (pieces : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (lanes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (good : Bool) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × Bool)
  := do
  loop
    (fun (iter1, sums1, pieces1, lanes1, good1) =>
      key.Store.shares_in_loop0_loop0.body v v1 list g iter1 sums1 pieces1
      lanes1 good1)
    (iter, sums, pieces, lanes, good)

/-- [pingo::key::{pingo::key::Store}::shares_in]: loop body 2:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.shares_in_loop0_loop1.body
  (i : Std.Usize) (list : Slice Std.U64) (g : alloc.sync.Arc key.Group)
  (width : Std.Usize) (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (noises : zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
  Std.I32 256#usize))))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize)))))) (alloc.vec.Vec
    (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i1 ← Slice.index_usize list a
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i2 ← a * width
    let i3 ← a + 1#usize
    let i4 ← i3 * width
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        v { start := i2, «end» := i4 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes))))) noises
    let z ← ramp.Ramp.finish g1.ramp i i1 s v1
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, out1))

/-- [pingo::key::{pingo::key::Store}::shares_in]: loop 2:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.shares_in_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (list : Slice Std.U64) (g : alloc.sync.Arc key.Group) (width : Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (noises : zeroize.Zeroizing (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array
  Std.I32 256#usize)))))
  (out : alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
  256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  loop
    (fun (iter1, out1) => key.Store.shares_in_loop0_loop1.body i list g width
      sums noises iter1 out1)
    (iter, out)

/-- [pingo::key::{pingo::key::Store}::shares_in]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.shares_in_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (list : Slice Std.U64) (g : alloc.sync.Arc key.Group)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))))) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let width ← ramp.Ramp.width g1.ramp
    let i1 := Slice.len list
    let i2 ← i1 * width
    let r ←
      memory.room core.clone.CloneI64 (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) i2 0#i64
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← params.L
      let i4 ← params.K
      let i5 ← i3 + i4
      let i6 ← key.CHUNK * i5
      let a := Array.repeat 256#usize 0#i32
      let r1 ←
        memory.room (core.clone.CloneArray 256#usize core.clone.CloneI32)
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes)) i6 a
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
        let r2 ← ramp.Ramp.lanes g2.ramp
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let g3 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
          let g4 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
          let g5 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
          let s := alloc.vec.Vec.deref v
          let s1 := alloc.vec.Vec.deref v1
          let r3 ←
            key.noises g3.ramp (Array.make 2#usize [ g4.sid, g5.salt ]) i s s1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (noises, good) := val3
            let i7 := alloc.vec.Vec.len v
            let iter2 ←
              core.iter.traits.iterator.Iterator.step_by.trait_default
                (core.iter.traits.iterator.IteratorRange
                core.iter.range.StepUsize) { start := 0#usize, «end» := i7 }
                key.CHUNK
            let (sums, good1) ←
              key.Store.shares_in_loop0_loop0 iter2 v v1 list g val val1 val2
                good
            if good1
            then
              let i8 := Slice.len list
              let out :=
                alloc.vec.Vec.with_capacity (zeroize.Zeroizing ((alloc.vec.Vec
                  (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
                  256#usize)))) i8
              let i9 := Slice.len list
              let out1 ←
                key.Store.shares_in_loop0_loop1
                  { start := 0#usize, «end» := i9 } i list g width sums noises
                  out
              ok (done (core.result.Result.Ok out1))
            else ok (done (core.result.Result.Err Abort.Own))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array
                Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64
                256#usize))))) (core.convert.FromSame Abort) residual
            ok (done r4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
              256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
              (core.convert.FromSame Abort) residual
          ok (done r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
            256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
            (core.convert.FromSame Abort) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64
          256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
          (core.convert.FromSame Abort) residual
      ok (done r1)
  | some a =>
    let i1 ← Slice.index_usize list a
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i2 ← i1 >>> g1.d.row.n
    let inside : Bool ←
      if i2 = 0#u64
      then
        do
        let i3 ← Slice.index_usize list a
        let i4 ← i3 >>> i
        let i5 ← lift (i4 &&& 1#u64)
        ok (i5 = 1#u64)
      else ok false
    if inside
    then
      let i3 ← Slice.index_usize list a
      let i4 ← core.num.U64.count_ones i3
      let i5 ← lift (UScalar.cast .Usize i4)
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
      if i5 != g2.d.row.active
      then ok (done (core.result.Result.Err Abort.Refused))
      else ok (cont iter1)
    else ok (done (core.result.Result.Err Abort.Refused))

/-- [pingo::key::{pingo::key::Store}::shares_in]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.shares_in_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U8)
  (list : Slice Std.U64) (g : alloc.sync.Arc key.Group) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec
    (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
    Abort)
  := do
  loop
    (fun iter1 => key.Store.shares_in_loop0.body i v v1 list g iter1)
    iter

/-- [pingo::key::{pingo::key::Store}::shares_in]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.shares_in
  (self : key.Store) (list : Slice Std.U64) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing ((alloc.vec.Vec
    (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))))
    Abort)
  := do
  let i := Slice.len list
  key.Store.shares_in_loop0 { start := 0#usize, «end» := i } self.party
    self.held self.seeds list self.group

/-- [pingo::key::{pingo::key::Store}::own_sets]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.own_sets_loop.body
  (i : Std.Usize) (set : Slice Std.Usize) (g : alloc.sync.Arc key.Group)
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some turn =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i1 ← key.Group.active g1 set turn
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
      let i4 ← key.Group.active g2 set turn
      let list1 ← alloc.vec.Vec.push list i4
      ok (cont (iter1, list1))
    else ok (cont (iter1, list))

/-- [pingo::key::{pingo::key::Store}::own_sets]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.own_sets_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (set : Slice Std.Usize) (g : alloc.sync.Arc key.Group)
  (list : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, list1) => key.Store.own_sets_loop.body i set g iter1 list1)
    (iter, list)

/-- [pingo::key::{pingo::key::Store}::own_sets]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.own_sets
  (self : key.Store) (set : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← params.Row.turns g.d.row
  key.Store.own_sets_loop { start := 0#usize, «end» := i } self.party set
    self.group (alloc.vec.Vec.new Std.U64)

/-- [pingo::key::{pingo::key::Store}::turns_of]: loop body 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop_body]
def _root_.pingo.key.Store.turns_of_loop.body
  (i : Std.Usize) (set : Slice Std.Usize)
  (shares : Slice (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize))
  × (alloc.vec.Vec (Array Std.I64 256#usize))))) (g : alloc.sync.Arc key.Group)
  (iter : core.ops.range.Range Std.Usize)
  (turns : alloc.vec.Vec (Option key.Turn)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option key.Turn)) × Std.Usize) (core.result.Result (alloc.vec.Vec (Option
    key.Turn)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok turns))
  | some turn =>
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
    let i1 ← key.Group.active g1 set turn
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global g
      let z ← Slice.index_usize shares next
      let (v, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))) z
      let s := alloc.vec.Vec.deref v
      let z1 ← Slice.index_usize shares next
      let (_, v1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Pair.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)))) z1
      let s1 := alloc.vec.Vec.deref v1
      let r ← key.Turn.new g2 s s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let turns1 ← alloc.vec.Vec.push turns (some val)
        let next1 ← next + 1#usize
        ok (cont (iter1, turns1, next1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Option key.Turn)) (core.convert.FromSame Abort)
            residual
        ok (done r1)
    else
      let turns1 ← alloc.vec.Vec.push turns none
      ok (cont (iter1, turns1, next))

/-- [pingo::key::{pingo::key::Store}::turns_of]: loop 0:
    Source: 'glaze/shared/src/key.rs' -/
@[rust_loop]
def _root_.pingo.key.Store.turns_of_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (set : Slice Std.Usize)
  (shares : Slice (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize))
  × (alloc.vec.Vec (Array Std.I64 256#usize))))) (g : alloc.sync.Arc key.Group)
  (turns : alloc.vec.Vec (Option key.Turn)) (next : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Option key.Turn)) Abort)
  := do
  loop
    (fun (iter1, turns1, next1) => key.Store.turns_of_loop.body i set shares g
      iter1 turns1 next1)
    (iter, turns, next)

/-- [pingo::key::{pingo::key::Store}::turns_of]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.turns_of
  (self : key.Store) (set : Slice Std.Usize)
  (shares : Slice (zeroize.Zeroizing ((alloc.vec.Vec (Array Std.I64 256#usize))
  × (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (core.result.Result (alloc.vec.Vec (Option key.Turn)) Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← params.Row.turns g.d.row
  let turns := alloc.vec.Vec.with_capacity (Option key.Turn) i
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i1 ← params.Row.turns g1.d.row
  key.Store.turns_of_loop { start := 0#usize, «end» := i1 } self.party set
    shares self.group turns 0#usize

/-- [pingo::key::{pingo::key::Store}::key]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.key
  (self : key.Store) (set : Slice Std.Usize) :
  Result (core.result.Result key.Key Abort)
  := do
  let r ← key.Store.place self set
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← key.Store.own_sets self set
    let s := alloc.vec.Vec.deref v
    let r1 ← key.Store.shares_in self s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s1 := alloc.vec.Vec.deref val1
      let r2 ← key.Store.turns_of self set s1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← key.Store.seeds_of self set
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (seeds1, pairs) := val3
          let (v1, _) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
              32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) pairs
          let (pairs1, _) ←
            core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8
              32#usize)) v1
          let a ←
            alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.group
          let v2 ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
          ok (core.result.Result.Ok
            {
              group := a,
              set := v2,
              place := val,
              seeds := seeds1,
              pairs := pairs1,
              turns := val2
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Key (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Key (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Key (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Key (core.convert.FromSame Abort) residual

end pingo
