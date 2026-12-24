-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.Pingo.Models
import Rust.PingoBound.Funs.KeyBound
import Rust.PingoBound.Funs.RampCarry
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::keygen::bound::describe]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.describe
  (form : key.bound.Form) (row : params.Row)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← keygen.describe row keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← key.bound.Form.byte form
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        val 0#usize
    let val1 := index_mut_back i
    ok (core.result.Result.Ok val1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [pingo::keygen::bound::read]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.read
  (description : Slice Std.U8) :
  Result (core.result.Result (keygen.Setup × key.bound.Form) Abort)
  := do
  let o ← core.slice.Slice.first description
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← key.bound.Form.of val
    let r1 ← core.option.Option.ok_or o1 Abort.Malformed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← memory.copy description
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U8) val2 0#usize
        let val3 := index_mut_back keygen.VERSION
        let s := alloc.vec.Vec.deref val3
        let r3 ← keygen.Setup.read s
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let a ← keygen.digest description
          ok (core.result.Result.Ok ({ val4 with did := a }, val1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.Setup × key.bound.Form) (core.convert.FromSame Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Setup × key.bound.Form) (core.convert.FromSame Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Setup × key.bound.Form) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Setup × key.bound.Form) (core.convert.FromSame Abort) residual

/-- [pingo::keygen::bound::verify]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.verify
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (record : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result key.bound.Group Abort)
  := do
  let a ← key.kid record
  let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a kid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r ← keygen.bound.read description
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s, form) := val
      let i := Slice.len record
      let i1 ← keygen.RECORD
      if i != i1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let r1 ← keygen.Setup.certified s kid certificate
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r2 ← key.Group.read s.row s.did record
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let a1 ← alloc.sync.Arc.new val1
            ok (core.result.Result.Ok { inner := a1, form })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.bound.Group (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.bound.Group (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.bound.Group (core.convert.FromSame Abort) residual

/-- [pingo::keygen::bound::load]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.load
  (description : Slice Std.U8) (filed : ((Array Std.U8 64#usize) × Std.Usize))
  (stored : Slice Std.U8) (certificate : Slice Std.U8)
  (build : Array Std.U8 32#usize) :
  Result (core.result.Result key.bound.Store Abort)
  := do
  let (a, i) := filed
  let r ← wire.Reader.new stored
  let (r1, r2) ← wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← keygen.RECORD
    let (r3, r4) ← wire.Reader.take r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 := Slice.len stored
      let i3 ← keygen.RECORD
      let i4 ← 2#usize + i3
      let i5 ← i4 + 32#usize
      let i6 ← lift (core.num.Usize.saturating_sub i2 i5)
      let (r5, r6) ← wire.Reader.take r4 i6
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        if val != i
        then ok (core.result.Result.Err Abort.Refused)
        else
          let r7 ← keygen.bound.verify description a val1 certificate
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let a1 ← key.bound.Group.kid val3
            let z ← keygen.tag a1 val val2
            let a2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
            let (r8, _) ← wire.Reader.take r6 32#usize
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let b ← keygen.same s val4
              if b
              then
                let r9 ← memory.copy val2
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let r10 ← key.Store.new val3.inner val val5
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    ok (core.result.Result.Ok
                      { inner := val6, form := val3.form, build })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.bound.Store (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.bound.Store (core.convert.FromSame Abort) residual
              else ok (core.result.Result.Err Abort.Test)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.bound.Store (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.bound.Store (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.bound.Store (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.bound.Store (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.bound.Store (core.convert.FromSame Abort) residual

/-- [pingo::keygen::bound::view]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.view
  (did : Array Std.U8 64#usize) (list : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let s1 ← lift (Array.to_slice did)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, list ]))
  let x ← keygen.hash s s2
  mldsa.keccak.Xof.digest64 x

/-- [pingo::keygen::bound::parcels]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.parcels
  (sid : Array Std.U8 64#usize) (i : Std.Usize) (got : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let a ← keygen.number i
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, got ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.digest64 x

/-- [pingo::keygen::bound::veil]: loop body 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.bound.veil_loop.body
  (v : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i ← Array.index_usize a b
    let i1 ← Slice.index_usize x b
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update x b i2
    ok (cont (iter1, s))

/-- [pingo::keygen::bound::veil]: loop 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop]
def _root_.pingo.keygen.bound.veil_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8)
  (v : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, x1) => keygen.bound.veil_loop.body v iter1 x1)
    (iter, x)

/-- [pingo::keygen::bound::veil]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.veil
  (which : Std.U8) («name» : Array Std.U8 64#usize) (i : Std.Usize)
  (more : Slice Std.U8) (toward : Slice Std.U8) (x : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 118#u8, 101#u8, 105#u8, 108#u8
        ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ which ]))
  let s2 ← lift (Array.to_slice «name»)
  let a ← keygen.number i
  let s3 ← lift (Array.to_slice a)
  let s4 ←
    lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, more, toward ]))
  let x1 ← keygen.hash s s4
  let v ← keygen.secret 64#usize x1
  keygen.bound.veil_loop { start := 0#usize, «end» := 64#usize } x v

/-- [pingo::keygen::bound::gate]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.gate
  (lst : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (root : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 103#u8, 97#u8, 116#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice lst)
  let a ← keygen.number «from»
  let s2 ← lift (Array.to_slice a)
  let a1 ← keygen.number «to»
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice root)
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
  let x ← keygen.hash s s5
  keygen.secret 32#usize x

/-- [pingo::keygen::bound::sum]: loop body 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.bound.sum_loop.body
  (values : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Slice.index_usize values b
    let i1 ← b % 32#usize
    let i2 ← Array.index_usize out i1
    let i3 ← lift (i2 ^^^ i)
    let a ← Array.update out i1 i3
    ok (cont (iter1, a))

/-- [pingo::keygen::bound::sum]: loop 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop]
def _root_.pingo.keygen.bound.sum_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U8)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.bound.sum_loop.body values iter1 out1)
    (iter, out)

/-- [pingo::keygen::bound::sum]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.sum
  (values : Slice Std.U8) (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i := Slice.len values
  keygen.bound.sum_loop { start := 0#usize, «end» := i } values out

/-- [pingo::keygen::bound::carried]: loop body 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.bound.carried_loop.body
  (s : keygen.Setup) (i : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (holders : alloc.vec.Vec Std.U64)
  (seeds1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec Std.U64) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (core.result.Result (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok carried))
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        m
    let (holders1, seeds2) ←
      if i1 = i
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
            m
        let holders2 ← alloc.vec.Vec.push holders i2
        let (v2, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) seeds1
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let i3 ← 32#usize * m
        let i4 ← 32#usize * m
        let i5 ← i4 + 32#usize
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v3 { start := i3, «end» := i5 }
        let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
        let seeds3 := deref_mut_back v4
        ok (holders2, seeds3)
      else ok (holders, seeds1)
    let i2 := alloc.vec.Vec.len holders1
    if i2 = keygen.BLOCK
    then
      let s1 := alloc.vec.Vec.deref holders1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) seeds2
      let s2 := alloc.vec.Vec.deref v2
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) carried
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
      let (r, s4) ← ramp.carry.Ramp.carry s.ramp a a1 s1 s2 s3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let holders2 ← alloc.vec.Vec.clear Global holders1
        let (v4, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) seeds2
        let v5 ← alloc.vec.Vec.clear Global v4
        let seeds3 := deref_mut_back2 v5
        let v6 := deref_mut_back1 s4
        let carried1 := deref_mut_back v6
        ok (cont (iter1, carried1, holders2, seeds3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
            Abort) residual
        ok (done r1)
    else
      let i3 ← m + 1#usize
      let i4 := alloc.vec.Vec.len v
      if i3 = i4
      then
        let s1 := alloc.vec.Vec.deref holders1
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) seeds2
        let s2 := alloc.vec.Vec.deref v2
        let (v3, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) carried
        let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
        let (r, s4) ← ramp.carry.Ramp.carry s.ramp a a1 s1 s2 s3
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let holders2 ← alloc.vec.Vec.clear Global holders1
          let (v4, deref_mut_back2) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) seeds2
          let v5 ← alloc.vec.Vec.clear Global v4
          let seeds3 := deref_mut_back2 v5
          let v6 := deref_mut_back1 s4
          let carried1 := deref_mut_back v6
          ok (cont (iter1, carried1, holders2, seeds3))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
              (core.convert.FromSame Abort) residual
          ok (done r1)
      else ok (cont (iter1, carried, holders1, seeds2))

/-- [pingo::keygen::bound::carried]: loop 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop]
def _root_.pingo.keygen.bound.carried_loop
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize)
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (holders : alloc.vec.Vec Std.U64)
  (seeds1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) Abort)
  := do
  loop
    (fun (iter1, carried1, holders1, seeds2) => keygen.bound.carried_loop.body
      s i v v1 z a a1 iter1 carried1 holders1 seeds2)
    (iter, carried, holders, seeds1)

/-- [pingo::keygen::bound::carried]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.carried
  (k : keygen.KeyGen) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) Abort)
  := do
  let i ← ramp.SIZE
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let carried ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← 32#usize * keygen.BLOCK
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let seeds1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i2 := alloc.vec.Vec.len k.held
  keygen.bound.carried_loop { start := 0#usize, «end» := i2 } k.s k.i 
    k.held k.dealers k.seeds k.sid k.salt carried (alloc.vec.Vec.new Std.U64)
    seeds1

/-- [pingo::keygen::bound::bind]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.bind
  (k : keygen.KeyGen) (carried : Slice Std.I64) :
  Result ((alloc.vec.Vec Std.U8) × keygen.KeyGen)
  := do
  let k1 ← keygen.KeyGen.contribute k carried
  let i ← 1#u64 <<< k1.i
  let s := alloc.vec.Vec.deref k1.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) k1.seeds
  let s1 := alloc.vec.Vec.deref v
  let root ← key.root k1.sid i s s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 116#u8, 97#u8, 116#u8, 101#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) root
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) k1.part
  let s4 := alloc.vec.Vec.deref v1
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ s3, s4 ]))
  let x ← keygen.hash s2 s5
  let state ← keygen.secret 64#usize x
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) state
  let z ← keygen.KeyGen.draw_on 64#usize k1 3#u8 a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let s7 ← keygen.sealing k1.sid k1.i s6
  let (s8, to_slice_mut_back) ← lift (Array.to_slice_mut k1.own)
  let (s9, s10) ← mldsa.keccak.Stream.squeeze s7 s8
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) k1.part
  let (s11, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (_, s12) ← keygen.cover s9 s11
  let a3 := to_slice_mut_back s10
  let a4 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a3
  let v3 := deref_mut_back1 s12
  let z1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s13 := alloc.vec.Vec.deref v4
  ct.open_slice core.marker.CopyU8 s13
  let s14 ← lift (Array.to_slice a4)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s14
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s15 := alloc.vec.Vec.deref v5
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s15
  ok (out1, { k1 with own := a4, part := z1, sd := z })

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::start]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.KeyGen.start
  (seed : Array Std.U8 64#usize) (served : Array Std.U8 64#usize)
  (i : Std.Usize) (description : Slice Std.U8) (build : Array Std.U8 32#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 98#u8, 117#u8, 105#u8, 108#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let s2 ← lift (Array.to_slice build)
  let s3 ← lift (Array.to_slice fresh)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x ← keygen.hash s s4
  let bytes ← keygen.secret 64#usize x
  let r ← keygen.bound.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s5, _) := val
    let r1 ← keygen.Setup.serves s5 served
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keygen.Setup.deal val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) bytes
        let r3 ← keygen.KeyGen.begin val2 seed i a
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (run, out) := val3
          let a1 := Array.repeat 32#usize 0#u8
          let z ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
          ok (core.result.Result.Ok ({ run, gates := z }, out))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.bound.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::certify]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.KeyGen.certify
  (self : keygen.bound.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result keygen.bound.Next Abort)
  := do
  let r ← wire.Reader.new msg
  let i ← 64#usize * self.run.s.row.n
  let (r1, r2) ← wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← wire.Reader.take r2 32#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.gates
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
        let gated ← keygen.same s val1
        if gated
        then
          let r6 ← keygen.KeyGen.summed self.run val
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r7 ← keygen.KeyGen.check self.run
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s1 := alloc.vec.Vec.deref val2
              let kid ← key.kid s1
              let r8 ← keygen.KeyGen.signed self.run kid
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let i1 ← keygen.RECORD
                let i2 ← 2#usize + i1
                let v ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    self.run.seeds
                let i3 := alloc.vec.Vec.len v
                let i4 ← i2 + i3
                let i5 ← i4 + 32#usize
                let r9 ← memory.space Std.U8 i5
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let stored ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) val4
                  let (v1, deref_mut_back) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) stored
                  let a1 ← keygen.number self.run.i
                  let s2 ← lift (Array.to_slice a1)
                  let v2 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s2
                  let stored1 := deref_mut_back v2
                  let (v3, deref_mut_back1) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) stored1
                  let s3 := alloc.vec.Vec.deref val2
                  let v4 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s3
                  let stored2 := deref_mut_back1 v4
                  let (v5, deref_mut_back2) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) stored2
                  let v6 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) self.run.seeds
                  let s4 := alloc.vec.Vec.deref v6
                  let v7 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s4
                  let stored3 := deref_mut_back2 v7
                  let (v8, deref_mut_back3) ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) stored3
                  let v9 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) self.run.seeds
                  let s5 := alloc.vec.Vec.deref v9
                  let z ← keygen.tag kid self.run.i s5
                  let a2 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) z
                  let s6 ←
                    core.array.Array.index (core.ops.index.IndexSlice
                      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
                  let v10 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s6
                  let stored4 := deref_mut_back3 v10
                  ok (core.result.Result.Ok (keygen.bound.Next.Certify val2
                    stored4 val3))
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    keygen.bound.Next (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keygen.bound.Next (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keygen.bound.Next (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.bound.Next (core.convert.FromSame Abort) residual
        else ok (core.result.Result.Err Abort.Test)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.bound.Next (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.bound.Next (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.bound.Next (core.convert.FromSame Abort) residual

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::open]: loop body 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.bound.KeyGen.open_loop.body
  (s : keygen.Setup) (i : Std.Usize) (i1 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (lst : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (toward : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (toward, out))
  | some a4 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a4
    let root ←
      keygen.KeyGen.pair_root
        {
          s,
          i,
          round := i1,
          lasting := z,
          run := z1,
          held := v,
          dealers := v1,
          seeds := z2,
          sent := v2,
          own := a,
          listed := v3,
          sid := a1,
          salt := a2,
          rho := a3,
          part := z3,
          sd := z4
        } i2
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) toward
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let z5 ← keygen.bound.gate lst i3 i a5
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z5
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a4
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let z6 ← keygen.bound.gate lst i i4 a7
    let a8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z6
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a8 ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    let toward1 := deref_mut_back v5
    ok (cont (iter1, toward1, out1))

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::open]: loop 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop]
def _root_.pingo.keygen.bound.KeyGen.open_loop
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup) (i : Std.Usize)
  (i1 : Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (lst : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (toward : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, toward1, out1) => keygen.bound.KeyGen.open_loop.body s i i1 z
      z1 v v1 z2 v2 a v3 a1 a2 a3 z3 z4 lst others iter1 toward1 out1)
    (iter, toward, out)

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::open]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.KeyGen.open
  (self : keygen.bound.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    keygen.bound.KeyGen)
  := do
  let (r, k) ← keygen.KeyGen.entries self.run msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let lst ← keygen.KeyGen.lst k
    let others ← keygen.KeyGen.others k
    let i := alloc.vec.Vec.len others
    let i1 ← 32#usize * i
    let v := alloc.vec.Vec.with_capacity Std.U8 i1
    let toward ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i2 := alloc.vec.Vec.len others
    let i3 ← 32#usize * i2
    let i4 ← 64#usize + i3
    let out := alloc.vec.Vec.with_capacity Std.U8 i4
    let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out 64#usize 0#u8
    let i5 := alloc.vec.Vec.len others
    let (toward1, out2) ←
      keygen.bound.KeyGen.open_loop { start := 0#usize, «end» := i5 } 
        k.s k.i k.round k.lasting k.run k.held k.dealers k.seeds k.sent 
        k.own k.listed k.sid k.salt k.rho k.part k.sd lst others toward out1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) toward1
    let s := alloc.vec.Vec.deref v1
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.gates
    let a1 ← keygen.bound.sum s a
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) k.sd
    let sd ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) toward1
    let s2 := alloc.vec.Vec.deref v2
    let (a3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sd
    let (s3, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
    let s4 ← keygen.bound.veil 1#u8 lst k.i s1 s2 s3
    let (s5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U8) out2 { «end» := 64#usize }
    let a4 := index_mut_back s4
    let sd1 := deref_mut_back1 a4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sd1
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
    let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
    let out3 := index_mut_back1 s7
    let z := deref_mut_back a1
    ok (core.result.Result.Ok out3, { run := k, gates := z })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with run := k })

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::commit]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.KeyGen.commit
  (self : keygen.bound.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    keygen.bound.KeyGen)
  := do
  let (r, k) ← keygen.KeyGen.toss self.run msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← keygen.bound.carried k
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) val
      let s := alloc.vec.Vec.deref v
      let (v1, k1) ← keygen.bound.bind k s
      ok (core.result.Result.Ok v1, { self with run := k1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, { self with run := k })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, { self with run := k })

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::compare]: loop body 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.bound.KeyGen.compare_loop0.body
  (r : params.Row) (r1 : ramp.Ramp) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (i : Std.Usize) (i1 : Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (i2 : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (toward : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done toward)
  | some a5 =>
    let (v6, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) toward
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        v4 a5
    let x ←
      keygen.KeyGen.same_of
        {
          s := { row := r, ramp := r1, did := a, keys := v, seeds := v1 },
          i,
          round := i1,
          lasting := z,
          run := z1,
          held := v2,
          dealers := v3,
          seeds := z2,
          sent := v4,
          own := a1,
          listed := v5,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } i3 i2 i4 p
    let z5 ← keygen.secret 32#usize x
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z5
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s
    let toward1 := deref_mut_back v7
    ok (cont (iter1, toward1))

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::compare]: loop 0:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop]
def _root_.pingo.keygen.bound.KeyGen.compare_loop0
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (r1 : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize) (i1 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (i2 : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (toward : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, toward1) => keygen.bound.KeyGen.compare_loop0.body r r1 a v v1
      i i1 z z1 v2 v3 z2 v4 a1 v5 a2 a3 a4 z3 z4 i2 others iter1 toward1)
    (iter, toward)

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::compare]: loop body 1:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.bound.KeyGen.compare_loop1.body
  (r : params.Row) (r1 : ramp.Ramp) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (i : Std.Usize) (i1 : Std.U8) (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (i2 : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a5 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        got a5
    let x ←
      keygen.KeyGen.same_of
        {
          s := { row := r, ramp := r1, did := a, keys := v, seeds := v1 },
          i,
          round := i1,
          lasting := z,
          run := z1,
          held := v2,
          dealers := v3,
          seeds := z2,
          sent := v4,
          own := a1,
          listed := v5,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } i2 i3 i4 p
    let a6 ← mldsa.keccak.Xof.digest32 x
    let s ← lift (Array.to_slice a6)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::compare]: loop 1:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
@[rust_loop]
def _root_.pingo.keygen.bound.KeyGen.compare_loop1
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (r1 : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize) (i1 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (i2 : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.bound.KeyGen.compare_loop1.body r r1 a v v1 i
      i1 z z1 v2 v3 z2 v4 a1 v5 a2 a3 a4 z3 z4 i2 others got iter1 out1)
    (iter, out)

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::compare]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.KeyGen.compare
  (self : keygen.bound.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    keygen.bound.KeyGen)
  := do
  let r ← wire.Reader.new msg
  let others ← keygen.KeyGen.others self.run
  let (r1, k, r2) ← keygen.KeyGen.list self.run r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      lift (Array.to_slice
        (Array.make 15#usize [
          112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 101#u8, 110#u8,
          114#u8, 111#u8, 108#u8, 45#u8, 107#u8, 101#u8, 109#u8
          ]))
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) k.lasting
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
    let x ← keygen.hash s s2
    let kem ← keygen.secret 64#usize x
    let s3 := alloc.vec.Vec.deref others
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) kem
    let (r3, k1, r4) ← keygen.KeyGen.unseal_all k r2 s3 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r5 ← wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 := alloc.vec.Vec.deref k1.listed
        let a2 ← keygen.bound.view k1.s.did s4
        let i := alloc.vec.Vec.len others
        let i1 ← 32#usize * i
        let v := alloc.vec.Vec.with_capacity Std.U8 i1
        let toward ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
        let i2 := alloc.vec.Vec.len others
        let toward1 ←
          keygen.bound.KeyGen.compare_loop0 { start := 0#usize, «end» := i2 }
            k1.s.row k1.s.ramp k1.s.did k1.s.keys k1.s.seeds k1.i k1.round
            k1.lasting k1.run k1.held k1.dealers k1.seeds k1.sent k1.own
            k1.listed a2 k1.salt k1.rho k1.part k1.sd self.run.i others toward
        let coin1 ←
          keygen.KeyGen.draw 64#usize { k1 with sid := a2 } 0#u8 0#usize
        let i3 := alloc.vec.Vec.len k1.listed
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
            { start := i3 }
        let a3 ← keygen.bound.parcels a2 self.run.i s5
        let s6 ← lift (Array.to_slice a3)
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) toward1
        let s7 := alloc.vec.Vec.deref v1
        let (a4, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) coin1
        let (s8, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
        let s9 ← keygen.bound.veil 0#u8 a2 self.run.i s6 s7 s8
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) toward1
        let i4 := alloc.vec.Vec.len v2
        let i5 ← 64#usize + i4
        let out := alloc.vec.Vec.with_capacity Std.U8 i5
        let a5 := index_mut_back s9
        let coin2 := deref_mut_back a5
        let a6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) coin2
        let s10 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s10
        let i6 := alloc.vec.Vec.len others
        let out2 ←
          keygen.bound.KeyGen.compare_loop1 { start := 0#usize, «end» := i6 }
            k1.s.row k1.s.ramp k1.s.did k1.s.keys k1.s.seeds k1.i k1.round
            k1.lasting k1.run k1.held k1.dealers k1.seeds k1.sent k1.own
            k1.listed a2 k1.salt k1.rho k1.part k1.sd self.run.i others val
            out1
        ok (core.result.Result.Ok out2,
          { self with run := { k1 with sid := a2 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r6, { self with run := k1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r5, { self with run := k1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, { self with run := k })

/-- [pingo::keygen::bound::{pingo::keygen::bound::KeyGen}::reply]:
    Source: 'glaze/shared/src/keygen/bound.rs' -/
def _root_.pingo.keygen.bound.KeyGen.reply
  (self : keygen.bound.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result keygen.bound.Next Abort)
  := do
  match self.run.round with
  | 1#uscalar =>
    let (r, self1) ← keygen.bound.KeyGen.compare self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.run.round + 1#u8
      ok (core.result.Result.Ok (keygen.bound.Next.Send
        { self1 with run := { self1.run with round := i } } val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.bound.Next (core.convert.FromSame Abort) residual
  | 2#uscalar =>
    let (r, self1) ← keygen.bound.KeyGen.commit self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.run.round + 1#u8
      ok (core.result.Result.Ok (keygen.bound.Next.Send
        { self1 with run := { self1.run with round := i } } val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.bound.Next (core.convert.FromSame Abort) residual
  | 3#uscalar =>
    let (r, self1) ← keygen.bound.KeyGen.open self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.run.round + 1#u8
      ok (core.result.Result.Ok (keygen.bound.Next.Send
        { self1 with run := { self1.run with round := i } } val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.bound.Next (core.convert.FromSame Abort) residual
  | _ => keygen.bound.KeyGen.certify self msg

end pingo
