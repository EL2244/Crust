-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.GlazeKeygen.Funs.AllocSrcVecMod
import Rust.GlazeKeygen.Funs.Class
import Rust.GlazeKeygen.Funs.CoreSrcSliceCmp
import Rust.GlazeKeygen.Funs.Draws
import Rust.GlazeKeygen.Funs.Lib
import Rust.GlazeKeygen.Funs.Rests
import Rust.GlazeKeygen.Funs.Sets
import Rust.GlazeKeygen.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::store::PACKED]
    Source: 'glaze/keygen/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.store.PACKED : Std.Usize := 736#usize

/-- [glaze_keygen::store::unpack]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.unpack_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × Bool) ((alloc.vec.Vec (Array Std.U32 256#usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, below))
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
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
    ok (cont (iter1, v, below && (i < mldsa.ring.Q)))

/-- [glaze_keygen::store::unpack]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.unpack_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (below : Bool) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, below1) => store.unpack_loop.body values iter1 out1
      below1)
    (iter, out, below)

/-- [glaze_keygen::store::unpack]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.unpack
  (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U32 256#usize))
    pingo.Abort)
  := do
  let i := Slice.len b
  let i1 ← i / store.PACKED
  let i2 ← 256#usize * i1
  let r ← pingo.wire.unpack b 23#u32 i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 256#usize 0#u32
    let i3 := Slice.len b
    let i4 ← i3 / store.PACKED
    let out ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
        a i4
    let i5 := alloc.vec.Vec.len val
    let (out1, below) ←
      store.unpack_loop { start := 0#usize, «end» := i5 } val out true
    if below
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err pingo.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U32 256#usize)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::opened]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.opened (self : store.Setup) : Result Std.Usize := do
  let (_, i) ← class.Class.parts self.class
  let b := core.option.Option.is_some self.class.centre
  let i1 ← if b
           then class.Class.polys self.class
           else ok 0#usize
  i + i1

/-- [glaze_keygen::store::pack]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.pack_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x j
    let s ← lift (Array.to_slice a)
    let out1 ← pingo.wire.pack s 23#u32 out
    ok (cont (iter1, out1))

/-- [glaze_keygen::store::pack]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.pack_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.pack_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::pack]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.pack
  (x : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  store.pack_loop { start := 0#usize, «end» := i } x out

/-- [glaze_keygen::store::KEYS]
    Source: 'glaze/keygen/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_keygen.store.KEYS : Result Std.Usize := pingo.ext.IDENTITY + pingo.ext.KEM

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::both]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.both
  (self : store.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let i ← store.KEYS
  let i1 ← i * j
  let i2 ← j + 1#usize
  let i3 ← store.KEYS
  let i4 ← i3 * i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.keys { start := i1, «end» := i4 }

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::kem]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.kem
  (self : store.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let s ← store.Setup.both self j
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    Std.U8) s { start := pingo.ext.IDENTITY }

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::identity]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.identity
  (self : store.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let s ← store.Setup.both self j
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s { «end» := pingo.ext.IDENTITY }

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::apart]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.apart
  (self : store.Setup) (j : Std.Usize) (l : Std.Usize) : Result Bool := do
  let s ← store.Setup.kem self j
  let s1 ← store.Setup.kem self l
  let b ←
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1
  if b
  then
    let s2 ← store.Setup.identity self j
    let s3 ← store.Setup.identity self l
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s2 s3
  else ok false

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::fine]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Setup.fine_loop.body
  (self : store.Setup) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some l => let b ← store.Setup.apart self j l
              ok (cont (iter1, fine && b))

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::fine]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Setup.fine_loop
  (iter : core.ops.range.Range Std.Usize) (self : store.Setup) (j : Std.Usize)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => store.Setup.fine_loop.body self j iter1 fine1)
    (iter, fine)

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::fine]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.fine (self : store.Setup) (j : Std.Usize) : Result Bool := do
  let s ← store.Setup.kem self j
  let fine ← pingo.ext.kem_valid s
  store.Setup.fine_loop { start := 0#usize, «end» := j } self j fine

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::valid]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Setup.valid_loop.body
  (c : class.Class) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some j =>
    let b ←
      store.Setup.fine
        { «class» := c, did := a, few := i, proof := p, keys := v } j
    ok (cont (iter1, fine && b))

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::valid]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Setup.valid_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => store.Setup.valid_loop.body c a i p v iter1 fine1)
    (iter, fine)

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::valid]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.valid (self : store.Setup) : Result Bool := do
  let i ← class.Class.n self.class
  store.Setup.valid_loop { start := 0#usize, «end» := i } self.class 
    self.did self.few self.proof self.keys true

/-- [glaze_keygen::store::class_of]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.class_of
  (rows : Slice Std.U8) (sets1 : Slice Std.U32) :
  Result (Option class.Class)
  := do
  let o ← core.slice.Slice.first rows
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← glaze.list.row val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← glaze.list.List.new val1 rows sets1
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => class.Class.new val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          class.Class residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        class.Class residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      class.Class residual

/-- [glaze_keygen::store::words]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.words_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← 4#usize * x
    let i1 ← Slice.index_usize b i
    let i2 ← 4#usize * x
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize b i3
    let i5 ← 4#usize * x
    let i6 ← i5 + 2#usize
    let i7 ← Slice.index_usize b i6
    let i8 ← 4#usize * x
    let i9 ← i8 + 3#usize
    let i10 ← Slice.index_usize b i9
    let i11 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i1, i4, i7, i10 ]))
    let out1 ← alloc.vec.Vec.push out i11
    ok (cont (iter1, out1))

/-- [glaze_keygen::store::words]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.words_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => store.words_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::words]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.words (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len b
  let i1 ← i / 4#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 := Slice.len b
  let i3 ← i2 / 4#usize
  store.words_loop { start := 0#usize, «end» := i3 } b out

/-- [glaze_keygen::store::VERSION]
    Source: 'glaze/keygen/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.store.VERSION : Std.U8 := 1#u8

/-- [glaze_keygen::store::head]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.head_loop.body
  (l : glaze.list.List) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let s ← glaze.list.List.impl.sets l
    let i ← Slice.index_usize s x
    let a ← lift (core.num.U32.to_le_bytes i)
    let s1 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [glaze_keygen::store::head]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.head_loop
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.head_loop.body l iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::head]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.head
  (class1 : class.Class) (level : Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ← glaze.list.List.impl.rows class1.list
  let i := Slice.len s
  let i1 ← lift (UScalar.cast .U8 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ store.VERSION, level, i1 ] :
      Array Std.U8 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s1 ← glaze.list.List.impl.rows class1.list
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s1
  let s2 ← glaze.list.List.impl.sets class1.list
  let i2 := Slice.len s2
  let i3 ← lift (UScalar.cast .U32 i2)
  let a ← lift (core.num.U32.to_le_bytes i3)
  let s3 ← lift (Array.to_slice a)
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s3
  let s4 ← glaze.list.List.impl.sets class1.list
  let i4 := Slice.len s4
  let out ← store.head_loop { start := 0#usize, «end» := i4 } class1.list ret2
  let a1 ← class.Class.digest class1
  let s5 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5

/-- [glaze_keygen::store::FEW]
    Source: 'glaze/keygen/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.store.FEW : Std.Usize := 256#usize

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::read]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.read
  (description : Slice Std.U8) :
  Result (core.result.Result store.Setup pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new description
  let (r1, r2) ← pingo.wire.Reader.array 3#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Array.index_usize val 2#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let (r3, r4) ← pingo.wire.Reader.take r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← pingo.wire.Reader.array 4#usize r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 ← lift (core.num.U32.from_le_bytes val2)
        let count ← lift (UScalar.cast .Usize i2)
        let o ← lift (Usize.checked_mul count 4#usize)
        let r7 ← core.option.Option.ok_or o pingo.Abort.Malformed
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← pingo.wire.Reader.take r6 val3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let v ← store.words val4
            let s := alloc.vec.Vec.deref v
            let o1 ← store.class_of val1 s
            let r10 ← core.option.Option.ok_or o1 pingo.Abort.Refused
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let i3 ← Array.index_usize val 1#usize
              match i3 with
              | 192#uscalar =>
                let proof ← glaze_proof.params.Params.level192
                let (r11, r12) ← pingo.wire.Reader.take r9 64#usize
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i4 ← class.Class.n val5
                  let i5 ← store.KEYS
                  let i6 ← i5 * i4
                  let (r13, r14) ← pingo.wire.Reader.take r12 i6
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r13
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let keys ← alloc.slice.Slice.to_vec core.clone.CloneU8 val6
                    let r15 ← pingo.wire.Reader.done r14
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i7 := Slice.len description
                      let i8 := alloc.vec.Vec.len keys
                      let i9 ← i7 - i8
                      let s1 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                          description { «end» := i9 }
                      let i10 ← Array.index_usize val 1#usize
                      let v1 ← store.head val5 i10
                      let s2 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
                          ()
                      let named1 ←
                        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
                          s1 s2
                      let s3 ←
                        lift (Array.to_slice
                          (Array.make 1#usize [ description ]))
                      let x ← hash (Rust.toStr "glaze/key-description") s3
                      let did ← mldsa.keccak.Xof.digest64 x
                      let b ←
                        store.Setup.valid
                          { «class» := val5, did, few := store.FEW, proof, keys
                          }
                      if b
                      then
                        if named1
                        then
                          ok (core.result.Result.Ok
                            {
                              «class» := val5,
                              did,
                              few := store.FEW,
                              proof,
                              keys
                            })
                        else ok (core.result.Result.Err pingo.Abort.Refused)
                      else ok (core.result.Result.Err pingo.Abort.Refused)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        store.Setup (core.convert.FromSame pingo.Abort)
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      store.Setup (core.convert.FromSame pingo.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    store.Setup (core.convert.FromSame pingo.Abort) residual
              | 228#uscalar =>
                let proof ← glaze_proof.params.Params.level228
                let (r11, r12) ← pingo.wire.Reader.take r9 64#usize
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i4 ← class.Class.n val5
                  let i5 ← store.KEYS
                  let i6 ← i5 * i4
                  let (r13, r14) ← pingo.wire.Reader.take r12 i6
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r13
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let keys ← alloc.slice.Slice.to_vec core.clone.CloneU8 val6
                    let r15 ← pingo.wire.Reader.done r14
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i7 := Slice.len description
                      let i8 := alloc.vec.Vec.len keys
                      let i9 ← i7 - i8
                      let s1 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                          description { «end» := i9 }
                      let i10 ← Array.index_usize val 1#usize
                      let v1 ← store.head val5 i10
                      let s2 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
                          ()
                      let named1 ←
                        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8
                          s1 s2
                      let s3 ←
                        lift (Array.to_slice
                          (Array.make 1#usize [ description ]))
                      let x ← hash (Rust.toStr "glaze/key-description") s3
                      let did ← mldsa.keccak.Xof.digest64 x
                      let b ←
                        store.Setup.valid
                          { «class» := val5, did, few := store.FEW, proof, keys
                          }
                      if b
                      then
                        if named1
                        then
                          ok (core.result.Result.Ok
                            {
                              «class» := val5,
                              did,
                              few := store.FEW,
                              proof,
                              keys
                            })
                        else ok (core.result.Result.Err pingo.Abort.Refused)
                      else ok (core.result.Result.Err pingo.Abort.Refused)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        store.Setup (core.convert.FromSame pingo.Abort)
                        residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      store.Setup (core.convert.FromSame pingo.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    store.Setup (core.convert.FromSame pingo.Abort) residual
              | _ => ok (core.result.Result.Err pingo.Abort.Refused)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                store.Setup (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Setup (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Setup (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Setup (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Setup (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Setup (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::kem_seed]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.kem_seed
  (seed : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let x ← hash (Rust.toStr "glaze/enrol-kem") s1
  secret 64#usize x

/-- [glaze_keygen::store::identity_seed]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.identity_seed
  (seed : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let x ← hash (Rust.toStr "glaze/enrol-identity") s1
  secret 32#usize x

/-- [glaze_keygen::store::enrol]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.enrol
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  let a := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice a)
  let b ← same s s1
  if b
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let z ← store.identity_seed seed
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v ← pingo.ext.identity a1
    let identity ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let z1 ← store.kem_seed seed
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let v1 ← pingo.ext.kem_public a2
    let kem ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let i ← store.KEYS
    let out := alloc.vec.Vec.with_capacity Std.U8 i
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) identity
    let s2 := alloc.vec.Vec.deref v2
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) kem
    let s3 := alloc.vec.Vec.deref v3
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3

/-- [glaze_keygen::store::enrolled]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.enrolled
  (seed : Array Std.U8 64#usize) (keys : Slice Std.U8) : Result Bool := do
  let v ← store.enrol seed
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
      ()
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 keys s

/-- [glaze_keygen::store::tag]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.tag
  (kid : Array Std.U8 64#usize) (i : Std.Usize) (body : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice kid)
  let a ← number i
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, body ]))
  let x ← hash (Rust.toStr "glaze/key-store") s2
  secret 32#usize x

/-- [glaze_keygen::store::kid]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.kid (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ record ]))
  let x ← hash (Rust.toStr "glaze/key-id") s
  mldsa.keccak.Xof.digest64 x

/-- [glaze_keygen::store::certifies]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.certifies
  (kid : Array Std.U8 64#usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice kid)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← number j
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [glaze_keygen::store::CONTEXT]
    Source: 'glaze/keygen/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_keygen.store.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 99#u8, 101#u8, 114#u8,
      116#u8, 105#u8, 102#u8, 121#u8
      ])

/-- [glaze_keygen::store::pack_long]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.pack_long_loop.body
  (x : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x j
    let a1 ← glaze.fips.reduce a
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U32)) a2 ()
    let out1 ← pingo.wire.pack s 23#u32 out
    ok (cont (iter1, out1))

/-- [glaze_keygen::store::pack_long]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.pack_long_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.pack_long_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::pack_long]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.pack_long
  (x : Slice (Array Std.I64 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  store.pack_long_loop { start := 0#usize, «end» := i } x out

/-- [glaze_keygen::store::NAMES]
    Source: 'glaze/keygen/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.store.NAMES : Std.Usize := 288#usize

/-- [glaze_keygen::store::whole]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.whole_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let v ← Slice.index_usize keys j
    let i := alloc.vec.Vec.len v
    let i1 ← store.KEYS
    ok (cont (iter1, ok1 && (i = i1)))

/-- [glaze_keygen::store::whole]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => store.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [glaze_keygen::store::whole]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.whole (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  store.whole_loop { start := 0#usize, «end» := i } keys true

/-- [glaze_keygen::store::describe]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.describe_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_keygen::store::describe]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.describe_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.describe_loop.body keys iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::describe]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.describe
  (list : glaze.list.List) (level : Std.U8)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort)
  := do
  let b ← store.whole keys
  if b
  then
    let o ← class.Class.new list
    let r ← core.option.Option.ok_or o pingo.Abort.Refused
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out ← store.head val level
      let i := Slice.len keys
      let out1 ← store.describe_loop { start := 0#usize, «end» := i } keys out
      let s := alloc.vec.Vec.deref out1
      let r1 ← store.Setup.read s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
  else ok (core.result.Result.Err pingo.Abort.Malformed)

/-- [glaze_keygen::store::{glaze_keygen::store::Setup}::body]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Setup.body
  (self : store.Setup) (i : Std.Usize) : Result Std.Usize := do
  let s ← glaze.list.List.impl.sets self.class.list
  let b ← core.slice.Slice.is_empty s
  let seeds ←
    if b
    then
      do
      let i1 ← class.Class.n self.class
      let i2 ← i1 - 1#usize
      let i3 ← class.Class.m self.class
      let i4 ← i3 - 1#usize
      let i5 ← sets.choose i2 i4
      i5 + 1#usize
    else ok 0#usize
  let i1 ← class.Class.n self.class
  let i2 ← i1 - 1#usize
  let i3 ← i2 + seeds
  let i4 ← 32#usize * i3
  let i5 ← 2#usize * store.PACKED
  let i6 ← class.Class.polys self.class
  let i7 ← i5 * i6
  let v ← class.Class.own_sets self.class i
  let i8 := alloc.vec.Vec.len v
  let i9 ← i7 * i8
  i4 + i9

/-- [glaze_keygen::store::word]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.word_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some x =>
    let i ← «at» + x
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 8#usize * x
    let i4 ← i2 <<< i3
    let w1 ← lift (w ||| i4)
    ok (cont (iter1, w1))

/-- [glaze_keygen::store::word]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.word_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (w : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, w1) => store.word_loop.body b «at» iter1 w1)
    (iter, w)

/-- [glaze_keygen::store::word]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.word (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i := Slice.len b
  let i1 ← i - «at»
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize 4#usize i1
  store.word_loop { start := 0#usize, «end» := i2 } b «at» 0#u32

/-- [glaze_keygen::store::unpack_long]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.unpack_long_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← 23#usize * c
    let i1 ← i / 8#usize
    let i2 ← store.word b i1
    let i3 ← 23#usize * c
    let i4 ← i3 % 8#usize
    let i5 ← i2 >>> i4
    let i6 ← 1#u32 <<< 23#i32
    let i7 ← i6 - 1#u32
    let i8 ← lift (i5 &&& i7)
    let value ← mldsa.ring.reduce_once i8
    let i9 ← mldsa.ring.centre value
    let i10 ← c / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) out i10
    let i11 ← c % 256#usize
    let i12 ← lift (IScalar.cast .I64 i9)
    let a1 ← Array.update a i11 i12
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze_keygen::store::unpack_long]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.unpack_long_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => store.unpack_long_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::unpack_long]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.unpack_long
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.I64 256#usize)) := do
  let a := Array.repeat 256#usize 0#i64
  let i := Slice.len b
  let i1 ← i / store.PACKED
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i1
  let i2 := alloc.vec.Vec.len out
  let i3 ← 256#usize * i2
  store.unpack_long_loop { start := 0#usize, «end» := i3 } b out

/-- [glaze_keygen::store::widened]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.widened_loop.body
  (x : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize x c
    let i1 ← lift (IScalar.cast .I64 i)
    let a ← Array.update out c i1
    ok (cont (iter1, a))

/-- [glaze_keygen::store::widened]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.widened_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => store.widened_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::widened]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.widened
  (x : Array Std.I32 256#usize) : Result (Array Std.I64 256#usize) := do
  let out := Array.repeat 256#usize 0#i64
  store.widened_loop { start := 0#usize, «end» := 256#usize } x out

/-- [glaze_keygen::store::plain]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.plain_loop.body
  (x : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize x c
    let i1 ← lift (UScalar.hcast .I64 i)
    let a ← Array.update out c i1
    ok (cont (iter1, a))

/-- [glaze_keygen::store::plain]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.plain_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => store.plain_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::plain]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.plain
  (x : Array Std.U32 256#usize) : Result (Array Std.I64 256#usize) := do
  let out := Array.repeat 256#usize 0#i64
  store.plain_loop { start := 0#usize, «end» := 256#usize } x out

/-- [glaze_keygen::store::centred]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.centred_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize x j
    let a1 ← mldsa.ring.centred a
    let a2 ← store.widened a1
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, out1))

/-- [glaze_keygen::store::centred]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.centred_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => store.centred_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::centred]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.centred
  (class1 : class.Class) (x : Slice (Array Std.U32 256#usize)) :
  Result (Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch class1.centre
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len x
    let out := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) i
    let i1 := Slice.len x
    let out1 ← store.centred_loop { start := 0#usize, «end» := i1 } x out
    ok (some out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (Array Std.I64 256#usize)) residual

/-- [glaze_keygen::store::own_key]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.own_key
  (kid : Array Std.U8 64#usize) (i : Std.Usize) (pairs : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice kid)
  let a ← number i
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, pairs ]))
  let x ← hash (Rust.toStr "glaze/key-own") s2
  secret 32#usize x

/-- [glaze_keygen::store::read]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.read
  (s : store.Setup) (record : Slice Std.U8) :
  Result (core.result.Result store.Record pingo.Abort)
  := do
  let i := Slice.len record
  let i1 ← store.Setup.opened s
  let i2 ← store.PACKED * i1
  let i3 ← store.NAMES + i2
  if i != i3
  then ok (core.result.Result.Err pingo.Abort.Malformed)
  else
    let r ← pingo.wire.Reader.new record
    let (r1, r2) ← pingo.wire.Reader.array 64#usize r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r3, r4) ← pingo.wire.Reader.take r2 192#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r5, _) ← pingo.wire.Reader.array 32#usize r4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i4 := Slice.len record
          let (_, i5) ← class.Class.parts s.class
          let i6 ← store.PACKED * i5
          let image ← i4 - i6
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record
              { start := store.NAMES, «end» := image }
          let r6 ← store.unpack s1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) record
                { start := image }
            let r7 ← store.unpack s2
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let b ←
                core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                  s.did val
              if b
              then ok (core.result.Result.Err pingo.Abort.Refused)
              else
                let s3 := alloc.vec.Vec.deref val2
                let centre ← store.centred s.class s3
                let a ← store.kid record
                ok (core.result.Result.Ok
                  { s, kid := a, rho := val1, centre, t := val3 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                store.Record (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Record (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Record (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Record (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Record (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::signed_by]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.signed_by
  (s : store.Setup) (kid : Array Std.U8 64#usize) (j : Std.Usize)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let s1 ← store.Setup.identity s j
  let v ← store.certifies kid j
  let s2 := alloc.vec.Vec.deref v
  pingo.ext.verify s1 store.CONTEXT s2 sig

/-- [glaze_keygen::store::signed]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.signed_loop.body
  (c : class.Class) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8)
  (kid : Array Std.U8 64#usize) (certificate : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i1 ← pingo.ext.SIGNATURE * j
    let i2 ← j + 1#usize
    let i3 ← pingo.ext.SIGNATURE * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) certificate { start := i1, «end» := i3 }
    let b ←
      store.signed_by
        { «class» := c, did := a, few := i, proof := p, keys := v } kid j s
    if b
    then ok (cont iter1)
    else ok (done false)

/-- [glaze_keygen::store::signed]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.signed_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => store.signed_loop.body c a i p v kid certificate iter1)
    iter

/-- [glaze_keygen::store::signed]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.signed
  (s : store.Setup) (kid : Array Std.U8 64#usize) (certificate : Slice Std.U8)
  :
  Result Bool
  := do
  let i ← class.Class.n s.class
  store.signed_loop { start := 0#usize, «end» := i } s.class s.did s.few
    s.proof s.keys kid certificate

/-- [glaze_keygen::store::certified]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.certified
  (s : store.Setup) (kid : Array Std.U8 64#usize) (record : Slice Std.U8)
  (certificate : Slice Std.U8) :
  Result (core.result.Result store.Record pingo.Abort)
  := do
  let r ← store.read s record
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.kid kid
    if b
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i := Slice.len certificate
      let i1 ← class.Class.n val.s.class
      let i2 ← pingo.ext.SIGNATURE * i1
      if i != i2
      then ok (core.result.Result.Err pingo.Abort.Malformed)
      else
        let b1 ← store.signed val.s val.kid certificate
        if b1
        then ok (core.result.Result.Ok val)
        else ok (core.result.Result.Err pingo.Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Record (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::verify]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.verify
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (record : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result store.Record pingo.Abort)
  := do
  let r ← store.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    store.certified val kid record certificate
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Record (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Record}::public]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Record.public_loop.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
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
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v j
    let (high, low) ← mldsa.round.power2rounds a
    let a1 ← store.plain high
    let t11 ← alloc.vec.Vec.push t1 a1
    let a2 ← store.widened low
    let t01 ← alloc.vec.Vec.push t0 a2
    ok (cont (iter1, t11, t01))

/-- [glaze_keygen::store::{glaze_keygen::store::Record}::public]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Record.public_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.I64 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => store.Record.public_loop.body v iter1 t11 t01)
    (iter, t1, t0)

/-- [glaze_keygen::store::{glaze_keygen::store::Record}::public]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Record.public (self : store.Record) : Result glaze.fips.Public := do
  let i := alloc.vec.Vec.len self.t
  let (t1, t0) ←
    store.Record.public_loop { start := 0#usize, «end» := i } self.t
      (alloc.vec.Vec.new (Array Std.I64 256#usize)) (alloc.vec.Vec.new (Array
      Std.I64 256#usize))
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) self.s.class.rows 0#usize
  let s := alloc.vec.Vec.deref t1
  let s1 := alloc.vec.Vec.deref t0
  glaze.fips.Public.from_parts r.format self.rho s s1

/-- [glaze_keygen::store::name]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.name
  (description : Slice Std.U8) (record : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) pingo.Abort)
  := do
  let r ← store.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← store.read val record
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let p ← store.Record.public val1
      let a ← glaze.session.key_name p
      ok (core.result.Result.Ok a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Record}::kid]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Record.impl.kid
  (self : store.Record) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [glaze_keygen::store::{glaze_keygen::store::Record}::list]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Record.list (self : store.Record) : Result glaze.list.List := do
  ok self.s.class.list

/-- [glaze_keygen::store::{glaze_keygen::store::Record}::group]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Record.group
  (self : store.Record) (row : Std.U8)
  (installed : Option glaze.centred.Installed) :
  Result (core.result.Result (alloc.sync.Arc glaze.session.Group) pingo.Abort)
  := do
  let l ← store.Record.list self
  let s ← glaze.list.List.impl.rows l
  let b ← core.slice.Slice.contains core.cmp.PartialEqU8 s row
  if b
  then
    let p ← store.Record.public self
    let o ←
      core.option.Option.Insts.CoreCloneClone.clone
        (core.clone.CloneallocvecVec (core.clone.CloneArray 256#usize
        core.clone.CloneI64)) self.centre
    let r ← glaze.dealer.group_listed row self.s.proof p o installed
    match r with
    | core.result.Result.Ok group => ok (core.result.Result.Ok group)
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::body]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.body
  (self : store.Store) :
  Result (core.result.Result ((Array (Array Std.U8 64#usize) 2#usize) × (Slice
    Std.U8)) pingo.Abort)
  := do
  let i ← store.Setup.opened self.record.s
  let i1 ← store.PACKED * i
  let «from» ← store.NAMES + i1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.kept
  let i2 := alloc.vec.Vec.len v
  let «to» ← i2 - 32#usize
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.kept
  let record ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      v1 { «end» := «from» }
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.kept
  let body ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v2
      { start := «from», «end» := «to» }
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.kept
  let «end» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v3 { start := «to» }
  let r ← pingo.wire.Reader.new record
  let (r1, r2) ← pingo.wire.Reader.take r 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, r4) ← pingo.wire.Reader.array 64#usize r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r5, r6) ← pingo.wire.Reader.take r4 64#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r7, _) ← pingo.wire.Reader.array 64#usize r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let named1 ← store.kid record
          let z ← store.tag named1 self.i body
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
          let b ← same s «end»
          if b
          then
            let b1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 named1
                self.record.kid
            if b1
            then
              ok (core.result.Result.Ok (Array.make 2#usize [ val, val1 ],
                body))
            else ok (core.result.Result.Err pingo.Abort.Test)
          else ok (core.result.Result.Err pingo.Abort.Test)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array (Array Std.U8 64#usize) 2#usize) × (Slice Std.U8))
            (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array (Array Std.U8 64#usize) 2#usize) × (Slice Std.U8))
          (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array (Array Std.U8 64#usize) 2#usize) × (Slice Std.U8))
        (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array (Array Std.U8 64#usize) 2#usize) × (Slice Std.U8))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::loaded]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.loaded
  (s : store.Setup) (filed : ((Array Std.U8 64#usize) × Std.Usize))
  (stored : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result store.Store pingo.Abort)
  := do
  let (a, i) := filed
  let r ← pingo.wire.Reader.new stored
  let (r1, r2) ← pingo.wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← store.Setup.opened s
    let i2 ← store.PACKED * i1
    let i3 ← store.NAMES + i2
    let (r3, r4) ← pingo.wire.Reader.take r2 i3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i4 ← class.Class.n s.class
      if val >= i4
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        if val != i
        then ok (core.result.Result.Err pingo.Abort.Refused)
        else
          let i5 ← store.Setup.body s val
          let i6 ← i5 + 32#usize
          let (r5, r6) ← pingo.wire.Reader.take r4 i6
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r7 ← pingo.wire.Reader.done r6
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i7 := Slice.len stored
              let i8 ← i7 - 2#usize
              let r8 ← space Std.U8 i8
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let kept ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    val2
                let (v, deref_mut_back) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    kept
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    stored { start := 2#usize }
                let v1 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
                let r9 ← store.certified s a val1 certificate
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let kept1 := deref_mut_back v1
                  let r10 ←
                    store.Store.body
                      { record := val3, i := val, kept := kept1 }
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    ok (core.result.Result.Ok
                      { record := val3, i := val, kept := kept1 })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      store.Store (core.convert.FromSame pingo.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    store.Store (core.convert.FromSame pingo.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  store.Store (core.convert.FromSame pingo.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                store.Store (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Store (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Store (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Store (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::load]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.load
  (description : Slice Std.U8) (filed : ((Array Std.U8 64#usize) × Std.Usize))
  (stored : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result store.Store pingo.Abort)
  := do
  let r ← store.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    store.loaded val filed stored certificate
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Store (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::record]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.impl.record (self : store.Store) : Result store.Record := do
  ok self.record

/-- [glaze_keygen::store::copy]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.copy
  (asked : Slice (Std.U8 × (Slice Std.Usize))) («from» : Std.Usize)
  («to» : Std.Usize) (out : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.Usize)))
  :
  Result (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.Usize)))
  := do
  let i ← «to» - «from»
  if i = 1#usize
  then
    let (i1, _) ← Slice.index_usize asked «from»
    let (_, s) ← Slice.index_usize asked «from»
    let _ ← Slice.index_usize asked «from»
    let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
    alloc.vec.Vec.push out (i1, v)
  else
    if «to» > «from»
    then
      let i1 ← «to» - «from»
      let i2 ← i1 / 2#usize
      let half ← «from» + i2
      let out1 ← store.copy asked «from» half out
      store.copy asked half «to» out1
    else ok out
partial_fixpoint

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::redraw]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.redraw
  {W : Type} (WorkersInst : Workers W) (self : store.Store)
  (names : Array (Array Std.U8 64#usize) 2#usize) (body : Slice Std.U8)
  (masks : Slice Std.U32) (workers : W) :
  Result (core.result.Result rests.Direct pingo.Abort)
  := do
  let i := Slice.len body
  let i1 ← i - 32#usize
  let seeds ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) body { «end» := i1 }
  let i2 := Slice.len body
  let i3 ← i2 - 32#usize
  let digest ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
      { start := i3 }
  let a ← Array.index_usize names 0#usize
  let a1 ← Array.index_usize names 1#usize
  let source ← draws.Source.new self.record.s.class a a1 self.i
  let r ← rests.direct WorkersInst source seeds masks workers
  match r with
  | core.result.Result.Ok made =>
    let a2 ← Array.index_usize names 1#usize
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        made.totals.common
    let s := alloc.vec.Vec.deref v
    let z ← drawn a2 self.i s
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
    let b ← same s1 digest
    if b
    then ok r
    else ok (core.result.Result.Err pingo.Abort.Test)
  | core.result.Result.Err a2 =>
    match a2 with
    | pingo.Abort.Malformed => ok r
    | pingo.Abort.Refused => ok r
    | pingo.Abort.Test => ok r
    | pingo.Abort.Own => ok (core.result.Result.Err pingo.Abort.Test)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::key]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Store.key_loop.body
  (self : store.Store) (pairs : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some j =>
    let i ← lift (core.convert.num.FromUsizeBool.from (j >= self.i))
    let i1 ← j + i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) keys i1
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i2 ← 32#usize * j
    let i3 ← 32#usize * j
    let i4 ← i3 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) pairs { start := i2, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let keys1 := index_mut_back a1
    ok (cont (iter1, keys1))

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::key]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Store.key_loop
  (self : store.Store) (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice Std.U8) (keys : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, keys1) => store.Store.key_loop.body self pairs iter1 keys1)
    (iter, keys)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::key]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.key
  (self : store.Store) (row : glaze.params.Row) (set : Slice Std.Usize)
  (held : ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
  (alloc.vec.Vec (Array Std.I64 256#usize))))) (pairs : Slice Std.U8)
  (group : Array Std.U8 64#usize) :
  Result (core.result.Result glaze.session.Key pingo.Abort)
  := do
  let (share, rest) := held
  let scale ← class.Class.scale self.record.s.class
  let (v, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) rest
  let (v1, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.I64
      256#usize)) v
  let d ← glaze.params.derive row
  let r ← glaze.key.test row d { x := v1, scale }
  match r with
  | core.result.Result.Ok tested =>
    let a := Array.repeat 32#usize 0#u8
    let i ← class.Class.n self.record.s.class
    let keys ←
      alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
        i
    let i1 ← class.Class.n self.record.s.class
    let i2 ← i1 - 1#usize
    let keys1 ←
      store.Store.key_loop self { start := 0#usize, «end» := i2 } pairs keys
    let z ← store.own_key self.record.kid self.i pairs
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) keys1 self.i
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) share
    let s := alloc.vec.Vec.deref v2
    let share1 ← store.unpack_long s
    let set1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
    let l ← glaze.list.List.Insts.CoreCloneClone.clone self.record.s.class.list
    let keys2 := index_mut_back a1
    ok (core.result.Result.Ok
      {
        id := self.i,
        share := share1,
        scale,
        tested,
        pairs := keys2,
        set := set1,
        group,
        list := (some l)
      })
  | core.result.Result.Err _ => ok (core.result.Result.Err pingo.Abort.Own)

/-- [glaze_keygen::store::packed]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.packed
  (made : rests.Direct) (x : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let s ← rests.Direct.share made x
  let i := Slice.len s
  let i1 ← store.PACKED * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let share ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s1 ← rests.Direct.share made x
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) share
  let v2 ← store.pack_long s1 v1
  let share1 := deref_mut_back v2
  let s2 ← rests.Direct.rest made x
  let v3 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI64) s2
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v3
  ok (share1, z)

/-- [glaze_keygen::store::place]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.place_loop.body
  (sets1 : Slice Std.U32) (set : Std.U32)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some x =>
    let i ← Slice.index_usize sets1 x
    if i = set
    then ok (done o)
    else ok (cont iter1)

/-- [glaze_keygen::store::place]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.place_loop
  (iter : core.ops.range.Range Std.Usize) (sets1 : Slice Std.U32)
  (set : Std.U32) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => store.place_loop.body sets1 set iter1)
    iter

/-- [glaze_keygen::store::place]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.place
  (sets1 : Slice Std.U32) (set : Std.U32) : Result (Option Std.Usize) := do
  let i := Slice.len sets1
  store.place_loop { start := 0#usize, «end» := i } sets1 set

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::entry]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.entry
  (self : store.Store) (own : Slice Std.U32) (set : Std.U32)
  (body : Slice Std.U8) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))) pingo.Abort)
  := do
  let i ← class.Class.polys self.record.s.class
  let half ← store.PACKED * i
  let i1 ← 2#usize * half
  let o ← store.place own set
  let r ← core.option.Option.ok_or o pingo.Abort.Refused
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «at» ← i1 * val
    let i2 ← «at» + half
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := «at», «end» := i2 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let share ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i3 ← «at» + half
    let i4 ← 2#usize * half
    let i5 ← «at» + i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i3, «end» := i5 }
    let v1 ← store.unpack_long s1
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) v1
    ok (core.result.Result.Ok (share, z))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
      (alloc.vec.Vec (Array Std.I64 256#usize)))) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::held]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.held
  (self : store.Store) (made : Option rests.Direct) (own : Slice Std.U32)
  (x : Std.Usize) (set : Std.U32) (body : Slice Std.U8) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))) pingo.Abort)
  := do
  match made with
  | none => store.Store.entry self own set body
  | some made1 => let p ← store.packed made1 x
                  ok (core.result.Result.Ok p)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::each_key]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Store.each_key_loop.body
  (c : class.Class) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (p : glaze_proof.params.Params) (v : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 32#usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (i1 : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize)))
  (rows : Slice glaze.params.Row) (masks : Slice Std.U32)
  (made : Option rests.Direct) (pairs : Slice Std.U8) (body : Slice Std.U8)
  (own : alloc.vec.Vec Std.U32) (group : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze.session.Key) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze.session.Key)) (core.result.Result store.Keys pingo.Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok out))
  | some x =>
    let s := alloc.vec.Vec.deref own
    let i2 ← Slice.index_usize masks x
    let r ←
      store.Store.held
        {
          record :=
            {
              s := { «class» := c, did := a, few := i, proof := p, keys := v },
              kid := a1,
              rho := a2,
              centre := o,
              t := v1
            },
          i := i1,
          kept := z
        } made s x i2 body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← Slice.index_usize rows x
      let (_, v2) ← Slice.index_usize asked x
      let s1 := alloc.vec.Vec.deref v2
      let r2 ←
        store.Store.key
          {
            record :=
              {
                s :=
                  { «class» := c, did := a, few := i, proof := p, keys := v },
                kid := a1,
                rho := a2,
                centre := o,
                t := v1
              },
            i := i1,
            kept := z
          } r1 s1 val pairs group
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let out1 ← alloc.vec.Vec.push out val1
        ok (cont (iter1, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Keys (core.convert.FromSame pingo.Abort) residual
        ok (done r3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Keys (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::each_key]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Store.each_key_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (p : glaze_proof.params.Params)
  (v : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 32#usize)
  (o : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (i1 : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize)))
  (rows : Slice glaze.params.Row) (masks : Slice Std.U32)
  (made : Option rests.Direct) (pairs : Slice Std.U8) (body : Slice Std.U8)
  (out : alloc.vec.Vec glaze.session.Key) (own : alloc.vec.Vec Std.U32)
  (group : Array Std.U8 64#usize) :
  Result (core.result.Result store.Keys pingo.Abort)
  := do
  loop
    (fun (iter1, out1) => store.Store.each_key_loop.body c a i p v a1 a2 o v1
      i1 z asked rows masks made pairs body own group iter1 out1)
    (iter, out)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::each_key]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.each_key
  (self : store.Store) (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize)))
  (rows : Slice glaze.params.Row) (masks : Slice Std.U32)
  (made : Option rests.Direct) (pairs : Slice Std.U8) (body : Slice Std.U8)
  (out : alloc.vec.Vec glaze.session.Key) :
  Result (core.result.Result store.Keys pingo.Abort)
  := do
  let own ← class.Class.own_sets self.record.s.class self.i
  let p ← store.Record.public self.record
  let group ← glaze.session.key_name p
  let i := Slice.len asked
  store.Store.each_key_loop { start := 0#usize, «end» := i }
    self.record.s.class self.record.s.did self.record.s.few self.record.s.proof
    self.record.s.keys self.record.kid self.record.rho self.record.centre
    self.record.t self.i self.kept asked rows masks made pairs body out own
    group

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::admit]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Store.admit_loop.body
  (set : Slice Std.Usize) (class1 : class.Class)
  (iter : core.ops.range.Range Std.Usize) (rising : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rising)
  | some x =>
    let i ← Slice.index_usize set x
    let i1 ← class.Class.n class1
    let (iter2, b) ←
      if i < i1
      then
        do
        let b1 : Bool ←
          if x = 0#usize
          then ok true
          else
            do
            let i2 ← x - 1#usize
            let i3 ← Slice.index_usize set i2
            let i4 ← Slice.index_usize set x
            ok (i3 < i4)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, rising && b))

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::admit]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Store.admit_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (class1 : class.Class) (rising : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, rising1) => store.Store.admit_loop.body set class1 iter1
      rising1)
    (iter, rising)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::admit]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.admit
  (self : store.Store) (number1 : Std.U8) (set : Slice Std.Usize) :
  Result (core.result.Result glaze.params.Row pingo.Abort)
  := do
  let o ← glaze.list.row number1
  let r ← core.option.Option.ok_or o pingo.Abort.Refused
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len set
    let rising ←
      store.Store.admit_loop { start := 0#usize, «end» := i } set
        self.record.s.class true
    if rising
    then
      let b ← core.slice.Slice.contains core.cmp.PartialEqUsize set self.i
      if b
      then
        let b1 ← glaze.list.List.serves self.record.s.class.list val set
        if b1
        then ok (core.result.Result.Ok val)
        else ok (core.result.Result.Err pingo.Abort.Refused)
      else ok (core.result.Result.Err pingo.Abort.Refused)
    else ok (core.result.Result.Err pingo.Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      glaze.params.Row (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::admit_all]: loop body 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.store.Store.admit_all_loop.body
  (self : store.Store) (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize)))
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec glaze.params.Row) (masks : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze.params.Row) × (alloc.vec.Vec Std.U32)) (core.result.Result
    ((alloc.vec.Vec glaze.params.Row) × (alloc.vec.Vec Std.U32)) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (rows, masks)))
  | some x =>
    let (i, _) ← Slice.index_usize asked x
    let (_, v) ← Slice.index_usize asked x
    let s := alloc.vec.Vec.deref v
    let r ← store.Store.admit self i s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let rows1 ← alloc.vec.Vec.push rows val
      let (_, v1) ← Slice.index_usize asked x
      let s1 := alloc.vec.Vec.deref v1
      let i1 ← glaze.list.mask s1
      let masks1 ← alloc.vec.Vec.push masks i1
      ok (cont (iter1, rows1, masks1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec glaze.params.Row) × (alloc.vec.Vec Std.U32))
          (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::admit_all]: loop 0:
    Source: 'glaze/keygen/src/store.rs' -/
@[rust_loop]
def _root_.glaze_keygen.store.Store.admit_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : store.Store)
  (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize)))
  (rows : alloc.vec.Vec glaze.params.Row) (masks : alloc.vec.Vec Std.U32) :
  Result (core.result.Result ((alloc.vec.Vec glaze.params.Row) × (alloc.vec.Vec
    Std.U32)) pingo.Abort)
  := do
  loop
    (fun (iter1, rows1, masks1) => store.Store.admit_all_loop.body self asked
      iter1 rows1 masks1)
    (iter, rows, masks)

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::admit_all]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.admit_all
  (self : store.Store) (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize))) :
  Result (core.result.Result ((alloc.vec.Vec glaze.params.Row) × (alloc.vec.Vec
    Std.U32)) pingo.Abort)
  := do
  let i := Slice.len asked
  let r ← space glaze.params.Row i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len asked
    let r1 ← space Std.U32 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 := Slice.len asked
      store.Store.admit_all_loop { start := 0#usize, «end» := i2 } self asked
        val val1
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec glaze.params.Row) × (alloc.vec.Vec Std.U32))
        (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec glaze.params.Row) × (alloc.vec.Vec Std.U32))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::derive]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.derive
  {W : Type} (WorkersInst : Workers W) (self : store.Store)
  (asked : Slice (Std.U8 × (alloc.vec.Vec Std.Usize))) (workers : W) :
  Result (core.result.Result store.Keys pingo.Abort)
  := do
  let r ← store.Store.admit_all self asked
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (rows, masks) := val
    let r1 ← store.Store.body self
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue p =>
      let (names, body) := p
      let i ← class.Class.n self.record.s.class
      let i1 ← i - 1#usize
      let i2 ← 32#usize * i1
      let pairs ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
          { «end» := i2 }
      let i3 ← class.Class.n self.record.s.class
      let i4 ← i3 - 1#usize
      let i5 ← 32#usize * i4
      let body1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
          { start := i5 }
      let i6 := Slice.len asked
      let r2 ← space glaze.session.Key i6
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s ← glaze.list.List.impl.sets self.record.s.class.list
        let b ← core.slice.Slice.is_empty s
        if b
        then
          let s1 := alloc.vec.Vec.deref masks
          let r3 ← store.Store.redraw WorkersInst self names body1 s1 workers
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s2 := alloc.vec.Vec.deref rows
            let s3 := alloc.vec.Vec.deref masks
            store.Store.each_key self asked s2 s3 (some val2) pairs body1 val1
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Keys (core.convert.FromSame pingo.Abort) residual
        else
          let s1 := alloc.vec.Vec.deref rows
          let s2 := alloc.vec.Vec.deref masks
          store.Store.each_key self asked s1 s2 none pairs body1 val1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Keys (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Keys (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Keys (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::{glaze_keygen::store::Store}::keys]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Store.keys
  {W : Type} (WorkersInst : Workers W) (self : store.Store)
  (asked : Slice (Std.U8 × (Slice Std.Usize))) (workers : W) :
  Result (core.result.Result store.Keys pingo.Abort)
  := do
  let i := Slice.len asked
  let r ← space (Std.U8 × (alloc.vec.Vec Std.Usize)) i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len asked
    let val1 ← store.copy asked 0#usize i1 val
    let s := alloc.vec.Vec.deref val1
    store.Store.derive WorkersInst self s workers
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Keys (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::store::empty]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.empty (id : Std.Usize) : Result glaze.session.Key := do
  let a := Array.repeat 256#usize 0#i64
  let a1 := Array.repeat 256#usize 0#i128
  let a2 := Array.repeat 256#usize 0#i128
  let a3 := Array.repeat 2#usize (1#i64, 1#i64)
  let a4 := Array.repeat 64#usize 0#u8
  ok
    {
      id,
      share := (alloc.vec.Vec.new (Array Std.I64 256#usize)),
      scale := 1#i64,
      tested :=
        {
          rest :=
            {
              x := (alloc.vec.Vec.new (Array Std.I64 256#usize)),
              scale := 1#i64
            },
          kappa := a,
          inverse := a1,
          phi := a2,
          variances := a3,
          wide := (1#i64, 1#i64),
          row := 0#u8,
          bound := (0#i64, 0#i64),
          l := 0#usize
        },
      pairs := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
      set := (alloc.vec.Vec.new Std.Usize),
      group := a4,
      list := none
    }

/-- [glaze_keygen::store::{glaze_keygen::store::Keys}::take]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Keys.take
  (self : store.Keys) (x : Std.Usize) :
  Result ((Option glaze.session.Key) × store.Keys)
  := do
  let i := alloc.vec.Vec.len self
  if x >= i
  then ok (none, self)
  else
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze.session.Key) self x
    let (k1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze.session.Key) self x
    let k2 ← store.empty k.id
    let (k3, k4) := core.mem.replace k1 k2
    let v := index_mut_back k4
    ok (some k3, v)

/-- [glaze_keygen::store::{impl core::ops::deref::Deref<[glaze::session::Key]> for glaze_keygen::store::Keys}::deref]:
    Source: 'glaze/keygen/src/store.rs' -/
def _root_.glaze_keygen.store.Keys.Insts.CoreOpsDerefDerefSliceKey.deref
  (self : store.Keys) : Result (Slice glaze.session.Key) := do
  ok (alloc.vec.Vec.deref self)

/-- Trait implementation: [glaze_keygen::store::{impl core::ops::deref::Deref<[glaze::session::Key]> for glaze_keygen::store::Keys}]
    Source: 'glaze/keygen/src/store.rs' -/
@[reducible]
def _root_.glaze_keygen.store.Keys.Insts.CoreOpsDerefDerefSliceKey : core.ops.deref.Deref
  store.Keys (Slice glaze.session.Key) := {
  deref := store.Keys.Insts.CoreOpsDerefDerefSliceKey.deref
}

end glaze_keygen
