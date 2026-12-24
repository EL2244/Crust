-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
import Rust.PingoKeys.Funs.Ext
import Rust.PingoKeys.Funs.Key
import Rust.PingoKeys.Funs.Memory
import Rust.PingoKeys.Funs.Ramp
import Rust.PingoKeys.Funs.RampRests
import Rust.PingoKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::keygen::VERSION]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.pingo.keygen.VERSION : Std.U8 := 1#u8

/-- [pingo::keygen::HEAD]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.pingo.keygen.HEAD : Result Std.Usize := do
  let i ← 1#usize + 72#usize
  i + 88#usize

/-- [pingo::keygen::KEYS]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.pingo.keygen.KEYS : Result Std.Usize := ext.IDENTITY + ext.KEM

/-- [pingo::keygen::PART]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.pingo.keygen.PART : Result Std.Usize := do
  let i ← key.FRACTION
  let i1 ← key.IMAGE
  i + i1

/-- [pingo::keygen::ENTRY]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.pingo.keygen.ENTRY : Result Std.Usize := do let i ← keygen.PART
                                                       64#usize + i

/-- [pingo::keygen::RECORD]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.pingo.keygen.RECORD : Result Std.Usize := do
  let i ← key.FRACTION
  let i1 ← 288#usize + i
  let i2 ← key.IMAGE
  i1 + i2

/-- [pingo::keygen::CONTEXT]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.pingo.keygen.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 99#u8, 101#u8, 114#u8,
      116#u8, 105#u8, 102#u8, 121#u8
      ])

/-- [pingo::keygen::BLOCK]
    Source: 'glaze/shared/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.pingo.keygen.BLOCK : Std.Usize := 16#usize

/-- [pingo::keygen::absorb]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.absorb
  (x : mldsa.keccak.Xof) (parts : Slice (Slice Std.U8)) («from» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let x1 ← mldsa.keccak.Xof.absorb x s
    let i1 ← «from» + 1#usize
    keygen.absorb x1 parts i1
  else ok x
partial_fixpoint

/-- [pingo::keygen::hash]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.hash
  (label : Slice Std.U8) (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Xof
  := do
  let x ← mldsa.keccak.Xof.labelled label
  keygen.absorb x parts 0#usize

/-- [pingo::keygen::number]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.number (i : Std.Usize) : Result (Array Std.U8 2#usize) := do
  hash.number i

/-- [pingo::keygen::certifies]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.certifies
  (kid : Array Std.U8 64#usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice kid)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← keygen.number j
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [pingo::keygen::secret]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.secret
  (N : Std.Usize) (x : mldsa.keccak.Xof) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← mldsa.keccak.Xof.finish x
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a2 := index_mut_back s2
  ok (deref_mut_back a2)

/-- [pingo::keygen::same]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [pingo::keygen::same]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => keygen.same_loop.body a b iter1 d1)
    (iter, d)

/-- [pingo::keygen::same]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let d ← keygen.same_loop { start := 0#usize, «end» := i } a b 0#u8
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#u8)

/-- [pingo::keygen::enrol]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.enrol
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 101#u8, 110#u8, 114#u8,
        111#u8, 108#u8, 45#u8, 105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8,
        116#u8, 121#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  let x ← keygen.hash s s2
  let z ← keygen.secret 32#usize x
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let v ← ext.identity a
  let identity ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s3 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 101#u8, 110#u8, 114#u8,
        111#u8, 108#u8, 45#u8, 107#u8, 101#u8, 109#u8
        ]))
  let s4 ← lift (Array.to_slice seed)
  let s5 ← lift (Array.to_slice (Array.make 1#usize [ s4 ]))
  let x1 ← keygen.hash s3 s5
  let z1 ← keygen.secret 64#usize x1
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let v1 ← ext.kem_public a1
  let kem ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i ← keygen.KEYS
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) identity
  let s6 := alloc.vec.Vec.deref v2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) kem
  let s7 := alloc.vec.Vec.deref v3
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s7

/-- [pingo::keygen::whole]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.whole_loop.body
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
    let i1 ← keygen.KEYS
    ok (cont (iter1, ok1 && (i = i1)))

/-- [pingo::keygen::whole]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [pingo::keygen::whole]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.whole (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  keygen.whole_loop { start := 0#usize, «end» := i } keys true

/-- [pingo::keygen::describe]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.describe_loop.body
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

/-- [pingo::keygen::describe]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.describe_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.describe_loop.body keys iter1 out1)
    (iter, out)

/-- [pingo::keygen::describe]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.describe
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ← keygen.whole keys
  if b
  then
    let i := Slice.len keys
    let i1 ← keygen.KEYS
    let i2 ← i1 * i
    let i3 ← keygen.HEAD
    let i4 ← i3 + i2
    let r ← memory.space Std.U8 i4
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let val1 ← alloc.vec.Vec.push val keygen.VERSION
      let a ← params.Row.bytes row
      let s ← lift (Array.to_slice a)
      let val2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val1 s
      let o ← ramp.Ramp.new row
      let r1 ← core.option.Option.ok_or o Abort.Refused
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let a1 ← ramp.Ramp.bytes val3
        let s1 ← lift (Array.to_slice a1)
        let val4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val2 s1
        let i5 := Slice.len keys
        let out ←
          keygen.describe_loop { start := 0#usize, «end» := i5 } keys val4
        ok (core.result.Result.Ok out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [pingo::keygen::digest]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.digest
  (description : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 100#u8, 101#u8, 115#u8, 99#u8, 114#u8, 105#u8, 112#u8, 116#u8,
        105#u8, 111#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ description ]))
  let x ← keygen.hash s s1
  mldsa.keccak.Xof.digest64 x

/-- [pingo::keygen::{pingo::keygen::Setup}::kem]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.kem
  (self : keygen.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let i ← keygen.KEYS
  let i1 ← i * j
  let i2 ← i1 + ext.IDENTITY
  let i3 ← j + 1#usize
  let i4 ← keygen.KEYS
  let i5 ← i4 * i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.keys { start := i2, «end» := i5 }

/-- [pingo::keygen::{pingo::keygen::Setup}::identity]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.identity
  (self : keygen.Setup) (j : Std.Usize) : Result (Slice Std.U8) := do
  let i ← keygen.KEYS
  let i1 ← i * j
  let i2 ← keygen.KEYS
  let i3 ← i2 * j
  let i4 ← i3 + ext.IDENTITY
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.keys { start := i1, «end» := i4 }

/-- [pingo::keygen::{pingo::keygen::Setup}::apart]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.apart
  (self : keygen.Setup) (j : Std.Usize) (l : Std.Usize) : Result Bool := do
  let s ← keygen.Setup.kem self j
  let s1 ← keygen.Setup.kem self l
  let b ←
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s s1
  if b
  then
    let s2 ← keygen.Setup.identity self j
    let s3 ← keygen.Setup.identity self l
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU8) s2 s3
  else ok false

/-- [pingo::keygen::{pingo::keygen::Setup}::fine]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.fine_loop.body
  (self : keygen.Setup) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some l => let b ← keygen.Setup.apart self j l
              ok (cont (iter1, fine && b))

/-- [pingo::keygen::{pingo::keygen::Setup}::fine]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.fine_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Setup) (j : Std.Usize)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => keygen.Setup.fine_loop.body self j iter1 fine1)
    (iter, fine)

/-- [pingo::keygen::{pingo::keygen::Setup}::fine]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.fine (self : keygen.Setup) (j : Std.Usize) : Result Bool := do
  let s ← keygen.Setup.kem self j
  let fine ← ext.kem_valid s
  keygen.Setup.fine_loop { start := 0#usize, «end» := j } self j fine

/-- [pingo::keygen::{pingo::keygen::Setup}::names]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.names
  (description : Slice Std.U8) (row : params.Row) :
  Result (core.result.Result Bool Abort)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
  let r ← keygen.describe row s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len description
    let i1 ← keygen.KEYS
    let i2 ← i1 * row.n
    let i3 ← keygen.HEAD
    let i4 ← i3 + i2
    if i = i4
    then
      let i5 ← keygen.HEAD
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) description
          { «end» := i5 }
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          val ()
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
      ok (core.result.Result.Ok b)
    else ok (core.result.Result.Ok false)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame Abort) residual

/-- [pingo::keygen::{pingo::keygen::Setup}::row]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.impl.row_loop.body
  (description : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (found : Option params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option params.Row))
    (core.result.Result (Option params.Row) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok found))
  | some a =>
    let r ← Array.index_usize params.ROWS a
    let r1 ← keygen.Setup.names description r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if val
      then let r2 ← Array.index_usize params.ROWS a
           ok (cont (iter1, some r2))
      else ok (cont (iter1, found))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option params.Row) (core.convert.FromSame Abort) residual
      ok (done r2)

/-- [pingo::keygen::{pingo::keygen::Setup}::row]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.impl.row_loop
  (iter : core.ops.range.Range Std.Usize) (description : Slice Std.U8)
  (found : Option params.Row) :
  Result (core.result.Result (Option params.Row) Abort)
  := do
  loop
    (fun (iter1, found1) => keygen.Setup.impl.row_loop.body description iter1
      found1)
    (iter, found)

/-- [pingo::keygen::{pingo::keygen::Setup}::row]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.impl.row
  (description : Slice Std.U8) :
  Result (core.result.Result (Option params.Row) Abort)
  := do
  let s ← lift (Array.to_slice params.ROWS)
  let i := Slice.len s
  keygen.Setup.impl.row_loop { start := 0#usize, «end» := i } description none

/-- [pingo::keygen::{pingo::keygen::Setup}::read]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.read_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (val : ramp.Ramp) (a : Array Std.U8 64#usize) (val1 : alloc.vec.Vec Std.U8)
  (v : alloc.vec.Vec (Std.U64 × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    keygen.Setup Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok
      {
        row :=
          {
            t := i,
            n := i1,
            f := i2,
            active := i3,
            dev1 := i4,
            dev2 := i5,
            b := i6,
            level := i7,
            chain := i8
          },
        ramp := val,
        did := a,
        keys := val1,
        seeds := v
      }))
  | some j =>
    let b ←
      keygen.Setup.fine
        {
          row :=
            {
              t := i,
              n := i1,
              f := i2,
              active := i3,
              dev1 := i4,
              dev2 := i5,
              b := i6,
              level := i7,
              chain := i8
            },
          ramp := val,
          did := a,
          keys := val1,
          seeds := v
        } j
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err Abort.Refused))

/-- [pingo::keygen::{pingo::keygen::Setup}::read]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.read_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (val : ramp.Ramp)
  (a : Array Std.U8 64#usize) (val1 : alloc.vec.Vec Std.U8)
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) :
  Result (core.result.Result keygen.Setup Abort)
  := do
  loop
    (fun iter1 => keygen.Setup.read_loop.body i i1 i2 i3 i4 i5 i6 i7 i8 val a
      val1 v iter1)
    iter

/-- [pingo::keygen::{pingo::keygen::Setup}::read]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.read
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Setup Abort)
  := do
  let r ← keygen.Setup.impl.row description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← core.option.Option.ok_or val Abort.Malformed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o ← ramp.Ramp.new val1
      let r2 ← core.option.Option.ok_or o Abort.Refused
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i ← keygen.HEAD
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) description
            { start := i }
        let r3 ← memory.copy s
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let a ← keygen.digest description
          keygen.Setup.read_loop { start := 0#usize, «end» := val1.n } 
            val1.t val1.n val1.f val1.active val1.dev1 val1.dev2 val1.b
            val1.level val1.chain val2 a val3 (alloc.vec.Vec.new (Std.U64 ×
            Std.Usize))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.Setup (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.Setup (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Setup (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Setup (core.convert.FromSame Abort) residual

/-- [pingo::keygen::{pingo::keygen::Setup}::certifier]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.certifier
  (self : keygen.Setup) (kid : Array Std.U8 64#usize) (j : Std.Usize)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ← keygen.Setup.identity self j
  let v ← keygen.certifies kid j
  let s1 := alloc.vec.Vec.deref v
  ext.verify s keygen.CONTEXT s1 sig

/-- [pingo::keygen::{pingo::keygen::Setup}::serves]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.serves
  (self : keygen.Setup) (served : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Setup Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.did served
  if b
  then ok (core.result.Result.Ok self)
  else ok (core.result.Result.Err Abort.Refused)

/-- [pingo::keygen::{pingo::keygen::Setup}::deal]: loop body 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.deal_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (left : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some _ =>
    let i ← left - 1#u64
    let left1 ← lift (left &&& i)
    ok (cont (iter1, left1))

/-- [pingo::keygen::{pingo::keygen::Setup}::deal]: loop 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.deal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (left : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, left1) => keygen.Setup.deal_loop0_loop0.body iter1 left1)
    (iter, left)

/-- [pingo::keygen::{pingo::keygen::Setup}::deal]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.deal_loop0.body
  (r : ramp.Ramp) (holders : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (val : alloc.vec.Vec (Std.U64 × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × Std.Usize))) (alloc.vec.Vec (Std.U64 × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some m =>
    let left ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        holders m
    let i ← ramp.Ramp.g r
    let i1 ← m % i
    let left1 ←
      keygen.Setup.deal_loop0_loop0 { start := 0#usize, «end» := i1 } left
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        holders m
    let i3 ← core.num.U64.trailing_zeros left1
    let i4 ← lift (UScalar.cast .Usize i3)
    let v ← alloc.vec.Vec.push val (i2, i4)
    ok (cont (iter1, v))

/-- [pingo::keygen::{pingo::keygen::Setup}::deal]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (r : ramp.Ramp)
  (val : alloc.vec.Vec (Std.U64 × Std.Usize)) (holders : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec (Std.U64 × Std.Usize))
  := do
  loop
    (fun (iter1, val1) => keygen.Setup.deal_loop0.body r holders iter1 val1)
    (iter, val)

/-- [pingo::keygen::{pingo::keygen::Setup}::deal]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.deal
  (self : keygen.Setup) : Result (core.result.Result keygen.Setup Abort) := do
  let r ← ramp.Ramp.holders self.ramp
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let r1 ← memory.space (Std.U64 × Std.Usize) i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := alloc.vec.Vec.len val
      let v ←
        keygen.Setup.deal_loop0 { start := 0#usize, «end» := i1 } self.ramp
          val1 val
      ok (core.result.Result.Ok { self with seeds := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Setup (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Setup (core.convert.FromSame Abort) residual

/-- [pingo::keygen::{pingo::keygen::Setup}::parcel]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.parcel_loop.body
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some m =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.Usize)) v m
    let b : Bool ←
      if i1 = i
      then
        do
        let (i2, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
            Std.Usize)) v m
        let i3 ← i2 >>> j
        let i4 ← lift (i3 &&& 1#u64)
        ok (i4 = 1#u64)
      else ok false
    let i2 ← lift (core.convert.num.FromUsizeBool.from b)
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [pingo::keygen::{pingo::keygen::Setup}::parcel]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.parcel_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize) (j : Std.Usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => keygen.Setup.parcel_loop.body v i j iter1 count1)
    (iter, count)

/-- [pingo::keygen::{pingo::keygen::Setup}::parcel]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.parcel
  (self : keygen.Setup) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i1 := alloc.vec.Vec.len self.seeds
  let count ←
    keygen.Setup.parcel_loop { start := 0#usize, «end» := i1 } self.seeds i j
      0#usize
  let i2 ← 32#usize * count
  let i3 ← ext.KEM + i2
  i3 + 32#usize

/-- [pingo::keygen::{pingo::keygen::Setup}::first]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.first_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (r : ramp.Ramp) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i9 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some j =>
    if j != i9
    then
      let i10 ←
        keygen.Setup.parcel
          {
            row :=
              {
                t := i,
                n := i1,
                f := i2,
                active := i3,
                dev1 := i4,
                dev2 := i5,
                b := i6,
                level := i7,
                chain := i8
              },
            ramp := r,
            did := a,
            keys := v,
            seeds := v1
          } i9 j
      let len1 ← len + i10
      ok (cont (iter1, len1))
    else ok (cont (iter1, len))

/-- [pingo::keygen::{pingo::keygen::Setup}::first]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.first_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (r : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i9 : Std.Usize) (len : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => keygen.Setup.first_loop.body i i1 i2 i3 i4 i5 i6 i7
      i8 r a v v1 i9 iter1 len1)
    (iter, len)

/-- [pingo::keygen::{pingo::keygen::Setup}::first]:
    Source: 'glaze/shared/src/keygen.rs' -/
@[reducible]
def _root_.pingo.keygen.Setup.first
  (self : keygen.Setup) (i : Std.Usize) : Result Std.Usize := do
  keygen.Setup.first_loop { start := 0#usize, «end» := self.row.n } self.row.t
    self.row.n self.row.f self.row.active self.row.dev1 self.row.dev2
    self.row.b self.row.level self.row.chain self.ramp self.did self.keys
    self.seeds i 64#usize

/-- [pingo::keygen::{pingo::keygen::Setup}::certified]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.Setup.certified_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (r : ramp.Ramp) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some j =>
    let i9 ← ext.SIGNATURE * j
    let i10 ← j + 1#usize
    let i11 ← ext.SIGNATURE * i10
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) certificate { start := i9, «end» := i11 }
    let b ←
      keygen.Setup.certifier
        {
          row :=
            {
              t := i,
              n := i1,
              f := i2,
              active := i3,
              dev1 := i4,
              dev2 := i5,
              b := i6,
              level := i7,
              chain := i8
            },
          ramp := r,
          did := a,
          keys := v,
          seeds := v1
        } kid j s
    if b
    then ok (cont iter1)
    else ok (done (core.result.Result.Err Abort.Test))

/-- [pingo::keygen::{pingo::keygen::Setup}::certified]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.Setup.certified_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (r : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  loop
    (fun iter1 => keygen.Setup.certified_loop.body i i1 i2 i3 i4 i5 i6 i7 i8 r
      a v v1 kid certificate iter1)
    iter

/-- [pingo::keygen::{pingo::keygen::Setup}::certified]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.Setup.certified
  (self : keygen.Setup) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len certificate
  let i1 ← ext.SIGNATURE * self.row.n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    keygen.Setup.certified_loop { start := 0#usize, «end» := self.row.n }
      self.row.t self.row.n self.row.f self.row.active self.row.dev1
      self.row.dev2 self.row.b self.row.level self.row.chain self.ramp 
      self.did self.keys self.seeds kid certificate

/-- [pingo::keygen::verify]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.verify
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (record : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result key.Group Abort)
  := do
  let a ← key.kid record
  let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a kid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r ← keygen.Setup.read description
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len record
      let i1 ← keygen.RECORD
      if i != i1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let r1 ← keygen.Setup.certified val kid certificate
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          key.Group.read val.row val.did record
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Group (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame Abort) residual

/-- [pingo::keygen::tag]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.tag
  (kid : Array Std.U8 64#usize) (i : Std.Usize) (seeds1 : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 116#u8, 111#u8, 114#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice kid)
  let a ← keygen.number i
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, seeds1 ]))
  let x ← keygen.hash s s3
  keygen.secret 32#usize x

/-- [pingo::keygen::load]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.load
  (description : Slice Std.U8) (filed : ((Array Std.U8 64#usize) × Std.Usize))
  (stored : Slice Std.U8) (certificate : Slice Std.U8) :
  Result (core.result.Result key.Store Abort)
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
          let r7 ← keygen.verify description a val1 certificate
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let z ← keygen.tag val3.kid val val2
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            let (r8, _) ← wire.Reader.take r6 32#usize
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let b ← keygen.same s val4
              if b
              then
                let a2 ← alloc.sync.Arc.new val3
                let r9 ← memory.copy val2
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  key.Store.new a2 val val5
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.Store (core.convert.FromSame Abort) residual
              else ok (core.result.Result.Err Abort.Test)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Store (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Store (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Store (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Store (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Store (core.convert.FromSame Abort) residual

/-- [pingo::keygen::named]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.named
  (stored : Slice Std.U8) :
  Result (core.result.Result (Std.Usize × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← wire.Reader.new stored
  let (r1, r2) ← wire.Reader.number r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← keygen.RECORD
    let (r3, _) ← wire.Reader.take r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← key.kid val1
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
      ok (core.result.Result.Ok (val, a, v))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Std.Usize × (Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [pingo::keygen::unpad]: loop body 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.unpad_loop0_loop0.body
  (sealed : Slice Std.U8) («at» : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (seeds1 : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8)) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, seeds1))
  | some b =>
    let i ← «at» + b
    let i1 ← Slice.index_usize sealed i
    let (i2, pad1) ← mldsa.keccak.Stream.byte pad
    let i3 ← 32#usize * m
    let i4 ← i3 + b
    let i5 ← lift (i1 ^^^ i2)
    let s ← Slice.update seeds1 i4 i5
    ok (cont (iter1, pad1, s))

/-- [pingo::keygen::unpad]: loop 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.unpad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sealed : Slice Std.U8)
  (pad : mldsa.keccak.Stream) (seeds1 : Slice Std.U8) («at» : Std.Usize)
  (m : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, seeds2) => keygen.unpad_loop0_loop0.body sealed «at» m
      iter1 pad1 seeds2)
    (iter, pad, seeds1)

/-- [pingo::keygen::unpad]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.unpad_loop0.body
  (dealers : Slice Std.Usize) (j : Std.Usize) (sealed : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (seeds1 : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8) × Std.Usize) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, seeds1))
  | some m =>
    let i ← Slice.index_usize dealers m
    if i = j
    then
      let (pad1, seeds2) ←
        keygen.unpad_loop0_loop0 { start := 0#usize, «end» := 32#usize } sealed
          pad seeds1 «at» m
      let at1 ← «at» + 32#usize
      ok (cont (iter1, pad1, seeds2, at1))
    else ok (cont (iter1, pad, seeds1, «at»))

/-- [pingo::keygen::unpad]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.unpad_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.Usize)
  (j : Std.Usize) (sealed : Slice Std.U8) (pad : mldsa.keccak.Stream)
  (seeds1 : Slice Std.U8) («at» : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, seeds2, at1) => keygen.unpad_loop0.body dealers j sealed
      iter1 pad1 seeds2 at1)
    (iter, pad, seeds1, «at»)

/-- [pingo::keygen::unpad]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.unpad
  (dealers : Slice Std.Usize) (j : Std.Usize) (sealed : Slice Std.U8)
  (pad : mldsa.keccak.Stream) (seeds1 : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i := Slice.len dealers
  keygen.unpad_loop0 { start := 0#usize, «end» := i } dealers j sealed pad
    seeds1 0#usize

/-- [pingo::keygen::sealing]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.sealing
  (sid : Array Std.U8 64#usize) (j : Std.Usize) (sd : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let a ← keygen.number j
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, sd ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.finish x

/-- [pingo::keygen::cover]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.cover_loop.body
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (x : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8)) (mldsa.keccak.Stream × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, x))
  | some b =>
    let (i, pad1) ← mldsa.keccak.Stream.byte pad
    let i1 ← Slice.index_usize x b
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update x b i2
    ok (cont (iter1, pad1, s))

/-- [pingo::keygen::cover]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.cover_loop
  (iter : core.ops.range.Range Std.Usize) (pad : mldsa.keccak.Stream)
  (x : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, pad1, x1) => keygen.cover_loop.body iter1 pad1 x1)
    (iter, pad, x)

/-- [pingo::keygen::cover]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.cover
  (pad : mldsa.keccak.Stream) (x : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i := Slice.len x
  keygen.cover_loop { start := 0#usize, «end» := i } pad x

/-- [pingo::keygen::add_steps]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.add_steps_loop.body
  (part : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (steps : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done steps)
  | some c =>
    let i ← Slice.index_usize steps c
    let i1 ← Slice.index_usize part c
    let i2 ← i + i1
    let i3 ← 1#u32 <<< ramp.GRID
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let s ← Slice.update steps c i5
    ok (cont (iter1, s))

/-- [pingo::keygen::add_steps]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.add_steps_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice Std.U32)
  (part : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, steps1) => keygen.add_steps_loop.body part iter1 steps1)
    (iter, steps)

/-- [pingo::keygen::add_steps]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.add_steps
  (steps : Slice Std.U32) (part : Slice Std.U32) : Result (Slice Std.U32) := do
  let i ← ramp.SIZE
  keygen.add_steps_loop { start := 0#usize, «end» := i } steps part

/-- [pingo::keygen::add_rows]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.add_rows_loop.body
  (image : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a, index_mut_back) ← Slice.index_mut_usize t l
    let a1 ← Slice.index_usize image l
    let a2 ← mldsa.ring.add_assign a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [pingo::keygen::add_rows]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.add_rows_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.add_rows_loop.body image iter1 t1)
    (iter, t)

/-- [pingo::keygen::add_rows]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.add_rows
  (t : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i ← params.K
  keygen.add_rows_loop { start := 0#usize, «end» := i } t image

/-- [pingo::keygen::{pingo::keygen::KeyGen}::draw]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.draw
  (N : Std.Usize) (self : keygen.KeyGen) (what : Std.U8) (x : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.run
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ what ]))
  let i ← lift (UScalar.cast .U32 x)
  let a1 ← lift (core.num.U32.to_le_bytes i)
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x1 ← keygen.hash s s4
  keygen.secret N x1

/-- [pingo::keygen::{pingo::keygen::KeyGen}::draw_on]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.draw_on
  (N : Std.Usize) (self : keygen.KeyGen) (what : Std.U8)
  (x : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.run
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ what ]))
  let s3 ← lift (Array.to_slice x)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let x1 ← keygen.hash s s4
  keygen.secret N x1

/-- [pingo::keygen::{pingo::keygen::KeyGen}::others]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.others_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != i
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::others]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.others_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => keygen.KeyGen.others_loop.body i iter1 out1)
    (iter, out)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::others]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.others
  (self : keygen.KeyGen) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.s.row.n
  keygen.KeyGen.others_loop { start := 0#usize, «end» := self.s.row.n } 
    self.i out

/-- [pingo::keygen::{pingo::keygen::KeyGen}::keyed]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.keyed
  (label : Slice Std.U8) («name» : Array Std.U8 64#usize) («from» : Std.Usize)
  («to» : Std.Usize) (more : Slice Std.U8) (ct1 : Slice Std.U8)
  (ss : Array Std.U8 32#usize) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice «name»)
  let a ← keygen.number «from»
  let s1 ← lift (Array.to_slice a)
  let a1 ← keygen.number «to»
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice ss)
  let s4 ←
    lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, more, ct1, s3 ]))
  keygen.hash label s4

/-- [pingo::keygen::{pingo::keygen::KeyGen}::pair_root]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.pair_root
  (self : keygen.KeyGen) (j : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let i ← 1#u64 <<< self.i
  let i1 ← 1#u64 <<< j
  let i2 ← lift (i ||| i1)
  let s := alloc.vec.Vec.deref self.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let s1 := alloc.vec.Vec.deref v
  key.root self.sid i2 s s1

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.begin_loop0.body
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec Std.U64)
  (dealers : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, dealers))
  | some m =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.Usize)) v m
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let (i4, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
          Std.Usize)) v m
      let held1 ← alloc.vec.Vec.push held i4
      let (_, i5) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
          Std.Usize)) v m
      let dealers1 ← alloc.vec.Vec.push dealers i5
      ok (cont (iter1, held1, dealers1))
    else ok (cont (iter1, held, dealers))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.begin_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.Usize)) (i : Std.Usize)
  (held : alloc.vec.Vec Std.U64) (dealers : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, held1, dealers1) => keygen.KeyGen.begin_loop0.body v i iter1
      held1 dealers1)
    (iter, held, dealers)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop body 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.begin_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.I64)
  (i9 : Std.Usize) (r : ramp.Ramp) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (held : alloc.vec.Vec Std.U64) (dealers : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (val : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done val)
  | some m =>
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers m
    if i10 = i
    then
      let drawn ←
        keygen.KeyGen.draw 32#usize
          {
            s :=
              {
                row :=
                  {
                    t := i1,
                    n := i2,
                    f := i3,
                    active := i4,
                    dev1 := i5,
                    dev2 := i6,
                    b := i7,
                    level := i8,
                    chain := i9
                  },
                ramp := r,
                did := a,
                keys := v,
                seeds := v1
              },
            i,
            round := 1#u8,
            lasting := z,
            run := z1,
            held,
            dealers,
            seeds := val,
            sent := v2,
            own := a1,
            listed := v3,
            sid := a2,
            salt := a3,
            rho := a4,
            part := z2,
            sd := z3
          } 1#u8 m
      let (v4, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val
      let i11 ← 32#usize * m
      let i12 ← 32#usize * m
      let i13 ← i12 + 32#usize
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v4 { start := i11, «end» := i13 }
      let a5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) drawn
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let v5 := index_mut_back s2
      let val1 := deref_mut_back v5
      ok (cont (iter1, val1))
    else ok (cont (iter1, val))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.begin_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.I64) (i9 : Std.Usize) (r : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (held : alloc.vec.Vec Std.U64) (dealers : alloc.vec.Vec Std.Usize)
  (val : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, val1) => keygen.KeyGen.begin_loop1.body i i1 i2 i3 i4 i5 i6 i7
      i8 i9 r a v v1 z z1 held dealers v2 a1 v3 a2 a3 a4 z2 z3 iter1 val1)
    (iter, val)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop body 4:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.begin_loop2_loop0_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × mldsa.keccak.Stream) ((alloc.vec.Vec Std.U8) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, pad))
  | some b =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← 32#usize * m
    let i1 ← i + b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let (i3, pad1) ← mldsa.keccak.Stream.byte pad
    let i4 ← lift (i2 ^^^ i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1, pad1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop 4:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.begin_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (pad : mldsa.keccak.Stream)
  (m : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1, pad1) => keygen.KeyGen.begin_loop2_loop0_loop0.body z m
      iter1 out1 pad1)
    (iter, out, pad)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop body 3:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.begin_loop2_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (pad : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × mldsa.keccak.Stream) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        m
    if i1 = i
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
      let i3 ← i2 >>> j
      let i4 ← lift (i3 &&& 1#u64)
      if i4 = 1#u64
      then
        let (out1, pad1) ←
          keygen.KeyGen.begin_loop2_loop0_loop0
            { start := 0#usize, «end» := 32#usize } out z pad m
        ok (cont (iter1, out1, pad1))
      else ok (cont (iter1, out, pad))
    else ok (cont (iter1, out, pad))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop 3:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.begin_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (j : Std.Usize) (pad : mldsa.keccak.Stream) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, pad1) => keygen.KeyGen.begin_loop2_loop0.body i v v1 z j
      iter1 out1 pad1)
    (iter, out, pad)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop body 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.begin_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.I64)
  (i9 : Std.Usize) (r : ramp.Ramp) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (v5 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))))) (core.result.Result (keygen.KeyGen ×
    (alloc.vec.Vec Std.U8)) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (core.result.Result.Ok
      ({
         s :=
           {
             row :=
               {
                 t := i1,
                 n := i2,
                 f := i3,
                 active := i4,
                 dev1 := i5,
                 dev2 := i6,
                 b := i7,
                 level := i8,
                 chain := i9
               },
             ramp := r,
             did := a,
             keys := v,
             seeds := v1
           },
         i,
         round := 1#u8,
         lasting := z,
         run := z1,
         held := v2,
         dealers := v3,
         seeds := z2,
         sent := v5,
         own := a1,
         listed := v4,
         sid := a2,
         salt := a3,
         rho := a4,
         part := z3,
         sd := z4
       }, out)))
  | some a5 =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a5
    let s ←
      keygen.Setup.kem
        {
          row :=
            {
              t := i1,
              n := i2,
              f := i3,
              active := i4,
              dev1 := i5,
              dev2 := i6,
              b := i7,
              level := i8,
              chain := i9
            },
          ramp := r,
          did := a,
          keys := v,
          seeds := v1
        } j
    let z5 ←
      keygen.KeyGen.draw 32#usize
        {
          s :=
            {
              row :=
                {
                  t := i1,
                  n := i2,
                  f := i3,
                  active := i4,
                  dev1 := i5,
                  dev2 := i6,
                  b := i7,
                  level := i8,
                  chain := i9
                },
              ramp := r,
              did := a,
              keys := v,
              seeds := v1
            },
          i,
          round := 1#u8,
          lasting := z,
          run := z1,
          held := v2,
          dealers := v3,
          seeds := z2,
          sent := v5,
          own := a1,
          listed := v4,
          sid := a2,
          salt := a3,
          rho := a4,
          part := z3,
          sd := z4
        } 2#u8 j
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z5
    let o1 ← ext.encaps s a6
    let r1 ← core.option.Option.ok_or o1 Abort.Refused
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ct1, ss) := val
      let s1 ←
        lift (Array.to_slice
          (Array.make 13#usize [
            112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
            121#u8, 45#u8, 112#u8, 97#u8, 100#u8
            ]))
      let s2 ← lift (Array.to_slice a1)
      let s3 := alloc.vec.Vec.deref ct1
      let a7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) ss
      let x ← keygen.KeyGen.keyed s1 a i j s2 s3 a7
      let pad ← mldsa.keccak.Xof.finish x
      let s4 := alloc.vec.Vec.deref ct1
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
      let «from» := alloc.vec.Vec.len out1
      let i10 := alloc.vec.Vec.len v2
      let out2 ←
        keygen.KeyGen.begin_loop2_loop0 { start := 0#usize, «end» := i10 } i
          out1 v2 v3 z2 j pad
      let s5 ←
        lift (Array.to_slice
          (Array.make 13#usize [
            112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
            121#u8, 45#u8, 116#u8, 97#u8, 103#u8
            ]))
      let s6 ← lift (Array.to_slice a1)
      let s7 := alloc.vec.Vec.deref ct1
      let a8 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) ss
      let x1 ← keygen.KeyGen.keyed s5 a i j s6 s7 a8
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) out2 { start := «from» }
      let tag ← mldsa.keccak.Xof.with x1 s8
      let a9 ← mldsa.keccak.Xof.digest32 tag
      let s9 ← lift (Array.to_slice a9)
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s9
      let v6 ← alloc.vec.Vec.push v5 val
      ok (cont (iter1, out3, v6))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
      ok (done r2)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]: loop 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.begin_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I64) (i6 : Std.I64)
  (i7 : Std.I64) (i8 : Std.I64) (i9 : Std.Usize) (r : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (others : alloc.vec.Vec Std.Usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  loop
    (fun (iter1, out1, v6) => keygen.KeyGen.begin_loop2.body i i1 i2 i3 i4 i5
      i6 i7 i8 i9 r a v v1 z z1 v2 v3 z2 a1 v5 a2 a3 a4 z3 z4 others iter1 out1
      v6)
    (iter, out, v4)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::begin]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.begin
  (s : keygen.Setup) (seed : Array Std.U8 64#usize) (i : Std.Usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  if i >= s.row.n
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i1 ← keygen.KEYS
    let i2 ← i1 * i
    let i3 ← i + 1#usize
    let i4 ← keygen.KEYS
    let i5 ← i4 * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        s.keys { start := i2, «end» := i5 }
    let v ← keygen.enrol seed
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s2
    if b
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i6 ← ramp.Ramp.held s.ramp
      let r ← memory.space Std.U64 i6
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i7 ← ramp.Ramp.held s.ramp
        let r1 ← memory.space Std.Usize i7
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i8 := alloc.vec.Vec.len s.seeds
          let (held, dealers) ←
            keygen.KeyGen.begin_loop0 { start := 0#usize, «end» := i8 } 
              s.seeds i val val1
          let i9 := alloc.vec.Vec.len held
          let i10 ← 32#usize * i9
          let r2 ←
            memory.room core.clone.CloneU8 (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) i10 0#u8
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i11 ← keygen.Setup.first s i
            let r3 ← memory.space Std.U8 i11
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s3 ←
                lift (Array.to_slice
                  (Array.make 13#usize [
                    112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                    101#u8, 121#u8, 45#u8, 114#u8, 117#u8, 110#u8
                    ]))
              let s4 ← lift (Array.to_slice seed)
              let s5 ← lift (Array.to_slice s.did)
              let a ← keygen.number i
              let s6 ← lift (Array.to_slice a)
              let s7 ← lift (Array.to_slice fresh)
              let s8 ←
                lift (Array.to_slice (Array.make 4#usize [ s4, s5, s6, s7 ]))
              let x ← keygen.hash s3 s8
              let z1 ← keygen.secret 64#usize x
              let z2 ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                  seed
              let v2 :=
                alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U8) ×
                  (zeroize.Zeroizing (Array Std.U8 32#usize))) s.row.n
              let i12 ← keygen.PART
              let v3 := alloc.vec.Vec.with_capacity Std.U8 i12
              let z3 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
              let a1 := Array.repeat 64#usize 0#u8
              let z4 ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
              let a2 := Array.repeat 64#usize 0#u8
              let a3 := Array.repeat 64#usize 0#u8
              let a4 := Array.repeat 64#usize 0#u8
              let a5 := Array.repeat 32#usize 0#u8
              let coin1 ←
                keygen.KeyGen.draw 64#usize
                  {
                    s,
                    i,
                    round := 1#u8,
                    lasting := z2,
                    run := z1,
                    held,
                    dealers,
                    seeds := val2,
                    sent := v2,
                    own := a2,
                    listed := (alloc.vec.Vec.new Std.U8),
                    sid := a3,
                    salt := a4,
                    rho := a5,
                    part := z3,
                    sd := z4
                  } 0#u8 0#usize
              let s9 ←
                lift (Array.to_slice
                  (Array.make 14#usize [
                    112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                    101#u8, 121#u8, 45#u8, 99#u8, 111#u8, 105#u8, 110#u8
                    ]))
              let s10 ← lift (Array.to_slice s.did)
              let a6 ← keygen.number i
              let s11 ← lift (Array.to_slice a6)
              let a7 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) coin1
              let s12 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a7 ()
              let s13 ←
                lift (Array.to_slice (Array.make 3#usize [ s10, s11, s12 ]))
              let x1 ← keygen.hash s9 s13
              let a8 ← mldsa.keccak.Xof.digest64 x1
              let a9 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) a8
              let i13 := alloc.vec.Vec.len held
              let z5 ←
                keygen.KeyGen.begin_loop1 { start := 0#usize, «end» := i13 } i
                  s.row.t s.row.n s.row.f s.row.active s.row.dev1 s.row.dev2
                  s.row.b s.row.level s.row.chain s.ramp s.did s.keys 
                  s.seeds z2 z1 held dealers val2 v2 a9 (alloc.vec.Vec.new
                  Std.U8) a3 a4 a5 z3 z4
              let s14 ← lift (Array.to_slice a9)
              let out ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val3 s14
              let others ←
                keygen.KeyGen.others
                  {
                    s,
                    i,
                    round := 1#u8,
                    lasting := z2,
                    run := z1,
                    held,
                    dealers,
                    seeds := z5,
                    sent := v2,
                    own := a9,
                    listed := (alloc.vec.Vec.new Std.U8),
                    sid := a3,
                    salt := a4,
                    rho := a5,
                    part := z3,
                    sd := z4
                  }
              let i14 := alloc.vec.Vec.len others
              keygen.KeyGen.begin_loop2 { start := 0#usize, «end» := i14 } i
                out s.row.t s.row.n s.row.f s.row.active s.row.dev1 s.row.dev2
                s.row.b s.row.level s.row.chain s.ramp s.did s.keys s.seeds z2
                z1 held dealers z5 v2 a9 (alloc.vec.Vec.new Std.U8) a3 a4 a5 z3
                z4 others
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual

/-- [pingo::keygen::{pingo::keygen::KeyGen}::start]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.start
  (seed : Array Std.U8 64#usize) (served : Array Std.U8 64#usize)
  (i : Std.Usize) (description : Slice Std.U8) (fresh : Array Std.U8 64#usize)
  :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← keygen.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← keygen.Setup.serves val served
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keygen.Setup.deal val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        keygen.KeyGen.begin val2 seed i fresh
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [pingo::keygen::{pingo::keygen::KeyGen}::signed]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.signed
  (self : keygen.KeyGen) (kid : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 101#u8, 110#u8, 114#u8,
        111#u8, 108#u8, 45#u8, 105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8,
        116#u8, 121#u8
        ]))
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.lasting
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  let x ← keygen.hash s s2
  let identity ← keygen.secret 32#usize x
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      identity
  let v ← keygen.certifies kid self.i
  let s3 := alloc.vec.Vec.deref v
  let z ← keygen.KeyGen.draw_on 32#usize self 4#u8 kid
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let o ← ext.sign a1 keygen.CONTEXT s3 a2
  core.option.Option.ok_or o Abort.Own

/-- [pingo::keygen::image_of]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.image_of_loop.body
  (x : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out l
    let i ← params.L
    let i1 ← i + l
    let a1 ← Slice.index_usize x i1
    let a2 ← mldsa.ring.add_assign a a1
    let out1 := index_mut_back a2
    ok (cont (iter1, out1))

/-- [pingo::keygen::image_of]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.image_of_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => keygen.image_of_loop.body x iter1 out1)
    (iter, out)

/-- [pingo::keygen::image_of]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.image_of
  (rho : Array Std.U8 32#usize) (x : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.K
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let m ← mldsa.sample.expand_a mldsa.params.Set.MlDsa65 rho
  let i1 ← params.L
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U32 256#usize)) x { «end» := i1 }
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← mldsa.ring.Matrix.times m s s1
  let i2 ← params.K
  let out1 := deref_mut_back s2
  keygen.image_of_loop { start := 0#usize, «end» := i2 } x out1

/-- [pingo::keygen::{pingo::keygen::KeyGen}::unpadded]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.unpadded
  (self : keygen.KeyGen) (j : Std.Usize) (sd : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s ← keygen.sealing self.sid j sd
  let com := Array.repeat 64#usize 0#u8
  let i ← keygen.ENTRY
  let «at» ← i * j
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut com)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let com1 := to_slice_mut_back s3
  let i1 ← «at» + 64#usize
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.listed { start := «at», «end» := i1 }
  let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 com1 s4
  if b
  then ok (core.result.Result.Err Abort.Test)
  else
    let i2 ← «at» + 64#usize
    let i3 ← keygen.ENTRY
    let i4 ← «at» + i3
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.listed { start := i2, «end» := i4 }
    let part ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut part)
    let (_, s7) ← keygen.cover s2 s6
    let part1 := deref_mut_back s7
    ok (core.result.Result.Ok part1)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::lst]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.lst
  (self : keygen.KeyGen) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 108#u8, 105#u8, 115#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice self.sid)
  let s2 := alloc.vec.Vec.deref self.listed
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.digest64 x

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]: loop body 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.summed_loop0_loop0.body
  (steps : alloc.vec.Vec Std.U32) (step : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (phi : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phi)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) steps
        c
    let i1 ← mldsa.ring.mul i step
    let i2 ← c / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) phi i2
    let i3 ← c % 256#usize
    let a1 ← Array.update a i3 i1
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]: loop 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.summed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (steps : alloc.vec.Vec Std.U32)
  (step : Std.U32) (phi : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, phi1) => keygen.KeyGen.summed_loop0_loop0.body steps step
      iter1 phi1)
    (iter, phi)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]: loop body 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.summed_loop0_loop1.body
  (less : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) less l
    let a2 ← mldsa.ring.sub_assign a a1
    let t1 := index_mut_back a2
    ok (cont (iter1, t1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]: loop 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.summed_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (less : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.KeyGen.summed_loop0_loop1.body less iter1 t1)
    (iter, t)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.summed_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (r : ramp.Ramp) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i9 : Std.Usize) (i10 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (r1 : wire.Reader)
  (steps : alloc.vec.Vec Std.U32) (t : alloc.vec.Vec (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Reader ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U32 256#usize)))
    (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let r2 ← wire.Reader.done r1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i11 ← 1#u32 <<< ramp.GRID
      let step ← key.inverse i11
      let a5 := Array.repeat 256#usize 0#u32
      let i12 ← params.L
      let i13 ← params.K
      let i14 ← i12 + i13
      let phi ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU32) a5 i14
      let i15 ← ramp.SIZE
      let phi1 ←
        keygen.KeyGen.summed_loop0_loop0 { start := 0#usize, «end» := i15 }
          steps step phi
      let s := alloc.vec.Vec.deref phi1
      let less ← keygen.image_of a4 s
      let i16 ← params.K
      let t1 ←
        keygen.KeyGen.summed_loop0_loop1 { start := 0#usize, «end» := i16 } t
          less
      let lst ←
        keygen.KeyGen.lst
          {
            s :=
              {
                row :=
                  {
                    t := i,
                    n := i1,
                    f := i2,
                    active := i3,
                    dev1 := i4,
                    dev2 := i5,
                    b := i6,
                    level := i7,
                    chain := i8
                  },
                ramp := r,
                did := a,
                keys := v,
                seeds := v1
              },
            i := i9,
            round := i10,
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
          }
      let s1 := alloc.vec.Vec.deref steps
      let s2 := alloc.vec.Vec.deref t1
      let v6 ← key.record (Array.make 4#usize [ a, a2, lst, a3 ]) a4 s1 s2
      ok (done (core.result.Result.Ok v6))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r3)
  | some j =>
    let (r2, r3) ← wire.Reader.take r1 64#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r4 ←
        keygen.KeyGen.unpadded
          {
            s :=
              {
                row :=
                  {
                    t := i,
                    n := i1,
                    f := i2,
                    active := i3,
                    dev1 := i4,
                    dev2 := i5,
                    b := i6,
                    level := i7,
                    chain := i8
                  },
                ramp := r,
                did := a,
                keys := v,
                seeds := v1
              },
            i := i9,
            round := i10,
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
          } j val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i11 ← key.FRACTION
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) val1 { «end» := i11 }
        let i12 ← ramp.SIZE
        let r5 ← wire.unpack s ramp.GRID i12
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut steps)
          let s2 := alloc.vec.Vec.deref val2
          let s3 ← keygen.add_steps s1 s2
          let i13 ← key.FRACTION
          let i14 ← key.IMAGE
          let i15 ← i13 + i14
          let i16 ← key.FRACTION
          let s4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) val1 { start := i16, «end» := i15 }
          let r6 ← key.image s4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut t)
            let s6 := alloc.vec.Vec.deref val3
            let s7 ← keygen.add_rows s5 s6
            let t1 := deref_mut_back1 s7
            let steps1 := deref_mut_back s3
            ok (cont (iter1, r3, steps1, t1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (done r7)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (done r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (done r5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r4)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.summed_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (r : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i9 : Std.Usize) (i10 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (r1 : wire.Reader)
  (steps : alloc.vec.Vec Std.U32) (t : alloc.vec.Vec (Array Std.U32 256#usize))
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, r2, steps1, t1) => keygen.KeyGen.summed_loop0.body i i1 i2 i3
      i4 i5 i6 i7 i8 r a v v1 i9 i10 z z1 v2 v3 z2 v4 a1 v5 a2 a3 a4 z3 z4
      iter1 r2 steps1 t1)
    (iter, r1, steps, t)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::summed]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.summed
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← wire.Reader.new msg
  let i ← ramp.SIZE
  let steps ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let a := Array.repeat 256#usize 0#u32
  let i1 ← params.K
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i1
  keygen.KeyGen.summed_loop0 { start := 0#usize, «end» := self.s.row.n }
    self.s.row.t self.s.row.n self.s.row.f self.s.row.active self.s.row.dev1
    self.s.row.dev2 self.s.row.b self.s.row.level self.s.row.chain self.s.ramp
    self.s.did self.s.keys self.s.seeds self.i self.round self.lasting 
    self.run self.held self.dealers self.seeds self.sent self.own self.listed
    self.sid self.salt self.rho self.part self.sd r steps t

/-- [pingo::keygen::{pingo::keygen::KeyGen}::certify]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.certify
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)
    × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← keygen.KeyGen.summed self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let r1 ← key.Group.read self.s.row self.s.did s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keygen.KeyGen.signed self val1.kid
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (val1.kid, val, val2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
          Std.U8)) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame Abort) residual

/-- [pingo::keygen::{pingo::keygen::KeyGen}::entries]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.entries
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.KeyGen)
  := do
  let r ← wire.Reader.new msg
  let i ← keygen.ENTRY
  let i1 ← i * self.s.row.n
  let (r1, r2) ← wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← memory.copy val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ← wire.Reader.done r2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i2 ← keygen.ENTRY
        let «at» ← i2 * self.i
        let i3 ← «at» + 64#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) val1 { start := «at», «end» := i3 }
        let b ←
          Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s self.own
        if b
        then
          let i4 ← «at» + 64#usize
          let i5 ← keygen.ENTRY
          let i6 ← «at» + i5
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) val1 { start := i4, «end» := i6 }
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) self.part
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) v ()
          let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
          if b1
          then ok (core.result.Result.Ok (), { self with listed := val1 })
          else
            ok (core.result.Result.Err Abort.Refused,
              { self with listed := val1 })
        else
          ok (core.result.Result.Err Abort.Refused,
            { self with listed := val1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r5, { self with listed := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r4, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::open]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.open
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let (r, self1) ← keygen.KeyGen.entries self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self1.sd
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]: loop body 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.check_loop0_loop0_loop0.body
  (out : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carried)
  | some c =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) carried
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v c
    let i1 ← c / 256#usize
    let i2 ← c % 256#usize
    let a ← Slice.index_usize out i1
    let i3 ← Array.index_usize a i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_add i i4)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) carried
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 c
    let v2 := index_mut_back i5
    let carried1 := deref_mut_back v2
    ok (cont (iter1, carried1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]: loop 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.check_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, carried1) => keygen.KeyGen.check_loop0_loop0_loop0.body out
      iter1 carried1)
    (iter, carried)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]: loop body 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.check_loop0_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (pieces : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rests : ramp.rests.Rests)
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ramp.rests.Rests ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) (ramp.rests.Rests ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rests, carried))
  | some m =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        pieces
    let i1 ← params.L
    let i2 ← params.K
    let i3 ← i1 + i2
    let i4 ← m - «from»
    let i5 ← i3 * i4
    let i6 ← params.L
    let i7 ← params.K
    let i8 ← i6 + i7
    let i9 ← m - «from»
    let i10 ← i9 + 1#usize
    let i11 ← i8 * i10
    let out ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) v1 { start := i5, «end» := i11 }
    let rests1 ← ramp.rests.Rests.put rests m out
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v m
    if i12 = i
    then
      let i13 ← ramp.SIZE
      let carried1 ←
        keygen.KeyGen.check_loop0_loop0_loop0
          { start := 0#usize, «end» := i13 } carried out
      ok (cont (iter1, rests1, carried1))
    else ok (cont (iter1, rests1, carried))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]: loop 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.check_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (rests : ramp.rests.Rests)
  (pieces : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) («from» : Std.Usize) :
  Result (ramp.rests.Rests × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  loop
    (fun (iter1, rests1, carried1) => keygen.KeyGen.check_loop0_loop0.body i v
      pieces «from» iter1 rests1 carried1)
    (iter, rests, carried)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.check_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (ramp1 : ramp.Ramp)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (good : Bool) (rests : ramp.rests.Rests)
  (pieces : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (lanes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × Bool × ramp.rests.Rests × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I32 256#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U8 136#usize))) × (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) (Bool ×
    ramp.rests.Rests × (zeroize.Zeroizing (alloc.vec.Vec Std.I64))))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (good, rests, carried))
  | some «from» =>
    let i1 := alloc.vec.Vec.len v
    let i2 ← «from» + keygen.BLOCK
    let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i3 ← 32#usize * «from»
    let i4 ← 32#usize * «to»
    let seeds1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := i3, «end» := i4 }
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v { start := «from», «end» := «to» }
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        pieces
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let (b, lanes1, s2) ← ramp.Ramp.pieces ramp1 a a1 s seeds1 lanes s1
    let v4 := deref_mut_back1 s2
    let pieces1 := deref_mut_back v4
    let (rests1, carried1) ←
      keygen.KeyGen.check_loop0_loop0 { start := «from», «end» := «to» } i v1
        rests pieces1 carried «from»
    ok (cont (iter1, good && b, rests1, pieces1, lanes1, carried1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.check_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (ramp1 : ramp.Ramp) (good : Bool)
  (rests : ramp.rests.Rests)
  (pieces : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (lanes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (carried : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (Bool × ramp.rests.Rests × (zeroize.Zeroizing (alloc.vec.Vec
    Std.I64)))
  := do
  loop
    (fun (iter1, good1, rests1, pieces1, lanes1, carried1) =>
      keygen.KeyGen.check_loop0.body i v v1 z a a1 ramp1 iter1 good1 rests1
      pieces1 lanes1 carried1)
    (iter, good, rests, pieces, lanes, carried)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::check]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.check
  (self : keygen.KeyGen) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) Abort)
  := do
  let s := alloc.vec.Vec.deref self.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let s1 := alloc.vec.Vec.deref v
  let r ←
    key.noises self.s.ramp (Array.make 2#usize [ self.sid, self.salt ]) 
      self.i s s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (noises, good) := val
    let s2 := alloc.vec.Vec.deref self.held
    let r1 ← ramp.rests.Rests.new self.s.ramp self.i s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← params.L
      let i1 ← params.K
      let i2 ← i + i1
      let i3 ← i2 * keygen.BLOCK
      let a := Array.repeat 256#usize 0#i32
      let r2 ←
        memory.room (core.clone.CloneArray 256#usize core.clone.CloneI32)
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes)) i3 a
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← ramp.Ramp.lanes self.s.ramp
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i4 ← ramp.SIZE
          let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i4
          let carried ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v1
          let i5 := alloc.vec.Vec.len self.held
          let iter ←
            core.iter.traits.iterator.Iterator.step_by.trait_default
              (core.iter.traits.iterator.IteratorRange
              core.iter.range.StepUsize) { start := 0#usize, «end» := i5 }
              keygen.BLOCK
          let (good1, rests, carried1) ←
            keygen.KeyGen.check_loop0 iter self.i self.held self.dealers
              self.seeds self.sid self.salt self.s.ramp good val1 val2 val3
              carried
          if good1
          then
            let d ← params.derive self.s.row
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Pair.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                256#usize (zeroize.Zeroize.Blanket
                I32.Insts.ZeroizeDefaultIsZeroes))))) noises
            let r4 ← ramp.rests.Rests.check rests d v2
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              if val4
              then ok (core.result.Result.Ok carried1)
              else ok (core.result.Result.Err Abort.Own)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
                (core.convert.FromSame Abort) residual
          else ok (core.result.Result.Err Abort.Own)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (core.convert.FromSame Abort)
      residual

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.contribute_loop0.body
  (carried : Slice Std.I64) (step : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (lifted : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fraction, lifted))
  | some c =>
    let i ← Slice.index_usize carried c
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let i1 ← lift (IScalar.hcast .U32 i)
    let i2 ← Slice.index_usize carried c
    let i3 ← mldsa.ring.reduce_signed i2
    let i4 ← mldsa.ring.mul i3 step
    let (v1, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        lifted
    let i5 ← c / 256#usize
    let (a, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v1 i5
    let i6 ← c % 256#usize
    let a1 ← Array.update a i6 i4
    let v2 := index_mut_back i1
    let fraction1 := deref_mut_back v2
    let v3 := index_mut_back1 a1
    let z := deref_mut_back1 v3
    ok (cont (iter1, fraction1, z))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.contribute_loop0
  (iter : core.ops.range.Range Std.Usize) (carried : Slice Std.I64)
  (step : Std.U32) (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (lifted : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, fraction1, lifted1) => keygen.KeyGen.contribute_loop0.body
      carried step iter1 fraction1 lifted1)
    (iter, fraction, lifted)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop body 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.contribute_loop1_loop0.body
  (i : Std.Usize) (j : Std.Usize)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (mask : mldsa.keccak.Stream) (c : Std.Usize) :
  Result (ControlFlow ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize))) × mldsa.keccak.Stream × Std.Usize) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let i1 ← params.K
  let i2 ← 256#usize * i1
  if c < i2
  then
    let (i3, mask1) ← mldsa.keccak.Stream.byte mask
    let i4 ← lift (UScalar.cast .U32 i3)
    let (i5, mask2) ← mldsa.keccak.Stream.byte mask1
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let low ← lift (i4 ||| i7)
    let (i8, mask3) ← mldsa.keccak.Stream.byte mask2
    let i9 ← lift (UScalar.cast .U32 i8)
    let i10 ← lift (i9 &&& 127#u32)
    let i11 ← i10 <<< 16#i32
    let x ← lift (low ||| i11)
    let b ← ct.open core.core.marker.CopyBool (x < mldsa.ring.Q)
    if b
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) image
      let i12 ← c / 256#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) v i12
      let i13 ← c % 256#usize
      let y ← Array.index_usize a i13
      let i14 ← if j > i
                then mldsa.ring.add y x
                else mldsa.ring.sub y x
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) image
      let i15 ← c / 256#usize
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) v1 i15
      let i16 ← c % 256#usize
      let a2 ← Array.update a1 i16 i14
      let c1 ← c + 1#usize
      let v2 := index_mut_back a2
      let z := deref_mut_back v2
      ok (cont (z, mask3, c1))
    else ok (cont (image, mask3, c))
  else ok (done image)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop 2:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.contribute_loop1_loop0
  (i : Std.Usize)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (j : Std.Usize) (mask : mldsa.keccak.Stream) (c : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (image1, mask1, c1) => keygen.KeyGen.contribute_loop1_loop0.body i j
      image1 mask1 c1)
    (image, mask, c)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop body 3:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.contribute_loop1_loop1.body
  (i : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (mask : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fraction)
  | some c =>
    let (i1, mask1) ← mldsa.keccak.Stream.byte mask
    let i2 ← lift (UScalar.cast .U32 i1)
    let (i3, mask2) ← mldsa.keccak.Stream.byte mask1
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i4 <<< 8#i32
    let x ← lift (i2 ||| i5)
    let i6 ←
      if j > i
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) fraction
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            c
        ok (core.num.U32.wrapping_add i7 x)
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) fraction
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            c
        ok (core.num.U32.wrapping_sub i7 x)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let v1 := index_mut_back i6
    let fraction1 := deref_mut_back v1
    ok (cont (iter1, fraction1, mask2))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop 3:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.contribute_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (j : Std.Usize)
  (mask : mldsa.keccak.Stream) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, fraction1, mask1) => keygen.KeyGen.contribute_loop1_loop1.body
      i j iter1 fraction1 mask1)
    (iter, fraction, mask)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop body 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.contribute_loop1.body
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
  (others : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fraction, image))
  | some a4 =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others a4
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
    let i3 ← 1#u64 <<< i
    let i4 ← 1#u64 <<< j
    let i5 ← lift (i3 ||| i4)
    let pair ← lift (core.num.U64.to_le_bytes i5)
    let s1 ←
      lift (Array.to_slice
        (Array.make 14#usize [
          112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
          121#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8
          ]))
    let s2 ← lift (Array.to_slice a2)
    let s3 ← lift (Array.to_slice pair)
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
    let s5 ← lift (Array.to_slice (Array.make 3#usize [ s2, s3, s4 ]))
    let x ← keygen.hash s1 s5
    let mask ← mldsa.keccak.Xof.finish x
    let image1 ← keygen.KeyGen.contribute_loop1_loop0 i image j mask 0#usize
    let s6 ←
      lift (Array.to_slice
        (Array.make 18#usize [
          112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
          121#u8, 45#u8, 102#u8, 114#u8, 97#u8, 99#u8, 116#u8, 105#u8, 111#u8,
          110#u8
          ]))
    let s7 ← lift (Array.to_slice a2)
    let s8 ← lift (Array.to_slice pair)
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let s9 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a6 ()
    let s10 ← lift (Array.to_slice (Array.make 3#usize [ s7, s8, s9 ]))
    let x1 ← keygen.hash s6 s10
    let mask1 ← mldsa.keccak.Xof.finish x1
    let i6 ← ramp.SIZE
    let fraction1 ←
      keygen.KeyGen.contribute_loop1_loop1 { start := 0#usize, «end» := i6 } i
        fraction j mask1
    ok (cont (iter1, fraction1, image1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop 1:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.contribute_loop1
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
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (others : alloc.vec.Vec Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, fraction1, image1) => keygen.KeyGen.contribute_loop1.body s i
      i1 z z1 v v1 z2 v2 a v3 a1 a2 a3 z3 z4 others iter1 fraction1 image1)
    (iter, fraction, image)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop body 4:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.contribute_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fraction)
  | some c =>
    let i ← 1#u32 <<< ramp.GRID
    let i1 ← i - 1#u32
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) fraction
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        c
    let i3 ← lift (i2 &&& i1)
    let v1 := index_mut_back i3
    let fraction1 := deref_mut_back v1
    ok (cont (iter1, fraction1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop 4:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.contribute_loop2
  (iter : core.ops.range.Range Std.Usize)
  (fraction : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, fraction1) => keygen.KeyGen.contribute_loop2.body iter1
      fraction1)
    (iter, fraction)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop body 5:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.contribute_loop3.body
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        image
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v j
    let s ← lift (Array.to_slice a)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let v2 ← wire.pack s 23#u32 v1
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]: loop 5:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.contribute_loop3
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1) => keygen.KeyGen.contribute_loop3.body image iter1 z1)
    (iter, z)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::contribute]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.contribute
  (self : keygen.KeyGen) (carried : Slice Std.I64) : Result keygen.KeyGen := do
  let i ← 1#u32 <<< ramp.GRID
  let step ← key.inverse i
  let i1 ← ramp.SIZE
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let fraction ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 256#usize 0#u32
  let i2 ← params.L
  let i3 ← params.K
  let i4 ← i2 + i3
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i4
  let lifted ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i5 ← ramp.SIZE
  let (fraction1, lifted1) ←
    keygen.KeyGen.contribute_loop0 { start := 0#usize, «end» := i5 } carried
      step fraction lifted
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) lifted1
  let s := alloc.vec.Vec.deref v2
  let v3 ← keygen.image_of self.rho s
  let image ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v3
  let others ← keygen.KeyGen.others self
  let i6 := alloc.vec.Vec.len others
  let (fraction2, image1) ←
    keygen.KeyGen.contribute_loop1 { start := 0#usize, «end» := i6 } 
      self.s self.i self.round self.lasting self.run self.held self.dealers
      self.seeds self.sent self.own self.listed self.sid self.salt self.rho
      self.part self.sd fraction1 image others
  let i7 ← ramp.SIZE
  let fraction3 ←
    keygen.KeyGen.contribute_loop2 { start := 0#usize, «end» := i7 } fraction2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) fraction3
  let s1 := alloc.vec.Vec.deref v4
  let (v5, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.part
  let v6 ← wire.pack s1 ramp.GRID v5
  let i8 ← params.K
  let z := deref_mut_back v6
  let z1 ←
    keygen.KeyGen.contribute_loop3 { start := 0#usize, «end» := i8 } z image1
  ok { self with part := z1 }

/-- [pingo::keygen::{pingo::keygen::KeyGen}::bind]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.bind
  (self : keygen.KeyGen) (carried : Slice Std.I64) :
  Result ((alloc.vec.Vec Std.U8) × keygen.KeyGen)
  := do
  let self1 ← keygen.KeyGen.contribute self carried
  let i ← 1#u64 <<< self1.i
  let s := alloc.vec.Vec.deref self1.held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self1.seeds
  let s1 := alloc.vec.Vec.deref v
  let root ← key.root self1.sid i s s1
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) root
  let z ← keygen.KeyGen.draw_on 64#usize self1 3#u8 a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s3 ← keygen.sealing self1.sid self1.i s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut self1.own)
  let (s5, s6) ← mldsa.keccak.Stream.squeeze s3 s4
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self1.part
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s8) ← keygen.cover s5 s7
  let a2 := to_slice_mut_back s6
  let a3 ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a2
  let v2 := deref_mut_back1 s8
  let z1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s9 := alloc.vec.Vec.deref v3
  ct.open_slice core.marker.CopyU8 s9
  let s10 ← lift (Array.to_slice a3)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s10
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s11 := alloc.vec.Vec.deref v4
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s11
  ok (out1, { self1 with own := a3, part := z1, sd := z })

/-- [pingo::keygen::{pingo::keygen::KeyGen}::same_of]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.same_of
  (self : keygen.KeyGen) («from» : Std.Usize) («to» : Std.Usize)
  (j : Std.Usize)
  (link : ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
  32#usize)))) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 115#u8, 97#u8, 109#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (v, z) := link
  let s2 := alloc.vec.Vec.deref v
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let x ← keygen.KeyGen.keyed s self.sid «from» «to» s1 s2 a
  let z1 ← keygen.KeyGen.pair_root self j
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  mldsa.keccak.Xof.with x s3

/-- [pingo::keygen::{pingo::keygen::KeyGen}::agreed]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.agreed_loop.body
  (self : keygen.KeyGen) (others : Slice Std.Usize) (sames : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some a =>
    let i ← Slice.index_usize others a
    let i1 ← Slice.index_usize others a
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
        self.sent a
    let x ← keygen.KeyGen.same_of self i self.i i1 p
    let z ← keygen.secret 32#usize x
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let i2 ← 32#usize * a
    let i3 ← 32#usize * a
    let i4 ← i3 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sames { start := i2, «end» := i4 }
    let b ← keygen.same s s1
    if b
    then ok (cont iter1)
    else ok (done false)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::agreed]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.agreed_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (others : Slice Std.Usize) (sames : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => keygen.KeyGen.agreed_loop.body self others sames iter1)
    iter

/-- [pingo::keygen::{pingo::keygen::KeyGen}::agreed]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.agreed
  (self : keygen.KeyGen) (others : Slice Std.Usize) (sames : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len others
  keygen.KeyGen.agreed_loop { start := 0#usize, «end» := i } self others sames

/-- [pingo::keygen::{pingo::keygen::KeyGen}::coin_of]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.coin_of
  (self : keygen.KeyGen) (j : Std.Usize) (coin1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8, 121#u8,
        45#u8, 99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice self.s.did)
  let a ← keygen.number j
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, coin1 ]))
  let x ← keygen.hash s s3
  mldsa.keccak.Xof.digest64 x

/-- [pingo::keygen::{pingo::keygen::KeyGen}::opened]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.opened_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize)
  (r : ramp.Ramp) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i9 : Std.Usize) (i10 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (coins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i11 ← 64#usize * j
    let i12 ← 64#usize * j
    let i13 ← i12 + 64#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) coins { start := i11, «end» := i13 }
    let a5 ←
      keygen.KeyGen.coin_of
        {
          s :=
            {
              row :=
                {
                  t := i,
                  n := i1,
                  f := i2,
                  active := i3,
                  dev1 := i4,
                  dev2 := i5,
                  b := i6,
                  level := i7,
                  chain := i8
                },
              ramp := r,
              did := a,
              keys := v,
              seeds := v1
            },
          i := i9,
          round := i10,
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
        } j s
    let i14 ← 64#usize * j
    let i15 ← 64#usize * j
    let i16 ← i15 + 64#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v5 { start := i14, «end» := i16 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 a5 s1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::opened]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.opened_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (r : ramp.Ramp)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Std.U64 × Std.Usize)) (i9 : Std.Usize) (i10 : Std.U8)
  (z : zeroize.Zeroizing (Array Std.U8 64#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Std.U64)
  (v3 : alloc.vec.Vec Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) (a1 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 32#usize) (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z4 : zeroize.Zeroizing (Array Std.U8 64#usize)) (coins : Slice Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => keygen.KeyGen.opened_loop.body i i1 i2 i3 i4 i5 i6 i7 i8 r a
      v v1 i9 i10 z z1 v2 v3 z2 v4 a1 v5 a2 a3 a4 z3 z4 coins iter1)
    iter

/-- [pingo::keygen::{pingo::keygen::KeyGen}::opened]:
    Source: 'glaze/shared/src/keygen.rs' -/
@[reducible]
def _root_.pingo.keygen.KeyGen.opened
  (self : keygen.KeyGen) (coins : Slice Std.U8) : Result Bool := do
  keygen.KeyGen.opened_loop { start := 0#usize, «end» := self.s.row.n }
    self.s.row.t self.s.row.n self.s.row.f self.s.row.active self.s.row.dev1
    self.s.row.dev2 self.s.row.b self.s.row.level self.s.row.chain self.s.ramp
    self.s.did self.s.keys self.s.seeds self.i self.round self.lasting 
    self.run self.held self.dealers self.seeds self.sent self.own self.listed
    self.sid self.salt self.rho self.part self.sd coins

/-- [pingo::keygen::{pingo::keygen::KeyGen}::toss]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.toss
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.KeyGen)
  := do
  let r ← wire.Reader.new msg
  let others ← keygen.KeyGen.others self
  let i ← 64#usize * self.s.row.n
  let (r1, r2) ← wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := alloc.vec.Vec.len others
    let i2 ← 32#usize * i1
    let (r3, r4) ← wire.Reader.take r2 i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ← keygen.KeyGen.opened self val
        if b
        then
          let s := alloc.vec.Vec.deref others
          let b1 ← keygen.KeyGen.agreed self s val1
          if b1
          then
            let s1 ←
              lift (Array.to_slice
                (Array.make 14#usize [
                  112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                  101#u8, 121#u8, 45#u8, 116#u8, 111#u8, 115#u8, 115#u8
                  ]))
            let s2 ← lift (Array.to_slice self.sid)
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ s2, val ]))
            let x ← keygen.hash s1 s3
            let toss ← mldsa.keccak.Xof.finish x
            let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut self.rho)
            let (toss1, s5) ← mldsa.keccak.Stream.squeeze toss s4
            let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut self.salt)
            let (_, s7) ← mldsa.keccak.Stream.squeeze toss1 s6
            let a := to_slice_mut_back1 s7
            let a1 := to_slice_mut_back s5
            ok (core.result.Result.Ok (), { self with salt := a, rho := a1 })
          else ok (core.result.Result.Err Abort.Test, self)
        else ok (core.result.Result.Err Abort.Test, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r6, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r5, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::commit]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.commit
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let (r, self1) ← keygen.KeyGen.toss self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← keygen.KeyGen.check self1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) val
      let s := alloc.vec.Vec.deref v
      let (v1, self2) ← keygen.KeyGen.bind self1 s
      ok (core.result.Result.Ok v1, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::unseal]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.unseal
  (self : keygen.KeyGen) (r : wire.Reader) (j : Std.Usize)
  (kem : Array Std.U8 64#usize) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) Abort) × keygen.KeyGen × wire.Reader)
  := do
  let (r1, r2) ← wire.Reader.take r ext.KEM
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let ct1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i ← keygen.Setup.parcel self.s j self.i
    let i1 ← i - ext.KEM
    let i2 ← i1 - 32#usize
    let (r3, r4) ← wire.Reader.take r2 i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← memory.copy val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i3 ← 64#usize * j
        let i4 ← 64#usize * j
        let i5 ← i4 + 64#usize
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) self.listed { start := i3, «end» := i5 }
        let cm ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let s1 := alloc.vec.Vec.deref ct1
        let o ← ext.decaps kem s1
        let r6 ← core.option.Option.ok_or o Abort.Malformed
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s2 ←
            lift (Array.to_slice
              (Array.make 13#usize [
                112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
                121#u8, 45#u8, 116#u8, 97#u8, 103#u8
                ]))
          let s3 := alloc.vec.Vec.deref cm
          let s4 := alloc.vec.Vec.deref ct1
          let a ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) val3
          let x ← keygen.KeyGen.keyed s2 self.s.did j self.i s3 s4 a
          let s5 := alloc.vec.Vec.deref val2
          let tag ← mldsa.keccak.Xof.with x s5
          let z ← keygen.secret 32#usize tag
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s6 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
          let (r7, r8) ← wire.Reader.take r4 32#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let b ← keygen.same s6 val4
            if b
            then
              let s7 ←
                lift (Array.to_slice
                  (Array.make 13#usize [
                    112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8,
                    101#u8, 121#u8, 45#u8, 112#u8, 97#u8, 100#u8
                    ]))
              let s8 := alloc.vec.Vec.deref cm
              let s9 := alloc.vec.Vec.deref ct1
              let a2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) val3
              let x1 ← keygen.KeyGen.keyed s7 self.s.did j self.i s8 s9 a2
              let pad ← mldsa.keccak.Xof.finish x1
              let s10 := alloc.vec.Vec.deref self.dealers
              let s11 := alloc.vec.Vec.deref val2
              let (v, deref_mut_back) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
              let (s12, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
              let (_, s13) ← keygen.unpad s10 j s11 pad s12
              let v1 := deref_mut_back1 s13
              let z1 := deref_mut_back v1
              ok (core.result.Result.Ok (ct1, val3), { self with seeds := z1 },
                r8)
            else ok (core.result.Result.Err Abort.Test, self, r8)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r9 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
                32#usize))) (core.convert.FromSame Abort) residual
            ok (r9, self, r8)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
              32#usize))) (core.convert.FromSame Abort) residual
          ok (r7, self, r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
            32#usize))) (core.convert.FromSame Abort) residual
        ok (r6, self, r4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
          32#usize))) (core.convert.FromSame Abort) residual
      ok (r5, self, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize)))
        (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::unseal_all]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.unseal_all_loop.body
  (others : Slice Std.Usize) (kem : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (r : wire.Reader)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.KeyGen ×
    wire.Reader × (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))))) ((core.result.Result (alloc.vec.Vec
    ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
    Abort) × keygen.KeyGen × wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok got, self, r))
  | some a =>
    let i ← Slice.index_usize others a
    let (r1, self1, r2) ← keygen.KeyGen.unseal self r i kem
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let got1 ← alloc.vec.Vec.push got val
      ok (cont (iter1, self1, r2, got1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
          Std.U8 32#usize)))) (core.convert.FromSame Abort) residual
      ok (done (r3, self1, r2))

/-- [pingo::keygen::{pingo::keygen::KeyGen}::unseal_all]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.unseal_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.KeyGen)
  (r : wire.Reader) (others : Slice Std.Usize) (kem : Array Std.U8 64#usize)
  (got : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array
  Std.U8 32#usize)))) :
  Result ((core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) Abort) × keygen.KeyGen ×
    wire.Reader)
  := do
  loop
    (fun (iter1, self1, r1, got1) => keygen.KeyGen.unseal_all_loop.body others
      kem iter1 self1 r1 got1)
    (iter, self, r, got)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::unseal_all]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.unseal_all
  (self : keygen.KeyGen) (r : wire.Reader) (others : Slice Std.Usize)
  (kem : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec ((alloc.vec.Vec Std.U8) ×
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) Abort) × keygen.KeyGen ×
    wire.Reader)
  := do
  let i := Slice.len others
  let got :=
    alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing
      (Array Std.U8 32#usize))) i
  let i1 := Slice.len others
  keygen.KeyGen.unseal_all_loop { start := 0#usize, «end» := i1 } self r others
    kem got

/-- [pingo::keygen::{pingo::keygen::KeyGen}::list]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.list
  (self : keygen.KeyGen) (r : wire.Reader) :
  Result ((core.result.Result Unit Abort) × keygen.KeyGen × wire.Reader)
  := do
  let i ← 64#usize * self.s.row.n
  let (r1, r2) ← wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
    let i1 ← 64#usize * self.i
    let i2 ← 64#usize * self.i
    let i3 ← i2 + 64#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i3 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s self.own
    if b
    then ok (core.result.Result.Ok (), { self with listed := v }, r2)
    else
      ok (core.result.Result.Err Abort.Refused, { self with listed := v }, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self, r2)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::compare]: loop body 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop_body]
def _root_.pingo.keygen.KeyGen.compare_loop.body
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

/-- [pingo::keygen::{pingo::keygen::KeyGen}::compare]: loop 0:
    Source: 'glaze/shared/src/keygen.rs' -/
@[rust_loop]
def _root_.pingo.keygen.KeyGen.compare_loop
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
    (fun (iter1, out1) => keygen.KeyGen.compare_loop.body r r1 a v v1 i i1 z z1
      v2 v3 z2 v4 a1 v5 a2 a3 a4 z3 z4 i2 others got iter1 out1)
    (iter, out)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::compare]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.compare
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let r ← wire.Reader.new msg
  let others ← keygen.KeyGen.others self
  let (r1, self1, r2) ← keygen.KeyGen.list self r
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
        U8.Insts.ZeroizeDefaultIsZeroes)) self1.lasting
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
    let (r3, self2, r4) ← keygen.KeyGen.unseal_all self1 r2 s3 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r5 ← wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 ←
          lift (Array.to_slice
            (Array.make 14#usize [
              112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 107#u8, 101#u8,
              121#u8, 45#u8, 118#u8, 105#u8, 101#u8, 119#u8
              ]))
        let s5 ← lift (Array.to_slice self2.s.did)
        let s6 := alloc.vec.Vec.deref self2.listed
        let s7 ← lift (Array.to_slice (Array.make 2#usize [ s5, s6 ]))
        let x1 ← keygen.hash s4 s7
        let a2 ← mldsa.keccak.Xof.digest64 x1
        let z ←
          keygen.KeyGen.draw 64#usize { self2 with sid := a2 } 0#u8 0#usize
        let a3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s8 ← lift (Array.to_slice a3)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
        let i := alloc.vec.Vec.len others
        let out1 ←
          keygen.KeyGen.compare_loop { start := 0#usize, «end» := i }
            self2.s.row self2.s.ramp self2.s.did self2.s.keys self2.s.seeds
            self2.i self2.round self2.lasting self2.run self2.held
            self2.dealers self2.seeds self2.sent self2.own self2.listed a2
            self2.salt self2.rho self2.part self2.sd self.i others val out
        ok (core.result.Result.Ok out1, { self2 with sid := a2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r6, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r5, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r3, self1)

/-- [pingo::keygen::{pingo::keygen::KeyGen}::reply]:
    Source: 'glaze/shared/src/keygen.rs' -/
def _root_.pingo.keygen.KeyGen.reply
  (self : keygen.KeyGen) (msg : Slice Std.U8) :
  Result (core.result.Result keygen.Next Abort)
  := do
  match self.round with
  | 1#uscalar =>
    let (r, self1) ← keygen.KeyGen.compare self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i }
        val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame Abort) residual
  | 2#uscalar =>
    let (r, self1) ← keygen.KeyGen.commit self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i }
        val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame Abort) residual
  | 3#uscalar =>
    let (r, self1) ← keygen.KeyGen.open self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← self1.round + 1#u8
      ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i }
        val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame Abort) residual
  | _ =>
    let r ← keygen.KeyGen.certify self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (kid, record, sig) := val
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let s := alloc.vec.Vec.deref v
      let tag ← keygen.tag kid self.i s
      let i ← keygen.RECORD
      let i1 ← 2#usize + i
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
      let i2 := alloc.vec.Vec.len v1
      let i3 ← i1 + i2
      let i4 ← i3 + 32#usize
      let r1 ← memory.space Std.U8 i4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let stored ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
        let (v2, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored
        let a ← keygen.number self.i
        let s1 ← lift (Array.to_slice a)
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
        let stored1 := deref_mut_back v3
        let (v4, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored1
        let s2 := alloc.vec.Vec.deref record
        let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s2
        let stored2 := deref_mut_back1 v5
        let (v6, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored2
        let v7 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
        let s3 := alloc.vec.Vec.deref v7
        let v8 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s3
        let stored3 := deref_mut_back2 v8
        let (v9, deref_mut_back3) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) stored3
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) tag
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s4
        let stored4 := deref_mut_back3 v10
        ok (core.result.Result.Ok (keygen.Next.Certify record stored4 sig))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.Next (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame Abort) residual

end pingo
