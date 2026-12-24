-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Card
import Rust.Freshet.Funs.CoreSrcSliceCmp
import Rust.Freshet.Funs.Label
import Rust.Freshet.Funs.Lock
import Rust.Freshet.Funs.Members
import Rust.Freshet.Funs.Setting
import Rust.Freshet.Funs.Table
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::notarization::{freshet::notarization::Opened}::challenge]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Opened.challenge
  (self : notarization.Opened) (table1 : table.Table) :
  Result (core.result.Result notarization.Challenge Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.tab
      table1.tab
  if b
  then ok (core.result.Result.Err Abort.Table)
  else
    if self.n != table1.setting.n
    then ok (core.result.Result.Err Abort.Table)
    else
      let s := alloc.vec.Vec.deref self.message
      let r ← table.Terms.view_of table1.terms s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← table.Table.place table1 val
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let entry ← table.Table.entry table1 val1
          let i ← val1 / table1.terms.span
          let «at» ← nilas.suite.PK_LEN * i
          let i1 ← «at» + nilas.suite.PK_LEN
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) table1.terms.keys { start := «at», «end» := i1 }
          let a ← nilas.challenge.key_hash s1
          let s2 ← lift (Array.to_slice a)
          let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
          let a1 := Array.repeat 2#usize 0#u8
          let s3 ← lift (Array.to_slice a1)
          let input1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s3
          let s4 ← lift (Array.to_slice self.salt)
          let s5 := alloc.vec.Vec.deref self.message
          let v ← card.salted s4 s5
          let s6 := alloc.vec.Vec.deref v
          let input2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s6
          let s7 := alloc.vec.Vec.deref input2
          let a2 ← nilas.hash.h s7
          let s8 ← lift (Array.to_slice a2)
          let mu ← nilas.commit.digest_from s8 0#usize
          let s9 ← lift (Array.to_slice mu)
          let input3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
          let s10 ← lift (Array.to_slice entry.w1)
          let input4 ← nilas.vector.put_polys input3 s10 nilas.suite.K 4#u32
          let s11 := alloc.vec.Vec.deref input4
          let a3 ← nilas.hash.h s11
          let s12 ← lift (Array.to_slice a3)
          let c_tilde ← nilas.commit.digest_from s12 0#usize
          let s13 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c_tilde
              { «end» := 48#usize }
          let a4 ← nilas.hash.h s13
          let a5 ← nilas.challenge.ball a4
          ok (core.result.Result.Ok
            { place := val1, entry, mu, c_tilde, c := a5 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            notarization.Challenge (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          notarization.Challenge (core.convert.FromSame Abort) residual

/-- [freshet::holding::HEAD]
    Source: 'freshet/src/holding.rs' -/
@[global_simps, irreducible]
def _root_.freshet.holding.HEAD : Result Std.Usize := do
  let i ← 1#usize + 64#usize
  i + 32#usize

/-- [freshet::holding::PLAIN]
    Source: 'freshet/src/holding.rs' -/
@[global_simps, irreducible]
def _root_.freshet.holding.PLAIN : Array Std.U8 64#usize := Array.repeat 64#usize 255#u8

/-- [freshet::holding::BLANK]
    Source: 'freshet/src/holding.rs' -/
@[global_simps, irreducible]
def _root_.freshet.holding.BLANK : Array Std.U8 64#usize := Array.repeat 64#usize 0#u8

/-- [freshet::holding::put_share]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.put_share_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (p : Array Std.U32 256#usize)
  (row : Array Std.U8 736#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U32 256#usize) × (Array Std.U8 736#usize))
    ((alloc.vec.Vec Std.U8) × (Array Std.U32 256#usize) × (Array Std.U8
    736#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, p, row))
  | some g =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut p)
    let i ← 256#usize * g
    let i1 ← g + 1#usize
    let i2 ← 256#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let p1 := to_slice_mut_back s2
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut row)
    let s4 ← mldsa.encode.pack p1 23#u32 s3 0#usize
    let row1 := to_slice_mut_back1 s4
    let s5 ← lift (Array.to_slice row1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
    ok (cont (iter1, out1, p1, row1))

/-- [freshet::holding::put_share]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.put_share_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice Std.U32) (p : Array Std.U32 256#usize)
  (row : Array Std.U8 736#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U32 256#usize) × (Array Std.U8
    736#usize))
  := do
  loop
    (fun (iter1, out1, p1, row1) => holding.put_share_loop.body values iter1
      out1 p1 row1)
    (iter, out, p, row)

/-- [freshet::holding::put_share]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.put_share
  (out : alloc.vec.Vec Std.U8) (values : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let p := Array.repeat 256#usize 0#u32
  let row := Array.repeat 736#usize 0#u8
  let i := Slice.len values
  let i1 ← i / 256#usize
  let (out1, p1, row1) ←
    holding.put_share_loop { start := 0#usize, «end» := i1 } out values p row
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) p1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) row1
  ok out1

/-- [freshet::holding::put_elements]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.put_elements_loop.body
  (elements : Slice (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ← Slice.index_usize elements k
    let out1 ← quorum_lock.field.encode a out
    ok (cont (iter1, out1))

/-- [freshet::holding::put_elements]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.put_elements_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (elements : Slice (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => holding.put_elements_loop.body elements iter1 out1)
    (iter, out)

/-- [freshet::holding::put_elements]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.put_elements
  (out : alloc.vec.Vec Std.U8) (elements : Slice (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len elements
  holding.put_elements_loop { start := 0#usize, «end» := i } out elements

/-- [freshet::holding::poly_at]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.poly_at_loop.body
  (raw : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some j =>
    let i ← Array.index_usize raw j
    let i1 ← mldsa.ring.reduce_once i
    let a ← Array.update p j i1
    ok (cont (iter1, a))

/-- [freshet::holding::poly_at]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.poly_at_loop
  (iter : core.ops.range.Range Std.Usize) (raw : Array Std.U32 256#usize)
  (p : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, p1) => holding.poly_at_loop.body raw iter1 p1)
    (iter, p)

/-- [freshet::holding::poly_at]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.poly_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let raw ← mldsa.encode.unpack bytes «at» 23#u32
  let p := Array.repeat 256#usize 0#u32
  let p1 ← holding.poly_at_loop { start := 0#usize, «end» := 256#usize } raw p
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) raw
  ok p1

/-- [freshet::holding::mix]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.mix_loop.body
  (parts : Slice (Array Std.U32 9#usize))
  (alpha : Array (Array Std.U32 9#usize) 2#usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← 2#usize * len
    let i1 ← i + k
    let a ← Slice.index_usize parts i1
    let a1 ← Array.index_usize alpha 1#usize
    let i2 ← len + k
    let a2 ← Slice.index_usize parts i2
    let a3 ← Array.index_usize alpha 0#usize
    let a4 ← Slice.index_usize parts k
    let a5 ← quorum_lock.field.mul_add a2 a3 a4
    let a6 ← quorum_lock.field.mul_add a a1 a5
    let out1 ← alloc.vec.Vec.push out a6
    ok (cont (iter1, out1))

/-- [freshet::holding::mix]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.mix_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Array Std.U32 9#usize))
  (alpha : Array (Array Std.U32 9#usize) 2#usize) (len : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, out1) => holding.mix_loop.body parts alpha len iter1 out1)
    (iter, out)

/-- [freshet::holding::mix]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.mix
  (parts : Slice (Array Std.U32 9#usize))
  (alpha : Array (Array Std.U32 9#usize) 2#usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let i := Slice.len parts
  let len ← i / 3#usize
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) len
  holding.mix_loop { start := 0#usize, «end» := len } parts alpha len out

/-- [freshet::holding::carry]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.carry_loop.body
  (column : Slice (Array Std.U32 9#usize)) (weights : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let a ← Slice.index_usize column b
    let i ← Slice.index_usize weights b
    let sum1 ← quorum_lock.field.scale_add a i sum
    ok (cont (iter1, sum1))

/-- [freshet::holding::carry]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.carry_loop
  (iter : core.ops.range.Range Std.Usize)
  (column : Slice (Array Std.U32 9#usize)) (weights : Slice Std.U32)
  (sum : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, sum1) => holding.carry_loop.body column weights iter1 sum1)
    (iter, sum)

/-- [freshet::holding::carry]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.carry
  (column : Slice (Array Std.U32 9#usize)) (weights : Slice Std.U32) :
  Result (Array Std.U32 9#usize)
  := do
  let i := Slice.len weights
  holding.carry_loop { start := 0#usize, «end» := i } column weights
    quorum_lock.field.ZERO

/-- [freshet::holding::{freshet::holding::Holding}::head]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.head
  (me : Std.Usize) (tab : Array Std.U8 64#usize) (seed : Array Std.U8 32#usize)
  (keys : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len keys
  let i1 ← i / 256#usize
  let i2 ← setting.POLY_LEN * i1
  let i3 ← holding.HEAD
  let i4 ← i3 + i2
  let v := alloc.vec.Vec.with_capacity Std.U8 i4
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let i5 ← lift (UScalar.cast .U8 me)
  let v2 ← alloc.vec.Vec.push v1 i5
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let s ← lift (Array.to_slice tab)
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
  let out2 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s1 ← lift (Array.to_slice seed)
  let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s1
  let out3 := deref_mut_back2 v6
  let (v7, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let v8 ← holding.put_share v7 keys
  ok (deref_mut_back3 v8)

/-- [freshet::holding::{freshet::holding::Holding}::load]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.Holding.load_loop.body
  (bytes : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some g =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        keys
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let s := alloc.vec.Vec.deref v1
    let i ← setting.POLY_LEN * g
    let i1 ← holding.HEAD
    let i2 ← i1 + i
    let a ← holding.poly_at s i2
    let v2 ← alloc.vec.Vec.push v a
    let keys1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        keys1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v3 g
    let a2 ← mldsa.ring.ntt a1
    let v4 := index_mut_back a2
    let keys2 := deref_mut_back1 v4
    ok (cont (iter1, keys2))

/-- [freshet::holding::{freshet::holding::Holding}::load]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.Holding.load_loop
  (iter : core.ops.range.Range Std.Usize)
  (bytes : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, keys1) => holding.Holding.load_loop.body bytes iter1 keys1)
    (iter, keys)

/-- [freshet::holding::{freshet::holding::Holding}::load]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.load
  (table1 : table.Table) (bytes : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result holding.Holding Abort)
  := do
  let i ← setting.Setting.share_len table1.setting
  let i1 := alloc.vec.Vec.len table1.keys
  let i2 ← i * i1
  let i3 ← holding.HEAD
  let records ← i3 + i2
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let i4 := alloc.vec.Vec.len v
  let i5 ← setting.Setting.record_len table1.setting
  let i6 ← i5 * table1.terms.views
  let i7 ← records + i6
  if i4 != i7
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        0#usize
    let i9 ← ct.open core.marker.CopyU8 i8
    let me ← lift (UScalar.cast .Usize i9)
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let s := alloc.vec.Vec.deref v2
    let a ← nilas.commit.digest_from s 1#usize
    let tab ←
      ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
    if me = 0#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      if me > table1.setting.n
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 tab
            table1.tab
        if b
        then ok (core.result.Result.Err Abort.Table)
        else
          let i10 := alloc.vec.Vec.len table1.keys
          let i11 ← table1.setting.groups * i10
          let v3 := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i11
          let keys ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes))) v3
          let i12 := alloc.vec.Vec.len table1.keys
          let i13 ← table1.setting.groups * i12
          let keys1 ←
            holding.Holding.load_loop { start := 0#usize, «end» := i13 } bytes
              keys
          let v4 ←
            alloc.vec.from_elem (core.clone.CloneArray 64#usize
              core.clone.CloneU8) holding.BLANK table1.terms.views
          let v5 ←
            alloc.vec.from_elem (core.clone.CloneArray 64#usize
              core.clone.CloneU8) holding.BLANK table1.terms.views
          ok (core.result.Result.Ok
            { me, tab, bytes, keys := keys1, records, first := v4, second := v5
            })

/-- [freshet::holding::{freshet::holding::Holding}::bytes]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.impl.bytes
  (self : holding.Holding) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.bytes
  ok (alloc.vec.Vec.deref v)

/-- [freshet::holding::{freshet::holding::Holding}::me]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.impl.me (self : holding.Holding) : Result Std.Usize := do
  ok self.me

/-- [freshet::holding::{freshet::holding::Holding}::elements]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.elements
  (self : holding.Holding) («at» : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    9#usize))) Abort)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.bytes
  let s := alloc.vec.Vec.deref v
  let o ← quorum_lock.field.decode s «at» count
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some elements =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) elements
    ok (core.result.Result.Ok z)

/-- [freshet::holding::{freshet::holding::Holding}::parts]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.parts
  (self : holding.Holding) (s : setting.Setting) (place : Std.Usize)
  («from» : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    9#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 9#usize))))
    Abort)
  := do
  let i ← setting.Setting.record_len s
  let i1 ← i * place
  let «at» ← self.records + i1
  let i2 ← setting.Setting.row_len s
  let i3 ← i2 * «from»
  let i4 ← «at» + i3
  let i5 ← s.f + 1#usize
  let i6 ← i5 * count
  let r ← holding.Holding.elements self i4 i6
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i7 ← setting.Setting.row_len s
    let i8 ← i7 * setting.LOCKS
    let i9 ← «at» + i8
    let i10 ← quorum_lock.field.BYTES * s.t
    let i11 ← i10 * «from»
    let i12 ← i9 + i11
    let i13 ← s.t * count
    let r1 ← holding.Holding.elements self i12 i13
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 9#usize))) ×
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 9#usize))))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 9#usize))) ×
      (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 9#usize))))
      (core.convert.FromSame Abort) residual

/-- [freshet::holding::{freshet::holding::Holding}::ballot]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.Holding.ballot_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (lock1 : Std.U8)
  (dig : Array Std.U8 64#usize) (column : Slice (Array Std.U32 9#usize))
  (me : Std.U8) (spice : Array Std.U8 16#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v j
    let s := alloc.vec.Vec.deref v1
    let value ← holding.carry column s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v j
    let b ← alloc.vec.Vec.is_empty Global v2
    let (next1, value1) ←
      if b
      then
        do
        let value2 ← Slice.index_usize column next
        let next2 ← next + 1#usize
        ok (next2, value2)
      else ok (next, value)
    let s1 ← lift (Array.to_slice spice)
    let i ← lift (UScalar.cast .U8 j)
    let a ← label.tag dig lock1 s1 me i value1
    let s2 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) value1
    ok (cont (iter1, out1, next1))

/-- [freshet::holding::{freshet::holding::Holding}::ballot]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.Holding.ballot_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (lock1 : Std.U8)
  (dig : Array Std.U8 64#usize) (column : Slice (Array Std.U32 9#usize))
  (me : Std.U8) (spice : Array Std.U8 16#usize) (out : alloc.vec.Vec Std.U8)
  (next : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, next1) => holding.Holding.ballot_loop.body v lock1 dig
      column me spice iter1 out1 next1)
    (iter, out, next)

/-- [freshet::holding::{freshet::holding::Holding}::ballot]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.ballot
  (self : holding.Holding) (table1 : table.Table) (lock1 : Std.U8)
  (dig : Array Std.U8 64#usize) (row : Slice (Array Std.U32 9#usize))
  (column : Slice (Array Std.U32 9#usize)) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U32 9#usize))
  := do
  let me ← lift (UScalar.cast .U8 self.me)
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) table1.extend 0#usize
  let s := alloc.vec.Vec.deref v
  let key ← holding.carry column s
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.bytes
  let i ← holding.HEAD
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v1
      { start := 65#usize, «end» := i }
  let spice ← label.spice s1 lock1 dig
  let i1 ← setting.Setting.second_len table1.setting
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let check ← label.check dig lock1 me key
  let s2 := alloc.vec.Vec.deref check
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) check
  let s3 ← lift (Array.to_slice spice)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
  let out3 ← holding.put_elements out2 row
  let i2 ← table1.setting.n + 1#usize
  let out4 ←
    holding.Holding.ballot_loop { start := 1#usize, «end» := i2 } table1.extend
      lock1 dig column me spice out3 0#usize
  ok (out4, key)

/-- [freshet::holding::mark]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.mark
  (marks : Slice (Array Std.U8 64#usize)) (place : Std.Usize)
  (value : Array Std.U8 64#usize) :
  Result ((core.result.Result Unit Abort) × (Slice (Array Std.U8 64#usize)))
  := do
  let a ← Slice.index_usize marks place
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a holding.BLANK
  if b
  then
    let a1 ← Slice.index_usize marks place
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 value
    if b1
    then ok (core.result.Result.Err Abort.Voted, marks)
    else
      let marks1 ← Slice.update marks place value
      ok (core.result.Result.Ok (), marks1)
  else
    let marks1 ← Slice.update marks place value
    ok (core.result.Result.Ok (), marks1)

/-- [freshet::holding::{freshet::holding::Holding}::pass]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.pass
  (self : holding.Holding) (table1 : table.Table) (view : Std.U64) :
  Result ((core.result.Result Unit Abort) × holding.Holding)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.tab
      table1.tab
  if b
  then ok (core.result.Result.Err Abort.Table, self)
  else
    let r ← table.Terms.place table1.terms view
    match r with
    | core.result.Result.Ok place =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.first)
      let (r1, s1) ← holding.mark s place holding.PLAIN
      let v := deref_mut_back s1
      ok (r1, { self with first := v })
    | core.result.Result.Err _ => ok (core.result.Result.Ok (), self)

/-- [freshet::holding::{freshet::holding::Holding}::pass_final]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.pass_final
  (self : holding.Holding) (table1 : table.Table) (view : Std.U64) :
  Result ((core.result.Result Unit Abort) × holding.Holding)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.tab
      table1.tab
  if b
  then ok (core.result.Result.Err Abort.Table, self)
  else
    let r ← table.Terms.place table1.terms view
    match r with
    | core.result.Result.Ok place =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.second)
      let (r1, s1) ← holding.mark s place holding.PLAIN
      let v := deref_mut_back s1
      ok (r1, { self with second := v })
    | core.result.Result.Err _ => ok (core.result.Result.Ok (), self)

/-- [freshet::holding::{freshet::holding::Holding}::notarize]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.notarize
  (self : holding.Holding) (table1 : table.Table) (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × holding.Holding)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.tab
      table1.tab
  if b
  then ok (core.result.Result.Err Abort.Table, self)
  else
    let r ← table.Terms.view_of table1.terms message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← table.Table.place table1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let dig ← label.digest self.tab message
        let r2 ← holding.Holding.parts self table1.setting val1 0#usize 3#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (rows, columns) := val2
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.first)
          let (r3, s1) ← holding.mark s val1 dig
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let alpha ← label.multipliers dig
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) columns
            let s2 := alloc.vec.Vec.deref v
            let v1 ← holding.mix s2 alpha
            let column ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) rows
            let s3 := alloc.vec.Vec.deref v2
            let v3 ← holding.mix s3 alpha
            let row ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) v3
            let v4 := deref_mut_back s1
            let v5 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) row
            let s4 := alloc.vec.Vec.deref v5
            let v6 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) column
            let s5 := alloc.vec.Vec.deref v6
            let (out, key) ←
              holding.Holding.ballot { self with first := v4 } table1 0#u8 dig
                s4 s5
            let _ ←
              Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes) key
            let s6 := alloc.vec.Vec.deref out
            ct.open_slice core.marker.CopyU8 s6
            ok (core.result.Result.Ok out, { self with first := v4 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s1
            ok (r4, { self with first := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r3, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [freshet::holding::{freshet::holding::Holding}::respond]: loop body 1:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.Holding.respond_loop0_loop0.body
  (g : Std.Usize) (z : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (pad : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some j =>
    let i ← 256#usize * g
    let i1 ← i + j
    let i2 ← Slice.index_usize pad i1
    let i3 ← Array.index_usize z j
    let i4 ← mldsa.ring.add i2 i3
    let i5 ← 256#usize * g
    let i6 ← i5 + j
    let s ← Slice.update pad i6 i4
    ok (cont (iter1, s))

/-- [freshet::holding::{freshet::holding::Holding}::respond]: loop 1:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.Holding.respond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (pad : Slice Std.U32) (g : Std.Usize)
  (z : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, pad1) => holding.Holding.respond_loop0_loop0.body g z iter1
      pad1)
    (iter, pad)

/-- [freshet::holding::{freshet::holding::Holding}::respond]: loop body 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop_body]
def _root_.freshet.holding.Holding.respond_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (t : table.Terms) (place : Std.Usize) (i : Std.Usize) («at» : Std.Usize)
  (hat : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (pad : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some g =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        z1
    let i1 ← place / t.span
    let i2 ← i * i1
    let i3 ← i2 + g
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i3
    let z2 ← mldsa.ring.multiply_out hat a
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v1
    let i4 ← setting.POLY_LEN * g
    let i5 ← «at» + i4
    let y ← holding.poly_at s i5
    let z3 ← mldsa.ring.add_assign z2 y
    let pad1 ←
      holding.Holding.respond_loop0_loop0
        { start := 0#usize, «end» := 256#usize } pad g z3
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) y
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) z3
    ok (cont (iter1, pad1))

/-- [freshet::holding::{freshet::holding::Holding}::respond]: loop 0:
    Source: 'freshet/src/holding.rs' -/
@[rust_loop]
def _root_.freshet.holding.Holding.respond_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (t : table.Terms) (place : Std.Usize) (pad : Slice Std.U32) (i : Std.Usize)
  («at» : Std.Usize) (hat : Array Std.U32 256#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, pad1) => holding.Holding.respond_loop0.body z z1 t place i
      «at» hat iter1 pad1)
    (iter, pad)

/-- [freshet::holding::{freshet::holding::Holding}::respond]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.respond
  (self : holding.Holding) (table1 : table.Table) (place : Std.Usize)
  (c : Array Std.U32 256#usize) (pad : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  let i ← setting.Setting.record_len table1.setting
  let i1 ← place + 1#usize
  let i2 ← i * i1
  let i3 ← self.records + i2
  let i4 ← setting.Setting.share_len table1.setting
  let «at» ← i3 - i4
  let c1 ← mldsa.ring.ntt c
  let pad1 ←
    holding.Holding.respond_loop0
      { start := 0#usize, «end» := table1.setting.groups } self.bytes 
      self.keys table1.terms place pad table1.setting.groups «at» c1
  let out1 ← holding.put_share out pad1
  ok (pad1, out1)

/-- [freshet::holding::{freshet::holding::Holding}::finalize]:
    Source: 'freshet/src/holding.rs' -/
def _root_.freshet.holding.Holding.finalize
  (self : holding.Holding) (table1 : table.Table) (message : Slice Std.U8)
  (opened : notarization.Opened) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × holding.Holding)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.tab
      table1.tab
  if b
  then ok (core.result.Result.Err Abort.Table, self)
  else
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        opened.message ()
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s message
    if b1
    then ok (core.result.Result.Err Abort.Message, self)
    else
      let r ← notarization.Opened.challenge opened table1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ←
          holding.Holding.parts self table1.setting val.place 3#usize 1#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (row, column) := val1
          let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.second)
          let (r2, s2) ← holding.mark s1 val.place val.mu
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v := deref_mut_back s2
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) row
            let s3 := alloc.vec.Vec.deref v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                9#usize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) column
            let s4 := alloc.vec.Vec.deref v2
            let (out, key) ←
              holding.Holding.ballot { self with second := v } table1 1#u8
                opened.dig s3 s4
            let i ← lift (UScalar.cast .U8 self.me)
            let i1 ← 256#usize * table1.setting.groups
            let pad ← label.pad opened.dig i key i1
            let _ ←
              Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes) key
            let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pad)
            let (s6, out1) ←
              holding.Holding.respond { self with second := v } table1
                val.place val.c s5 out
            let pad1 := deref_mut_back1 s6
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) pad1
            let s7 := alloc.vec.Vec.deref out1
            ct.open_slice core.marker.CopyU8 s7
            ok (core.result.Result.Ok out1, { self with second := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            let v := deref_mut_back s2
            ok (r3, { self with second := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r1, self)

/-- [freshet::notarization::statement]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.statement
  (tab : Array Std.U8 64#usize) (check : Slice Std.U8) (message : Slice Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) members.LOCKED
  let s ← lift (Array.to_slice tab)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 check
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 message

/-- [freshet::notarization::{freshet::notarization::Rows}::new]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Rows.new
  (setting1 : setting.Setting) (tab : Array Std.U8 64#usize)
  (message : Slice Std.U8) :
  Result notarization.Rows
  := do
  let a ← label.digest tab message
  let t ← lock.Tally.new setting1 0#u8 a
  ok { tab, tally := t }

/-- [freshet::notarization::{freshet::notarization::Rows}::add]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Rows.add
  (self : notarization.Rows) (setting1 : setting.Setting) (i : Std.Usize)
  (vote : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × notarization.Rows)
  := do
  let i1 := Slice.len vote
  let i2 ← setting.Setting.first_len setting1
  if i1 != i2
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let (r, t) ← lock.Tally.add self.tally setting1 i vote
    ok (r, { self with tally := t })

/-- [freshet::notarization::{freshet::notarization::Rows}::open]: loop body 0:
    Source: 'freshet/src/notarization.rs' -/
@[rust_loop_body]
def _root_.freshet.notarization.Rows.open_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (t : lock.Tally)
  (who : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lock.Tally ×
    (alloc.vec.Vec Std.Usize)) (lock.Tally × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, who))
  | some i1 =>
    let i2 := alloc.vec.Vec.len who
    if i2 < i
    then
      let (b, t1) ← lock.Tally.impl.fits t i1
      if b
      then let who1 ← alloc.vec.Vec.push who i1
           ok (cont (iter1, t1, who1))
      else ok (cont (iter1, t1, who))
    else ok (cont (iter1, t, who))

/-- [freshet::notarization::{freshet::notarization::Rows}::open]: loop 0:
    Source: 'freshet/src/notarization.rs' -/
@[rust_loop]
def _root_.freshet.notarization.Rows.open_loop
  (iter : core.ops.range.Range Std.Usize) (t : lock.Tally) (i : Std.Usize)
  (who : alloc.vec.Vec Std.Usize) :
  Result (lock.Tally × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, t1, who1) => notarization.Rows.open_loop.body i iter1 t1 who1)
    (iter, t, who)

/-- [freshet::notarization::{freshet::notarization::Rows}::open]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Rows.open
  (self : notarization.Rows) (setting1 : setting.Setting)
  (order : Slice Std.Usize) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.Usize))) ×
    notarization.Rows)
  := do
  let (o, t) ← lock.Tally.open self.tally setting1 order
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let poly ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 9#usize
        core.clone.CloneU32) val
    let i ← setting1.n + 1#usize
    let (t1, who) ←
      notarization.Rows.open_loop { start := 1#usize, «end» := i } t 
        setting1.t (alloc.vec.Vec.new Std.Usize)
    let s ← lift (Array.to_slice self.tab)
    let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 := alloc.vec.Vec.deref poly
    let head1 ← holding.put_elements head s1
    ok (some (head1, who), { self with tally := t1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.Usize)) residual
    ok (o1, { self with tally := t })

/-- [freshet::notarization::{freshet::notarization::Claim}::parse]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Claim.parse
  (setting1 : setting.Setting) (message : Slice Std.U8) (head : Slice Std.U8) :
  Result (core.result.Result notarization.Claim Abort)
  := do
  let i := Slice.len head
  let i1 ← setting.Setting.claim_len setting1
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let tab ← nilas.commit.digest_from head 0#usize
    let dig ← label.digest tab message
    let i2 ← setting1.f + 1#usize
    let o ← quorum_lock.field.decode head 64#usize i2
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some poly =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) head
          { start := 64#usize }
      let salt ← label.salt dig s
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 message
      ok (core.result.Result.Ok
        { tab, dig, poly, salt, message := v, n := setting1.n })

/-- [freshet::notarization::{freshet::notarization::Claim}::read]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Claim.read
  (setting1 : setting.Setting) (message : Slice Std.U8) (head : Slice Std.U8) :
  Result (core.result.Result notarization.Claim Abort)
  := do
  notarization.Claim.parse setting1 message head

/-- [freshet::notarization::{freshet::notarization::Claim}::statement]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Claim.statement
  (self : notarization.Claim) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i1 ← lift (UScalar.cast .U8 i)
  let s := alloc.vec.Vec.deref self.poly
  let a ← lock.value_at s i
  let v ← label.check self.dig 0#u8 i1 a
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref self.message
  notarization.statement self.tab s1 s2

/-- [freshet::notarization::{freshet::notarization::Claim}::accept]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Claim.accept
  (self : notarization.Claim) : Result notarization.Opened := do
  ok
    {
      tab := self.tab,
      dig := self.dig,
      salt := self.salt,
      message := self.message,
      n := self.n
    }

/-- [freshet::notarization::{freshet::notarization::Claim}::check]: loop body 0:
    Source: 'freshet/src/notarization.rs' -/
@[rust_loop_body]
def _root_.freshet.notarization.Claim.check_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (members1 : members.Members) (claim : notarization.Claim)
  (list : Slice Std.U8) (who : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    if good
    then
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          who j
      let i9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          who j
      let v1 ← notarization.Claim.statement claim i9
      let s := alloc.vec.Vec.deref v1
      let s1 ←
        members.signature
          {
            n := i,
            f := i1,
            t := i2,
            slots := i3,
            degree := i4,
            groups := i5,
            bits := i6,
            span := i7,
            nonce_second := a,
            inverses := v
          } list j
      let good1 ← members.Members.verify members1 i8 s s1
      ok (cont (iter1, good1))
    else ok (cont (iter1, false))

/-- [freshet::notarization::{freshet::notarization::Claim}::check]: loop 0:
    Source: 'freshet/src/notarization.rs' -/
@[rust_loop]
def _root_.freshet.notarization.Claim.check_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (members1 : members.Members)
  (claim : notarization.Claim) (list : Slice Std.U8)
  (who : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => notarization.Claim.check_loop.body i i1 i2 i3 i4 i5
      i6 i7 a v members1 claim list who iter1 good1)
    (iter, good)

/-- [freshet::notarization::{freshet::notarization::Claim}::check]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Claim.check
  (setting1 : setting.Setting) (members1 : members.Members)
  (message : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (core.result.Result notarization.Opened Abort)
  := do
  let b ← members.Members.fit members1 setting1
  if b
  then
    let i := Slice.len bytes
    let i1 ← setting.Setting.claim_len setting1
    if i < i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← setting.Setting.claim_len setting1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := i2 }
      let r ← notarization.Claim.parse setting1 message s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i3 ← setting.Setting.claim_len setting1
        let list ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
            { start := i3 }
        let o ← members.signers setting1 setting1.t list
        match o with
        | none => ok (core.result.Result.Err Abort.Malformed)
        | some who =>
          let i4 := alloc.vec.Vec.len who
          let good ←
            notarization.Claim.check_loop { start := 0#usize, «end» := i4 }
              setting1.n setting1.f setting1.t setting1.slots setting1.degree
              setting1.groups setting1.bits setting1.span setting1.nonce_second
              setting1.inverses members1 val list who true
          if good
          then
            let o1 ← notarization.Claim.accept val
            ok (core.result.Result.Ok o1)
          else ok (core.result.Result.Err Abort.Signature)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          notarization.Opened (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::notarization::{impl core::clone::Clone for freshet::notarization::Opened}::clone]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Opened.Insts.CoreCloneClone.clone
  (self : notarization.Opened) : Result notarization.Opened := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.tab
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.dig
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.salt
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.message
  let i ← lift (core.clone.impls.CloneUsize.clone self.n)
  ok { tab := a, dig := a1, salt := a2, message := v, n := i }

/-- Trait implementation: [freshet::notarization::{impl core::clone::Clone for freshet::notarization::Opened}]
    Source: 'freshet/src/notarization.rs' -/
@[reducible]
def _root_.freshet.notarization.Opened.Insts.CoreCloneClone : core.clone.Clone
  notarization.Opened := {
  clone := notarization.Opened.Insts.CoreCloneClone.clone
}

/-- [freshet::notarization::{freshet::notarization::Opened}::tab]:
    Source: 'freshet/src/notarization.rs' -/
def _root_.freshet.notarization.Opened.impl.tab
  (self : notarization.Opened) : Result (Array Std.U8 64#usize) := do
  ok self.tab

end freshet
