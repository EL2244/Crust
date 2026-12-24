-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedGroups.Types
import Rust.RimeEarnedGroups.Funs.GroupsRecord
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::blank]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Body.blank
  («class» : groups.class.Class) : Result groups.store.Body := do
  let a := Array.repeat 32#usize 0#u8
  let i ← groups.class.Class.n «class»
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a i
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let s ← groups.copies.Seeds.blank «class»
  let a1 := Array.repeat 256#usize 0#u32
  let i1 ← groups.class.Class.l «class»
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 i1
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let a2 := Array.repeat 64#usize 0#u8
  let w2 ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  ok { pairs := w, seeds := s, share := w1, drawn := w2 }

/-- [rime_earned::groups::store::label]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.label
  («name» : Array Std.U8 64#usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i1 ← groups.store.NAME - 2#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) «name»
      { «end» := i1 }
  let i2 ← lift (UScalar.cast .U16 i)
  let a ← lift (core.num.U16.to_le_bytes i2)
  let s1 ← lift (Array.to_slice a)
  pack.join s s1

/-- [rime_earned::groups::store::write]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.write
  (record : groups.record.Record) (i : Std.Usize) (body : groups.store.Body) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let «name» ← groups.record.Record.name record
  let out ← groups.store.Body.bytes body record.class i
  let s := alloc.vec.Vec.deref out
  let made ← groups.store.tag «name» i s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) made ()
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let v1 ← groups.store.label «name» i
  let s2 := alloc.vec.Vec.deref v1
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s2
  ok v2

/-- [rime_earned::groups::store::keyed]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.keyed
  (host_key : Array Std.U8 32#usize) (kind : Std.U8) (b : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 115#u8, 101#u8, 97#u8, 108#u8, 101#u8, 100#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice host_key)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.part f2 b
  frame.Framed.secret 32#usize f3

/-- [rime_earned::groups::store::seal]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.seal
  (host_key : Array Std.U8 32#usize) (kind : Std.U8)
  (string : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref string
  let made ← groups.store.keyed host_key kind s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) made ()
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 string s1

/-- [rime_earned::groups::store::draws]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.draws
  (source : groups.copies.Source) (i : Std.Usize) (body : groups.store.Body) :
  Result Bool
  := do
  let o ← groups.rests.Source.drawn source i body.seeds
  match o with
  | none => ok false
  | some x =>
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x ()
    let a := body.drawn
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    capped.wipe.same s s1

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]: loop body 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.Body.read_loop0.body
  (i : Std.Usize) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (x : groups.store.Body) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.store.Body)
    groups.store.Body)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let v := x.pairs
    let i1 ← lift (core.convert.num.FromUsizeBool.from (j >= i))
    let i2 ← j + i1
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v i2
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i3 ← 32#usize * j
    let i4 ← j + 1#usize
    let i5 ← 32#usize * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i3, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v1 := index_mut_back a1
    ok (cont (iter1, { x with pairs := v1 }))

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]: loop 0:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.Body.read_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (b : Slice Std.U8)
  (x : groups.store.Body) :
  Result groups.store.Body
  := do
  loop
    (fun (iter1, x1) => groups.store.Body.read_loop0.body i b iter1 x1)
    (iter, x)

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]: loop body 1:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.Body.read_loop1.body
  (b : Slice Std.U8) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) w j
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← n + j
    let i1 ← 32#usize * i
    let i2 ← n + j
    let i3 ← i2 + 1#usize
    let i4 ← 32#usize * i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]: loop 1:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.Body.read_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  (n : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, w1) => groups.store.Body.read_loop1.body b n iter1 w1)
    (iter, w)

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]: loop body 2:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.store.Body.read_loop2.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some l =>
    let i ← 640#usize * l
    let i1 ← «at» + i
    let a ← mldsa.encode.unpack b i1 20#u32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w l
    let v := index_mut_back a
    ok (cont (iter1, v))

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]: loop 2:
    Source: 'rime-earned/src/groups/store.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.store.Body.read_loop2
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  («at» : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, w1) => groups.store.Body.read_loop2.body b «at» iter1 w1)
    (iter, w)

/-- [rime_earned::groups::store::{rime_earned::groups::store::Body}::read]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Body.read
  («class» : groups.class.Class) (i : Std.Usize) (b : Slice Std.U8) :
  Result groups.store.Body
  := do
  let x ← groups.store.Body.blank «class»
  let n ← groups.class.Class.n «class»
  let i1 ← n - 1#usize
  let x1 ← groups.store.Body.read_loop0 { start := 0#usize, «end» := i1 } i b x
  let a := x1.seeds.own
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let i2 ← n - 1#usize
  let i3 ← 32#usize * i2
  let i4 ← 32#usize * n
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := i3, «end» := i4 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i5 ← groups.class.Class.seeds «class»
  let a1 := to_slice_mut_back s2
  let w ←
    groups.store.Body.read_loop1 { start := 0#usize, «end» := i5 } b
      x1.seeds.shared n
  let i6 ← groups.class.Class.seeds «class»
  let i7 ← n + i6
  let «at» ← 32#usize * i7
  let i8 ← groups.class.Class.l «class»
  let w1 ←
    groups.store.Body.read_loop2 { start := 0#usize, «end» := i8 } b 
      x1.share «at»
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut x1.drawn)
  let i9 ← groups.class.Class.l «class»
  let i10 ← 640#usize * i9
  let i11 ← «at» + i10
  let i12 ← groups.class.Class.l «class»
  let i13 ← 640#usize * i12
  let i14 ← «at» + i13
  let i15 ← i14 + 64#usize
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := i11, «end» := i15 }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let a2 := to_slice_mut_back1 s5
  ok { x1 with seeds := { own := a1, shared := w }, share := w1, drawn := a2 }

/-- [rime_earned::groups::store::read]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.read
  (record : groups.record.Record) (i : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result groups.store.Body Abort)
  := do
  let «name» ← groups.record.Record.name record
  let i1 ← groups.class.Class.n record.class
  if i >= i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len b
    let i3 ← groups.store.size record.class
    if i2 != i3
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i4 := Slice.len b
      let i5 ← i4 - groups.store.TAG
      let «end» ← i5 - groups.store.NAME
      let i6 ← «end» + groups.store.TAG
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := i6 }
      let v ← groups.store.label «name» i
      let s1 := alloc.vec.Vec.deref v
      let b1 ← capped.wipe.same s s1
      if b1
      then
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» }
        let w ← groups.store.tag «name» i s2
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
        let i7 ← «end» + groups.store.TAG
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := «end», «end» := i7 }
        let b2 ← capped.wipe.same s3 s4
        if b2
        then
          let body ← groups.store.Body.read record.class i b
          let b3 ← groups.store.fit body
          if b3
          then ok (core.result.Result.Ok body)
          else ok (core.result.Result.Err Abort.Nobody)
        else ok (core.result.Result.Err Abort.Nobody)
      else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::groups::store::SEAL]
    Source: 'rime-earned/src/groups/store.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.store.SEAL : Std.Usize := 32#usize

/-- [rime_earned::groups::store::fault]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.fault
  (read : core.result.Result groups.store.Body Abort) :
  Result (core.result.Result groups.store.Body Abort)
  := do
  match read with
  | core.result.Result.Ok _ => ok read
  | core.result.Result.Err a =>
    match a with
    | Abort.Malformed => ok read
    | Abort.Coordinator => ok read
    | Abort.Party _ => ok read
    | Abort.Nobody => ok (core.result.Result.Err Abort.Fault)
    | Abort.Stale => ok read
    | Abort.Waited => ok read
    | Abort.Fault => ok read
    | Abort.Check => ok read
    | Abort.Refused => ok read

/-- [rime_earned::groups::store::{rime_earned::groups::store::Store}::draws]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.Store.draws (self : groups.store.Store) : Result Bool := do
  let o ← groups.rests.Source.drawn self.source self.i self.body.seeds
  match o with
  | none => ok false
  | some x =>
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) x ()
    let a := self.body.drawn
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    capped.wipe.same s s1

/-- [rime_earned::groups::store::formed]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.formed
  (record : groups.record.Record) (gid : Array Std.U8 64#usize) (i : Std.Usize)
  (body : groups.store.Body) (b : Slice Std.U8) :
  Result groups.store.Store
  := do
  let own ← groups.store.own_key gid i body
  let «name» ← groups.record.Record.name record
  let i1 := Slice.len b
  let i2 ← i1 - groups.store.TAG
  let i3 ← i2 - groups.store.NAME
  let tag ← capped.wipe.cut 32#usize b i3
  let source ← groups.record.Record.source record
  let a := Array.repeat 32#usize 0#u8
  let w ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  ok { gid, i, «name», tag, source, body, own, «seal» := w }

/-- [rime_earned::groups::store::again]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.again
  (record : groups.record.Record) (gid : Array Std.U8 64#usize) (i : Std.Usize)
  (b : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let b1 ← groups.store.Body.read record.class i b
  let s ← groups.store.formed record gid i b1 b
  groups.store.Store.held s record.class.row

/-- [rime_earned::groups::store::load]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.load
  (record : groups.record.Record) (gid : Array Std.U8 64#usize) (i : Std.Usize)
  (b : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← groups.store.read record i b
  let r1 ← groups.store.fault r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let store ← groups.store.formed record gid i val b
    let r2 ← core.hint.black_box record
    let a ← core.hint.black_box gid
    let i1 ← core.hint.black_box i
    let s ← core.hint.black_box b
    let w ← groups.store.again r2 a i1 s
    let b1 ← groups.store.Store.draws { store with «seal» := w }
    if b1
    then
      let r3 ← groups.record.Record.group record gid
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i2 ← lift (UScalar.cast .U16 i)
        let b2 ← groups.store.Store.serves { store with «seal» := w } val1 i2
        if b2
        then
          let i3 ← lift (UScalar.cast .U16 i)
          ok (core.result.Result.Ok
            {
              g := val1,
              i := i3,
              secret := (signer.Secret.Groups { store with «seal» := w })
            })
        else ok (core.result.Result.Err Abort.Fault)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.Signer (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Fault)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::store::unseal]:
    Source: 'rime-earned/src/groups/store.rs' -/
def _root_.rime_earned.groups.store.unseal
  (host_key : Array Std.U8 32#usize) (kind : Std.U8) (b : Slice Std.U8) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let i := Slice.len b
  if i < groups.store.SEAL
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len b
    let «end» ← i1 - groups.store.SEAL
    let a := Array.repeat 32#usize 0#u8
    let s ← lift (Array.to_slice host_key)
    let s1 ← lift (Array.to_slice a)
    let b1 ← capped.wipe.same s s1
    if b1
    then ok (core.result.Result.Err Abort.Fault)
    else
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» }
      let w ← groups.store.keyed host_key kind s2
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := «end» }
      let b2 ← capped.wipe.same s3 s4
      if b2
      then ok (core.result.Result.Ok «end»)
      else ok (core.result.Result.Err Abort.Fault)

end rime_earned
