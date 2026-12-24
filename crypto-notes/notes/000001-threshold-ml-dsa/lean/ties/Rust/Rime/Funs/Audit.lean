-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sample
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::audit::AUDITS]
    Source: 'rime/src/audit.rs' -/
@[global_simps, irreducible] def _root_.rime.audit.AUDITS : Std.Usize := 4#usize

/-- [rime::audit::CONTEXT]
    Source: 'rime/src/audit.rs' -/
@[global_simps, irreducible]
def _root_.rime.audit.CONTEXT : Array Std.U8 20#usize :=
  Array.make 20#usize [
    114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 111#u8, 112#u8, 101#u8, 110#u8,
    45#u8, 54#u8, 53#u8, 47#u8, 115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8,
    110#u8
    ]

/-- [rime::audit::nonces]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.nonces (g : group.Group) : Result Std.Usize := do
  g.row.attempts + audit.AUDITS

/-- [rime::audit::handle]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.handle
  (g : group.Group) (list : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 104#u8, 97#u8, 110#u8, 100#u8, 108#u8, 101#u8 ]))
  let f ← frame.h g.row s
  let f1 ← frame.Framed.part f list
  frame.Framed.public 64#usize f1

/-- [rime::audit::token]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.token
  (g : group.Group) (l : Std.U16) (hd : Array Std.U8 64#usize)
  (salt : Array Std.U8 32#usize) (s : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 116#u8, 111#u8, 107#u8, 101#u8, 110#u8 ]))
  let f ← frame.h g.row s1
  let s2 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s2
  let f2 ← frame.Framed.word f1 l
  let s3 ← lift (Array.to_slice hd)
  let f3 ← frame.Framed.part f2 s3
  let s4 ← lift (Array.to_slice salt)
  let f4 ← frame.Framed.part f3 s4
  let f5 ← frame.Framed.word f4 s
  frame.Framed.public 64#usize f5

/-- [rime::audit::commitment_of]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.commitment_of
  (g : group.Group) (l : Std.U16) (s : Std.U16) (sd : Slice Std.U8)
  (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let f ← frame.h g.row s1
  let s2 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s2
  let f2 ← frame.Framed.word f1 l
  let f3 ← frame.Framed.word f2 s
  let f4 ← frame.Framed.part f3 sd
  let i ← params.Row.part_len g.row
  let i1 ← i * count
  let i2 ← 64#usize + i1
  frame.Framed.stream f4 i2

/-- [rime::audit::commitment]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.commitment
  (g : group.Group) (l : Std.U16) (s : Std.U16) (sd : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i ← audit.nonces g
  audit.commitment_of g l s sd i

/-- [rime::audit::session_id]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.session_id
  (g : group.Group) (mu : Array Std.U8 64#usize) (s : Std.U16)
  (aud : Array Std.U8 32#usize) (cms : Slice Std.U8) (sum : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let f ← frame.h g.row s1
  let s2 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s2
  let s3 ← lift (Array.to_slice mu)
  let f2 ← frame.Framed.part f1 s3
  let f3 ← frame.Framed.word f2 s
  let s4 ← lift (Array.to_slice aud)
  let f4 ← frame.Framed.part f3 s4
  let f5 ← frame.Framed.part f4 cms
  let f6 ← frame.Framed.part f5 sum
  frame.Framed.public 64#usize f6

/-- [rime::audit::nonce_seed]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.nonce_seed
  (g : group.Group) (l : Std.U16) (j : Std.Usize) (ns : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 160#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        110#u8, 111#u8, 110#u8, 99#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8
        ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 l
  let i ← lift (UScalar.cast .U16 j)
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.part f3 ns
  frame.Framed.secret 160#usize f4

/-- [rime::audit::coin_seed]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.coin_seed
  (g : group.Group) (l : Std.U16) (j : Std.Usize) (cs : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 72#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        99#u8, 111#u8, 105#u8, 110#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 l
  let i ← lift (UScalar.cast .U16 j)
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.part f3 cs
  frame.Framed.secret 72#usize f4

/-- [rime::audit::nonce]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.nonce
  (g : group.Group) («at» : Std.Usize) (j : Std.Usize)
  (opened : Array Std.U8 160#usize) (tk : Array Std.U8 64#usize) :
  Result ((wipe.Wiped arith.Pair) × Bool)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice tk)
  let f1 ← frame.Framed.part f s1
  let i ← lift (UScalar.cast .U16 j)
  let f2 ← frame.Framed.word f1 i
  let both ← frame.Framed.secret 96#usize f2
  let (s2, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) opened
      { start := 64#usize }
  let s4 ← wipe.xor s2 s3
  let a := index_mut_back s4
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let key ← wipe.cut 32#usize s5 0#usize
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let label ← wipe.cut 64#usize s6 32#usize
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      g.nonce «at»
  sample.gaussian g.row.level s7 key frame.NONCE label

/-- [rime::audit::coin]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.coin
  (g : group.Group) (l : Std.U16) (j : Std.Usize)
  (opened : Array Std.U8 72#usize) (ssid : Array Std.U8 64#usize) :
  Result Std.U64
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 101#u8, 120#u8, 99#u8, 117#u8, 115#u8, 101#u8 ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice ssid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 l
  let i ← lift (UScalar.cast .U16 j)
  let f3 ← frame.Framed.word f2 i
  let word ← frame.Framed.public 8#usize f3
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut word)
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) opened
      { start := 64#usize }
  let s4 ← wipe.xor s2 s3
  let word1 := to_slice_mut_back s4
  ok (core.num.U64.from_le_bytes word1)

/-- [rime::audit::blur]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.blur (x : arith.Pair) (j : Std.Usize) : Result Std.I64 := do
  let i ← j / 256#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
      256#usize)) x.one i
  let i1 ← j % 256#usize
  let i2 ← Array.index_usize a i1
  let i3 ← lift (IScalar.cast .I64 i2)
  let i4 ← i3 * 4096#i64
  let i5 ← j / 256#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
      256#usize)) x.two i5
  let i6 ← j % 256#usize
  let i7 ← Array.index_usize a1 i6
  let i8 ← lift (IScalar.cast .I64 i7)
  i4 + i8

/-- [rime::audit::without]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.without_loop.body
  (list : Slice Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    if m != «at»
    then
      let i ← Slice.index_usize list m
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::audit::without]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.without_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => audit.without_loop.body list «at» iter1 out1)
    (iter, out)

/-- [rime::audit::without]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.without
  (list : Slice Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len list
  audit.without_loop { start := 0#usize, «end» := i } list «at»
    (alloc.vec.Vec.new Std.Usize)

/-- [rime::audit::others]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.others_loop.body
  (list : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← sets.index_of list j
    let i1 := Slice.len list
    if i = i1
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime::audit::others]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.others_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => audit.others_loop.body list iter1 out1)
    (iter, out)

/-- [rime::audit::others]:
    Source: 'rime/src/audit.rs' -/
@[reducible]
def _root_.rime.audit.others
  (count : Std.Usize) (list : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  audit.others_loop { start := 0#usize, «end» := count } list
    (alloc.vec.Vec.new Std.Usize)

/-- [rime::audit::live_of]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.live_of_loop.body
  (aud : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some m =>
    let i ← 4#usize * m
    let i1 ← Array.index_usize aud i
    let i2 ← 4#usize * m
    let i3 ← i2 + 1#usize
    let i4 ← Array.index_usize aud i3
    let i5 ← 4#usize * m
    let i6 ← i5 + 2#usize
    let i7 ← Array.index_usize aud i6
    let i8 ← 4#usize * m
    let i9 ← i8 + 3#usize
    let i10 ← Array.index_usize aud i9
    let word ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i1, i4, i7, i10 ]))
    let s := alloc.vec.Vec.deref list
    let i11 ← lift (UScalar.cast .Usize word)
    let i12 := alloc.vec.Vec.len list
    let i13 ← i11 % i12
    let list1 ← audit.without s i13
    ok (cont (iter1, list1))

/-- [rime::audit::live_of]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.live_of_loop
  (iter : core.ops.range.Range Std.Usize) (aud : Array Std.U8 32#usize)
  (list : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, list1) => audit.live_of_loop.body aud iter1 list1)
    (iter, list)

/-- [rime::audit::live_of]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.live_of
  (count : Std.Usize) (aud : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let list ← audit.others count s
  audit.live_of_loop { start := 0#usize, «end» := audit.AUDITS } aud list

/-- [rime::audit::live]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.live
  (g : group.Group) (aud : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← audit.nonces g
  audit.live_of i aud

/-- [rime::audit::live_pad]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.live_pad_loop.body
  (stream : Slice Std.U8) (live : Slice Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    let i ← Slice.index_usize live m
    let i1 ← len * i
    let i2 ← 64#usize + i1
    let i3 ← Slice.index_usize live m
    let i4 ← i3 + 1#usize
    let i5 ← len * i4
    let i6 ← 64#usize + i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) stream { start := i2, «end» := i6 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    ok (cont (iter1, v1))

/-- [rime::audit::live_pad]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.live_pad_loop
  (iter : core.ops.range.Range Std.Usize) (stream : Slice Std.U8)
  (live : Slice Std.Usize) (len : Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => audit.live_pad_loop.body stream live len iter1 v1)
    (iter, v)

/-- [rime::audit::live_pad]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.live_pad
  (g : group.Group) (stream : Slice Std.U8) (live : Slice Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let len ← params.Row.part_len g.row
  let i := Slice.len live
  let i1 ← len * i
  let i2 ← 64#usize + i1
  let v := alloc.vec.Vec.with_capacity Std.U8 i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) stream { «end» := 64#usize }
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i3 := Slice.len live
  let v2 ←
    audit.live_pad_loop { start := 0#usize, «end» := i3 } stream live len v1
  ok v2

/-- [rime::audit::session_message]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.session_message
  (g : group.Group) (l : Std.U16) (ssid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice g.gid)
  let a ← lift (core.num.U16.to_le_bytes l)
  let s1 ← lift (Array.to_slice a)
  let v ← pack.join s s1
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice ssid)
  pack.join s2 s3

/-- [rime::audit::sign_session]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.sign_session
  (g : group.Group) (l : Std.U16) (ssid : Array Std.U8 64#usize)
  (seed : Array Std.U8 32#usize) (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice audit.CONTEXT)
  let v ← audit.session_message g l ssid
  let s1 := alloc.vec.Vec.deref v
  ext.sign seed s s1 rnd

/-- [rime::audit::signed_session]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.signed_session
  (g : group.Group) (l : Std.U16) (ssid : Array Std.U8 64#usize)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from l)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) g.ids i1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := 64#usize }
  let s1 ← lift (Array.to_slice audit.CONTEXT)
  let v1 ← audit.session_message g l ssid
  let s2 := alloc.vec.Vec.deref v1
  ext.verify s s1 s2 sig

/-- [rime::audit::share_image]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.share_image_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.I32) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.I128)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.U16) (i9 : Std.U16)
  (a : Array Std.U64 2#usize) (i10 : Std.Usize) (i11 : Std.U64) (i12 : Std.I64)
  (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) (l : Std.U16)
  (s1 : Std.U16) (all : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some m =>
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) all m
    let i17 ←
      params.Row.weight
        {
          suite := s,
          bound := b,
          wanted := b1,
          level :=
            {
              k := i,
              l := i1,
              eta := i2,
              tau := i3,
              hash := i4,
              spread := i5,
              cap := i6,
              filter := i7
            },
          t := i8,
          n := i9,
          piece := a,
          attempts := i10,
          hidden := i11,
          tilt := i12,
          off := i13,
          filter := i14,
          d := i15,
          places := v,
          estimate := a1,
          wide := a2,
          bases := v1,
          modes := a3,
          shape := a4
        } l s1 i16
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I32 256#usize))) v2 m
    let s2 := alloc.vec.Vec.deref v3
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let s4 ← arith.add_mod i17 s2 s3
    let t1 := deref_mut_back s4
    ok (cont (iter1, t1))

/-- [rime::audit::share_image]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.share_image_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.I32) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.I128) (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.U16)
  (i9 : Std.U16) (a : Array Std.U64 2#usize) (i10 : Std.Usize) (i11 : Std.U64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.I64) (i15 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) (l : Std.U16)
  (s1 : Std.U16) (all : alloc.vec.Vec Std.U16)
  (t : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, t1) => audit.share_image_loop.body s b b1 i i1 i2 i3 i4 i5 i6
      i7 i8 i9 a i10 i11 i12 i13 i14 i15 v a1 a2 v1 a3 a4 v2 l s1 all iter1 t1)
    (iter, t)

/-- [rime::audit::share_image]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.share_image
  (g : group.Group) (l : Std.U16) (s : Std.U16) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let all ← sets.pieces g.row.t g.row.n
  let t ← arith.zeros g.row.level.k
  let i := alloc.vec.Vec.len all
  audit.share_image_loop { start := 0#usize, «end» := i } g.row.suite
    g.row.bound g.row.wanted g.row.level.k g.row.level.l g.row.level.eta
    g.row.level.tau g.row.level.hash g.row.level.spread g.row.level.cap
    g.row.level.filter g.row.t g.row.n g.row.piece g.row.attempts g.row.hidden
    g.row.tilt g.row.off g.row.filter g.row.d g.row.places g.row.estimate
    g.row.wide g.row.bases g.row.modes g.row.shape g.images l s all t

/-- [rime::audit::centre]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.centre (a : Std.I32) : Result Std.I32 := do
  let r ← fips.freeze a
  let i ← fips.Q - 1#i32
  let i1 ← i / 2#i32
  let i2 ← lift (core.num.I32.wrapping_sub i1 r)
  let i3 ← i2 >>> 31#i32
  let i4 ← lift (i3 &&& fips.Q)
  ok (core.num.I32.wrapping_sub r i4)

/-- [rime::audit::residue_poly]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.residue_poly_loop.body
  (ct1 : Array Std.I32 256#usize) (high : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize ct1 i
    let i3 ← lift (core.num.I32.wrapping_sub i1 i2)
    let i4 ← Array.index_usize high i
    let i5 ← i4 * 8192#i32
    let i6 ← i5 + 4096#i32
    let i7 ← lift (core.num.I32.wrapping_sub i3 i6)
    let i8 ← audit.centre i7
    let a ← Array.update out i i8
    ok (cont (iter1, a))

/-- [rime::audit::residue_poly]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.residue_poly_loop
  (iter : core.ops.range.Range Std.Usize) (ct1 : Array Std.I32 256#usize)
  (high : Array Std.I32 256#usize) (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => audit.residue_poly_loop.body ct1 high iter1 out1)
    (iter, out)

/-- [rime::audit::residue_poly]:
    Source: 'rime/src/audit.rs' -/
@[reducible]
def _root_.rime.audit.residue_poly
  (ct1 : Array Std.I32 256#usize) (high : Array Std.I32 256#usize)
  (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  audit.residue_poly_loop { start := 0#usize, «end» := 256#usize } ct1 high out

/-- [rime::audit::residue]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.residue_loop.body
  (c : Array Std.I32 256#usize) (t : Slice (Array Std.I32 256#usize))
  (high : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let a ← Slice.index_usize t l
    let a1 ← arith.mul_sparse c a
    let a2 ← Slice.index_usize high l
    let (a3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) v l
    let a4 ← audit.residue_poly a1 a2 a3
    let v1 := index_mut_back a4
    ok (cont (iter1, v1))

/-- [rime::audit::residue]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.residue_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I32 256#usize)
  (t : Slice (Array Std.I32 256#usize))
  (high : Slice (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, v1) => audit.residue_loop.body c t high iter1 v1)
    (iter, v)

/-- [rime::audit::residue]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.residue
  (g : group.Group) (z : Slice (Array Std.I32 256#usize))
  (c : Array Std.I32 256#usize) (t : Slice (Array Std.I32 256#usize))
  (high : Slice (Array Std.I32 256#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let i := Slice.len t
  let v ← arith.zeros i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ← fips.mat_vec g.a z s
  let i1 := Slice.len t
  let v1 := deref_mut_back s1
  let v2 ← audit.residue_loop { start := 0#usize, «end» := i1 } c t high v1
  ok v2

/-- [rime::audit::fold_poly]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.fold_poly_loop.body
  (x : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 1#i32 <<< 19#i32
    let i2 ← Array.index_usize x i
    let i3 ← lift (core.num.I32.wrapping_sub i1 i2)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [rime::audit::fold_poly]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.fold_poly_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => audit.fold_poly_loop.body x iter1 out1)
    (iter, out)

/-- [rime::audit::fold_poly]:
    Source: 'rime/src/audit.rs' -/
@[reducible]
def _root_.rime.audit.fold_poly
  (x : Array Std.I32 256#usize) (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  audit.fold_poly_loop { start := 0#usize, «end» := 256#usize } x out

/-- [rime::audit::fold]: loop body 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop_body]
def _root_.rime.audit.fold_loop.body
  (z : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize z l
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out l
    let a2 ← audit.fold_poly a a1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime::audit::fold]: loop 0:
    Source: 'rime/src/audit.rs' -/
@[rust_loop]
def _root_.rime.audit.fold_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice (Array Std.I32 256#usize))
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => audit.fold_loop.body z iter1 out1)
    (iter, out)

/-- [rime::audit::fold]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.fold
  (z : Slice (Array Std.I32 256#usize)) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let i := Slice.len z
  let v ← arith.zeros i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len z
  audit.fold_loop { start := 0#usize, «end» := i1 } z out

/-- [rime::audit::put_response]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.put_response
  (out : alloc.vec.Vec Std.U8) (z : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← audit.fold z
  let s := alloc.vec.Vec.deref w
  pack.put out s 20#u32

/-- [rime::audit::read_response]:
    Source: 'rime/src/audit.rs' -/
def _root_.rime.audit.read_response
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.I32 256#usize)) := do
  let i := Slice.len b
  let i1 ← i / 640#usize
  let v ← pack.take b 20#u32 i1
  let s := alloc.vec.Vec.deref v
  let w ← audit.fold s
  let s1 := alloc.vec.Vec.deref w
  alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
    core.clone.CloneI32) s1

end rime
