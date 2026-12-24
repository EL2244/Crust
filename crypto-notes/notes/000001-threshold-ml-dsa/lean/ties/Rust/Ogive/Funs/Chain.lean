-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Keeper
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.List
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Response
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Switch
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Keep
import Rust.Std.Extra.NegByte
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::chain::key]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.key
  (form : params.Form) (link1 : Array Std.U8 32#usize)
  (d : Array Std.U8 64#usize) (k : Std.Usize) (b : Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 121#u8 ]))
  let f ← frame.h form s
  let s1 ← lift (Array.to_slice link1)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice d)
  let f2 ← frame.Framed.part f1 s2
  let i ← lift (UScalar.cast .U16 k)
  let f3 ← frame.Framed.word f2 i
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ b ]))
  let f4 ← frame.Framed.part f3 s3
  frame.Framed.secret 32#usize f4

/-- [ogive::chain::start]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.start
  (form : params.Form) (link1 : Array Std.U8 32#usize)
  (d : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 116#u8, 97#u8, 114#u8, 116#u8 ]))
  let f ← frame.h form s
  let s1 ← lift (Array.to_slice link1)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice d)
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.secret 32#usize f2

/-- [ogive::chain::begin]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.begin
  (form : params.Form) (d : Array Std.U8 64#usize) (group1 : Std.U16)
  (values : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let b ← switch.kept switch.Rule.Start
  if b
  then
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 98#u8, 101#u8, 103#u8, 105#u8, 110#u8 ]))
    let f ← frame.h form s
    let s1 ← lift (Array.to_slice d)
    let f1 ← frame.Framed.part f s1
    let f2 ← frame.Framed.word f1 group1
    let f3 ← frame.Framed.part f2 values
    frame.Framed.secret 64#usize f3
  else
    let a := Array.repeat 64#usize 0#u8
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [ogive::chain::next]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.next
  (form : params.Form) (ch : Array Std.U8 64#usize) (flag : Std.U8)
  (keys : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 104#u8, 97#u8, 105#u8, 110#u8 ]))
  let f ← frame.h form s
  let s1 ← lift (Array.to_slice ch)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ flag ]))
  let f2 ← frame.Framed.part f1 s2
  let b ← switch.kept switch.Rule.Both
  let i ← if b
          then ok 64#usize
          else ok 32#usize
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) keys { «end» := i }
  let f3 ← frame.Framed.part f2 s3
  frame.Framed.secret 64#usize f3

/-- [ogive::chain::owned]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.owned (taken : Slice Std.U8) : Result (Slice Std.U8) := do
  let b ← switch.kept switch.Rule.Owned
  let i ← if b
          then ok 32#usize
          else ok 0#usize
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) taken { «end» := i }

/-- [ogive::chain::body_pad]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.body_pad
  (form : params.Form) (ch : Array Std.U8 64#usize) (j : Std.U16)
  (taken : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 33#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 98#u8, 111#u8, 100#u8, 121#u8 ]))
  let f ← frame.h form s
  let s1 ← lift (Array.to_slice ch)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let s2 ← chain.owned taken
  let f3 ← frame.Framed.part f2 s2
  frame.Framed.secret 33#usize f3

/-- [ogive::chain::show]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.show
  (form : params.Form) (ch : Array Std.U8 64#usize) (keys : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 104#u8, 111#u8, 119#u8 ]))
  let f ← frame.h form s
  let b ← switch.kept switch.Rule.Live
  let i ← if b
          then ok 64#usize
          else ok 0#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) ch { «end» := i }
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 keys
  frame.Framed.secret 32#usize f2

/-- [ogive::chain::slot_pad]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.slot_pad
  (form : params.Form) (ch : Array Std.U8 64#usize)
  («show» : Array Std.U8 32#usize) (j : Std.U16) (taken : Slice Std.U8) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 108#u8, 111#u8, 116#u8 ]))
  let f ← frame.h form s
  let s1 ← lift (Array.to_slice ch)
  let f1 ← frame.Framed.part f s1
  let b ← switch.kept switch.Rule.Lock
  let i ← if b
          then ok 32#usize
          else ok 0#usize
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) «show»
      { «end» := i }
  let x ← frame.Framed.part f1 s2
  let f2 ← frame.Framed.word x j
  let s3 ← chain.owned taken
  let f3 ← frame.Framed.part f2 s3
  let i1 ← params.PART
  frame.Framed.stream f3 i1

/-- [ogive::chain::far_keys]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.far_keys
  (form : params.Form) (x : chain.Chain) (d : Array Std.U8 64#usize)
  (k : Std.Usize) (b : Std.U8) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 32#usize }
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
      (Array Std.U8 32#usize))) x.far 0#usize
  let w1 ← chain.key form w d k b
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a1
      { start := 32#usize }
  let w2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
      (Array Std.U8 32#usize))) x.far 1#usize
  let w3 ← chain.key form w2 d k b
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w3 ()
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let a2 := index_mut_back1 s5
  ok a2

/-- [ogive::chain::spread]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.spread (bit : Std.U8) : Result Std.U8 := do
  let i ← core.num.U8.wrapping_neg bit
  core.hint.black_box i

/-- [ogive::chain::choose]: loop body 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.choose_loop.body
  (mask : Std.U8) (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize out m
    let i1 ← Slice.index_usize x m
    let i2 ← lift (i ^^^ i1)
    let i3 ← lift (mask &&& i2)
    let i4 ← Slice.index_usize out m
    let i5 ← lift (i4 ^^^ i3)
    let s ← Slice.update out m i5
    ok (cont (iter1, s))

/-- [ogive::chain::choose]: loop 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.choose_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Std.U8) (x : Slice Std.U8)
  (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => chain.choose_loop.body mask x iter1 out1)
    (iter, out)

/-- [ogive::chain::choose]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.choose
  (mask : Std.U8) (x : Slice Std.U8) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len out
  chain.choose_loop { start := 0#usize, «end» := i } mask x out

/-- [ogive::chain::open_chain]: loop body 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.open_chain_loop0.body
  (g : group.Group) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (own : link.Link) (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : chain.Chain) (a1 : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × chain.Chain × (Array
    Std.U8 32#usize)) (chain.Chain × (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, a1))
  | some m =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 108#u8, 105#u8, 110#u8, 107#u8 ]))
    let f ← link.Link.stream own s
    let i ← lift (first ^^^ 2#usize)
    let i1 ← i + m
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v i1
    let f1 ← frame.Framed.word f i2
    let w ← frame.Framed.secret 32#usize f1
    let v1 ← alloc.vec.Vec.push c.far w
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (Array Std.U8 32#usize))) v1 m
    let w2 ← chain.across g.terms.form w1 a
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w2 ()
    let s3 ← wipe.xor s1 s2
    let a2 := index_mut_back s3
    ok (cont (iter1, { c with far := v1 }, a2))

/-- [ogive::chain::open_chain]: loop 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.open_chain_loop0
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize) (c : chain.Chain)
  (own : link.Link) (first : Std.Usize) (a1 : Array Std.U8 32#usize) :
  Result (chain.Chain × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, c1, a2) => chain.open_chain_loop0.body g v a own first iter1
      c1 a2)
    (iter, c, a1)

/-- [ogive::chain::open_chain]: loop body 1:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.open_chain_loop1.body
  (v : alloc.vec.Vec Std.U16) (d : Array Std.U8 64#usize) (own : link.Link)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some m =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 109#u8, 97#u8, 116#u8, 101#u8 ]))
    let f ← link.Link.stream own s
    let s1 ← lift (Array.to_slice d)
    let f1 ← frame.Framed.part f s1
    let i ← first + m
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v i
    let f2 ← frame.Framed.word f1 i1
    let w ← frame.Framed.secret 32#usize f2
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 values s2
    ok (cont (iter1, v1))

/-- [ogive::chain::open_chain]: loop 1:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.open_chain_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (d : Array Std.U8 64#usize) (own : link.Link) (first : Std.Usize)
  (values : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, values1) => chain.open_chain_loop1.body v d own first iter1
      values1)
    (iter, values)

/-- [ogive::chain::open_chain]: loop body 2:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.open_chain_loop2.body
  (g : group.Group) (d : Array Std.U8 64#usize) (c : chain.Chain)
  (iter : core.ops.range.Range Std.Usize)
  (values : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (chain.Chain × (wipe.Wiped (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, values))
  | some m =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (Array Std.U8 32#usize))) c.far m
    let w1 ← chain.start g.terms.form w d
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 values s
    ok (cont (iter1, v))

/-- [ogive::chain::open_chain]: loop 2:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.open_chain_loop2
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (d : Array Std.U8 64#usize) (c : chain.Chain)
  (values : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (chain.Chain × (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, values1) => chain.open_chain_loop2.body g d c iter1 values1)
    (iter, values)

/-- [ogive::chain::open_chain]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.open_chain
  (g : group.Group) (pool1 : pool.Pool) (link1 : Array Std.U8 32#usize)
  (list1 : list.List) (coin : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × list.List)
  := do
  let own ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
      pool1.links 0#usize
  let first ← lift (pool1.at &&& 2#usize)
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      pool1.places first
  let piece1 ← list.half own list1.d1 i
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) piece1 ()
  let i1 ← first + 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      pool1.places i1
  let w ← list.half own list1.d1 i2
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let s2 ← wipe.xor s s1
  let a := index_mut_back s2
  let (c, a1) ←
    chain.open_chain_loop0 g { start := 0#usize, «end» := 2#usize }
      pool1.places list1.d1 list1.chain own first a
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let i3 ← 16#usize * first
  let i4 ← 16#usize * first
  let i5 ← i4 + 32#usize
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      coin { start := i3, «end» := i5 }
  let b ← wipe.same s3 s4
  if b
  then
    let s5 := alloc.vec.Vec.deref coin
    let d ← list.opened g list1.d1 s5
    let v := alloc.vec.Vec.with_capacity Std.U8 128#usize
    let values ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let values1 ←
      chain.open_chain_loop1 { start := 0#usize, «end» := 2#usize }
        pool1.places d own first values
    let (c1, values2) ←
      chain.open_chain_loop2 g { start := 0#usize, «end» := 2#usize } d c
        values1
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        pool1.places first
    let i7 ← sets.only i6
    let i8 ← first + 1#usize
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        pool1.places i8
    let i10 ← sets.only i9
    let group1 ← lift (i7 ||| i10)
    let s6 := alloc.vec.Vec.deref values2
    let w1 ← chain.begin g.terms.form d group1 s6
    let i11 ← lift (pool1.at &&& 1#usize)
    let «at» ← 32#usize * i11
    let i12 ← «at» + 32#usize
    let s7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        values2 { start := «at», «end» := i12 }
    let w2 ← chain.start g.terms.form link1 d
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w2 ()
    let v1 ← pack.join s7 s8
    ok (core.result.Result.Ok v1,
      { list1 with coin, opened := d, chain := { c1 with ch := w1 } })
  else ok (core.result.Result.Err Abort.Nobody, { list1 with chain := c })

/-- [ogive::chain::part]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.part
  (pool1 : pool.Pool) (list1 : list.List) (k : Std.Usize) (pick : group.Pick) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Attempt)
      list1.attempts k
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn)
      a.drawn 0#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      rime.parts.Vector) pool1.shares 0#usize
  let v1 ← rime.parts.times 65#u8 pick.c v
  let z ← response.respond d.y v1 1#i64
  let i ← lift (pool1.at &&& 1#usize)
  let i1 ← params.HALF_Z
  let i2 ← i1 * i
  let i3 ← lift (pool1.at &&& 1#usize)
  let i4 ← params.HALF_Z
  let i5 ← i4 * i3
  let i6 ← params.HALF_Z
  let i7 ← i5 + i6
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) z
      { start := i2, «end» := i7 }
  response.packed s

/-- [ogive::chain::flag]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.flag
  (g : group.Group) (pool1 : pool.Pool) (list1 : list.List) (k : Std.Usize)
  (pick : group.Pick) :
  Result Std.U8
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Attempt)
      list1.attempts k
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keeper.Drawn)
      a.drawn 0#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      rime.parts.Vector) pool1.shares 0#usize
  let w ← rime.parts.times 65#u8 pick.c v
  let i ← rime.parts.energy w
  let e ← rime.parts.exponent 1#u64 g.terms.row.ln_mz x.y w i
  let a1 := x.coins
  let b ← rime.parts.accept g.trials e a1
  ok (core.convert.num.FromU8Bool.from b)

/-- [ogive::chain::bodies]: loop body 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.bodies_loop0.body
  (form : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 16#usize)
  (a6 : Array Std.U8 16#usize) (a7 : Array Std.U8 64#usize)
  (a8 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (v4 : alloc.vec.Vec keeper.Attempt) (s3 : list.Step)
  (v5 : alloc.vec.Vec Std.U8) (d : Array Std.U8 64#usize) (i4 : Std.Usize)
  (s4 : stage.Stage) (c : chain.Chain) (iter : core.ops.range.Range Std.Usize)
  (picks : alloc.vec.Vec (Std.Usize × group.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × group.Pick))) (alloc.vec.Vec (Std.Usize × group.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picks)
  | some k =>
    let o1 ←
      list.List.pick
        {
          «name» := a5,
          pool := a6,
          d1 := a7,
          mu := a8,
          slots := i3,
          attempts := v4,
          step := s3,
          coin := v5,
          opened := d,
          done := i4,
          stage := s4,
          chain := c
        }
        {
          terms := { form, row := r, t := i, n := i1, team := i2, blocks := v },
          did := a,
          gid := a1,
          sid := a2,
          ids := v1,
          images := v2,
          a := m,
          pk := v3,
          tr := a3,
          «public» := pk,
          steering := s,
          sampler := s1,
          scale := s2,
          trials := a4
        } k
    match o1 with
    | none => ok (cont (iter1, picks))
    | some p =>
      let picks1 ← alloc.vec.Vec.push picks (k, p)
      ok (cont (iter1, picks1))

/-- [ogive::chain::bodies]: loop 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.bodies_loop0
  (iter : core.ops.range.Range Std.Usize) (form : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 16#usize)
  (a6 : Array Std.U8 16#usize) (a7 : Array Std.U8 64#usize)
  (a8 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (v4 : alloc.vec.Vec keeper.Attempt) (s3 : list.Step)
  (v5 : alloc.vec.Vec Std.U8) (d : Array Std.U8 64#usize) (i4 : Std.Usize)
  (s4 : stage.Stage) (c : chain.Chain)
  (picks : alloc.vec.Vec (Std.Usize × group.Pick)) :
  Result (alloc.vec.Vec (Std.Usize × group.Pick))
  := do
  loop
    (fun (iter1, picks1) => chain.bodies_loop0.body form r i i1 i2 v a a1 a2 v1
      v2 m v3 a3 pk s s1 s2 a4 a5 a6 a7 a8 i3 v4 s3 v5 d i4 s4 c iter1 picks1)
    (iter, picks)

/-- [ogive::chain::bodies]: loop body 2:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.bodies_loop1_loop0.body
  (slots : Std.Usize) (a : Array Std.U8 1#usize) (b : Std.U8)
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some t =>
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U8 t)
    let i2 ← lift (i ^^^ i1)
    let i3 ← lift (core.num.U8.wrapping_sub i2 1#u8)
    let here ← i3 >>> 7#i32
    let i4 ← lift (here &&& b)
    let i5 ← chain.spread i4
    let s := alloc.vec.Vec.deref v
    let i6 ← params.PART
    let i7 ← i6 * t
    let i8 ← slots + i7
    let i9 ← t + 1#usize
    let i10 ← params.PART
    let i11 ← i10 * i9
    let i12 ← slots + i11
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v1 { start := i8, «end» := i12 }
    let s2 ← chain.choose i5 s s1
    let v2 := index_mut_back s2
    ok (cont (iter1, v2))

/-- [ogive::chain::bodies]: loop 2:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.bodies_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 1#usize) (b : Std.U8)
  (v1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v2) => chain.bodies_loop1_loop0.body slots a b v1 iter1 v2)
    (iter, v)

/-- [ogive::chain::bodies]: loop body 1:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.bodies_loop1.body
  (g : group.Group) (pool1 : pool.Pool) (f : params.Form) (r : params.Row)
  (i : Std.U16) (i1 : Std.U16) (i2 : Std.U16) (v : alloc.vec.Vec Std.U16)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 64#usize) (i3 : Std.U16)
  (a6 : Array Std.U8 64#usize) (i4 : Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (i5 : Std.Usize) (a7 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec link.Link)
  (v6 : alloc.vec.Vec rime.parts.Vector) (i6 : Std.U16) (i7 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 32#usize))
  (w1 : wipe.Wiped (alloc.vec.Vec pool.Kit)) (i8 : Std.U16)
  (o : Option (wipe.Wiped (Array Std.U8 32#usize)))
  (a8 : Array Std.U8 32#usize) (link1 : Array Std.U8 32#usize)
  (a9 : Array Std.U8 16#usize) (a10 : Array Std.U8 16#usize)
  (a11 : Array Std.U8 64#usize) (a12 : Array Std.U8 64#usize) (w2 : Std.Usize)
  (v7 : alloc.vec.Vec keeper.Attempt) (s3 : list.Step)
  (v8 : alloc.vec.Vec Std.U8) (d : Array Std.U8 64#usize) (i9 : Std.Usize)
  (s4 : stage.Stage) (keys : Std.Usize) (slots : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : chain.Chain)
  (picks : alloc.vec.Vec (Std.Usize × group.Pick))
  (out : wipe.Wiped (alloc.vec.Vec Std.U8))
  (used : wipe.Wiped (Array Std.U8 1#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × chain.Chain ×
    (alloc.vec.Vec (Std.Usize × group.Pick)) × (wipe.Wiped (alloc.vec.Vec
    Std.U8)) × (wipe.Wiped (Array Std.U8 1#usize))) (chain.Chain × (wipe.Wiped
    (alloc.vec.Vec Std.U8))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (c, out))
  | some m1 =>
    let ((k, pick), picks1) ← alloc.vec.Vec.remove Global picks 0#usize
    let b ←
      chain.flag
        {
          terms :=
            { form := f, row := r, t := i, n := i1, team := i2, blocks := v },
          did := a,
          gid := a1,
          sid := a2,
          ids := v1,
          images := v2,
          a := m,
          pk := v3,
          tr := a3,
          «public» := pk,
          steering := s,
          sampler := s1,
          scale := s2,
          trials := a4
        }
        {
          gid := a5,
          i := i3,
          pid := a6,
          set := i4,
          places := v4,
          «at» := i5,
          toss := a7,
          links := v5,
          shares := v6,
          attempts := i6,
          next := i7,
          common := w,
          kits := w1,
          counter := i8,
          link := o,
          taken := a8
        }
        {
          «name» := a9,
          pool := a10,
          d1 := a11,
          mu := a12,
          slots := w2,
          attempts := v7,
          step := s3,
          coin := v8,
          opened := d,
          done := i9,
          stage := s4,
          chain := c
        } k pick
    let i10 ← lift (core.convert.num.FromU8Bool.from (w2 = 0#usize))
    let i11 ← Array.index_usize used 0#usize
    let i12 ← lift (UScalar.cast .U8 w2)
    let i13 ← lift (core.num.U8.wrapping_sub i11 i12)
    let i14 ← i13 >>> 7#i32
    let sent ← lift (i10 ||| i14)
    let a13 := c.ch
    let s5 ← lift (Array.to_slice a8)
    let body ← chain.body_pad g.terms.form a13 pool1.i s5
    let (s6, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) body
        { start := 1#usize }
    let w3 ← chain.key g.terms.form link1 d k b
    let s7 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w3 ()
    let s8 ← wipe.xor s6 s7
    let a14 := index_mut_back s8
    let i15 ← Array.index_usize a14 0#usize
    let i16 ← lift (i15 ^^^ b)
    let i17 ← lift (i16 &&& 1#u8)
    let i18 ← m1 % 8#usize
    let bit ← i17 <<< i18
    let i19 ← m1 / 8#usize
    let old ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) out
        i19
    let i20 ← chain.spread sent
    let i21 ← m1 % 8#usize
    let i22 ← 1#u8 <<< i21
    let i23 ← lift (i20 &&& i22)
    let i24 ← lift (old ^^^ bit)
    let i25 ← lift (i23 &&& i24)
    let i26 ← m1 / 8#usize
    let (i27, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i26
    let i28 ← lift (i27 ^^^ i25)
    let i29 ← chain.spread sent
    let s9 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a14
        { start := 1#usize }
    let v9 := index_mut_back1 i28
    let i30 ← 32#usize * m1
    let i31 ← keys + i30
    let i32 ← m1 + 1#usize
    let i33 ← 32#usize * i32
    let i34 ← keys + i33
    let (s10, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v9 { start := i31, «end» := i34 }
    let s11 ← chain.choose i29 s9 s10
    let w4 ← chain.far_keys g.terms.form c d k 1#u8
    let s12 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w4 ()
    let shown ← chain.show g.terms.form a13 s12
    if w2 > 0#usize
    then
      let s13 ← lift (Array.to_slice a8)
      let slot ← chain.slot_pad g.terms.form a13 shown pool1.i s13
      let (s14, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slot)
      let w5 ←
        chain.part
          {
            gid := a5,
            i := i3,
            pid := a6,
            set := i4,
            places := v4,
            «at» := i5,
            toss := a7,
            links := v5,
            shares := v6,
            attempts := i6,
            next := i7,
            common := w,
            kits := w1,
            counter := i8,
            link := o,
            taken := a8
          }
          {
            «name» := a9,
            pool := a10,
            d1 := a11,
            mu := a12,
            slots := w2,
            attempts := v7,
            step := s3,
            coin := v8,
            opened := d,
            done := i9,
            stage := s4,
            chain := c
          } k pick
      let s15 := alloc.vec.Vec.deref w5
      let s16 ← wipe.xor s14 s15
      let v10 := deref_mut_back s16
      let v11 := index_mut_back2 s11
      let v12 ←
        chain.bodies_loop1_loop0 { start := 0#usize, «end» := w2 } slots v11
          used b v10
      let i35 ← Array.index_usize used 0#usize
      let i36 ← lift (b &&& sent)
      let i37 ← lift (core.num.U8.wrapping_add i35 i36)
      let a15 ← Array.update used 0#usize i37
      let misses ← chain.far_keys g.terms.form c d k 0#u8
      let i38 ← chain.spread b
      let a16 := Array.repeat 64#usize 0#u8
      let i39 ← lift (~~~ i38)
      let s17 ← lift (Array.to_slice a16)
      let (s18, index_mut_back3) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) misses ()
      let s19 ← chain.choose i39 s17 s18
      let a17 := index_mut_back3 s19
      let s20 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a17 ()
      let w6 ← chain.next g.terms.form a13 b s20
      let a18 := Array.repeat 2#usize 0#u8
      let marks ←
        wipe.Wiped.new (Array.Insts.ZeroizeZeroize 2#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a18
      let a19 ← Array.update marks 0#usize b
      let a20 ← Array.update a19 1#usize sent
      let v13 ←
        alloc.vec.Vec.push c.places ({ k, pick, «show» := shown, marks := a20 }
          : chain.Place)
      ok (cont (iter1, { c with ch := w6, places := v13 }, picks1, v12, a15))
    else
      let misses ← chain.far_keys g.terms.form c d k 0#u8
      let i35 ← chain.spread b
      let a15 := Array.repeat 64#usize 0#u8
      let i36 ← lift (~~~ i35)
      let s13 ← lift (Array.to_slice a15)
      let (s14, index_mut_back3) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) misses ()
      let s15 ← chain.choose i36 s13 s14
      let a16 := index_mut_back3 s15
      let s16 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a16 ()
      let w5 ← chain.next g.terms.form a13 b s16
      let a17 := Array.repeat 2#usize 0#u8
      let marks ←
        wipe.Wiped.new (Array.Insts.ZeroizeZeroize 2#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a17
      let a18 ← Array.update marks 0#usize b
      let a19 ← Array.update a18 1#usize sent
      let v10 ←
        alloc.vec.Vec.push c.places ({ k, pick, «show» := shown, marks := a19 }
          : chain.Place)
      let v11 := index_mut_back2 s11
      ok (cont (iter1, { c with ch := w5, places := v10 }, picks1, v11, used))

/-- [ogive::chain::bodies]: loop 1:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.bodies_loop1
  (g : group.Group) (pool1 : pool.Pool) (iter : core.ops.range.Range Std.Usize)
  (f : params.Form) (r : params.Row) (i : Std.U16) (i1 : Std.U16)
  (i2 : Std.U16) (v : alloc.vec.Vec Std.U16) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (m : mldsa.ring.Matrix) (v3 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : group.Steering) (s1 : nonce.Sampler) (s2 : score.Scale)
  (a4 : Array Std.U64 64#usize) (a5 : Array Std.U8 64#usize) (i3 : Std.U16)
  (a6 : Array Std.U8 64#usize) (i4 : Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (i5 : Std.Usize) (a7 : Array Std.U8 64#usize) (v5 : alloc.vec.Vec link.Link)
  (v6 : alloc.vec.Vec rime.parts.Vector) (i6 : Std.U16) (i7 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 32#usize))
  (w1 : wipe.Wiped (alloc.vec.Vec pool.Kit)) (i8 : Std.U16)
  (o : Option (wipe.Wiped (Array Std.U8 32#usize)))
  (a8 : Array Std.U8 32#usize) (link1 : Array Std.U8 32#usize)
  (a9 : Array Std.U8 16#usize) (a10 : Array Std.U8 16#usize)
  (a11 : Array Std.U8 64#usize) (a12 : Array Std.U8 64#usize) (w2 : Std.Usize)
  (v7 : alloc.vec.Vec keeper.Attempt) (s3 : list.Step)
  (v8 : alloc.vec.Vec Std.U8) (d : Array Std.U8 64#usize) (i9 : Std.Usize)
  (s4 : stage.Stage) (c : chain.Chain)
  (picks : alloc.vec.Vec (Std.Usize × group.Pick)) (keys : Std.Usize)
  (slots : Std.Usize) (out : wipe.Wiped (alloc.vec.Vec Std.U8))
  (used : wipe.Wiped (Array Std.U8 1#usize)) :
  Result (chain.Chain × (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, c1, picks1, out1, used1) => chain.bodies_loop1.body g pool1 f
      r i i1 i2 v a a1 a2 v1 v2 m v3 a3 pk s s1 s2 a4 a5 i3 a6 i4 v4 i5 a7 v5
      v6 i6 i7 w w1 i8 o a8 link1 a9 a10 a11 a12 w2 v7 s3 v8 d i9 s4 keys slots
      iter1 c1 picks1 out1 used1)
    (iter, c, picks, out, used)

/-- [ogive::chain::bodies]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.bodies
  (g : group.Group) (pool1 : pool.Pool) (link1 : Array Std.U8 32#usize)
  (list1 : list.List) (n : Std.Usize) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × list.List)
  := do
  let i ← list1.done + n
  let picks ←
    chain.bodies_loop0 { start := list1.done, «end» := i } g.terms.form
      g.terms.row g.terms.t g.terms.n g.terms.team g.terms.blocks g.did 
      g.gid g.sid g.ids g.images g.a g.pk g.tr g.public g.steering g.sampler
      g.scale g.trials list1.name list1.pool list1.d1 list1.mu list1.slots
      list1.attempts list1.step list1.coin list1.opened list1.done list1.stage
      list1.chain (alloc.vec.Vec.new (Std.Usize × group.Pick))
  let s := alloc.vec.Vec.len picks
  let keys ← core.num.Usize.div_ceil s 8#usize
  let i1 ← core.num.Usize.div_ceil s 8#usize
  let i2 ← 32#usize * s
  let slots ← i1 + i2
  let b ← switch.kept switch.Rule.Fill
  let fill ←
    if b
    then
      do
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Link)
          pool1.links 0#usize
      let s1 ←
        lift (Array.to_slice
          (Array.make 4#usize [ 102#u8, 105#u8, 108#u8, 108#u8 ]))
      link.Link.stream l s1
    else
      do
      let s1 ←
        lift (Array.to_slice
          (Array.make 4#usize [ 102#u8, 105#u8, 108#u8, 108#u8 ]))
      frame.h g.terms.form s1
  let s1 ← lift (Array.to_slice list1.opened)
  let f ← frame.Framed.part fill s1
  let f1 ← frame.Framed.word f pool1.i
  let s2 ← lift (Array.to_slice pool1.taken)
  let s3 ← chain.owned s2
  let fill1 ← frame.Framed.part f1 s3
  let i3 ←
    if list1.slots = 0#usize
    then ok 0#usize
    else do
         let i4 ← params.PART
         let i5 ← i4 * list1.slots
         slots + i5
  let out ← frame.Framed.stream fill1 i3
  let out1 ←
    if list1.slots = 0#usize
    then
      do
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 slots
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    else ok out
  let used ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 1#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) (Array.make 1#usize [ 0#u8 ])
  let (c, out2) ←
    chain.bodies_loop1 g pool1 { start := 0#usize, «end» := s } g.terms.form
      g.terms.row g.terms.t g.terms.n g.terms.team g.terms.blocks g.did 
      g.gid g.sid g.ids g.images g.a g.pk g.tr g.public g.steering g.sampler
      g.scale g.trials pool1.gid pool1.i pool1.pid pool1.set pool1.places
      pool1.at pool1.toss pool1.links pool1.shares pool1.attempts pool1.next
      pool1.common pool1.kits pool1.counter pool1.link pool1.taken link1
      list1.name list1.pool list1.d1 list1.mu list1.slots list1.attempts
      list1.step list1.coin list1.opened list1.done list1.stage list1.chain
      picks keys slots out1 used
  let i4 ← s % 8#usize
  let out3 ←
    if i4 != 0#usize
    then
      do
      let i5 ← s % 8#usize
      let i6 ← 1#u8 <<< i5
      let i7 ← i6 - 1#u8
      let i8 ← s / 8#usize
      let (i9, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          out2 i8
      let i10 ← lift (i9 &&& i7)
      let v := index_mut_back i10
      ok v
    else ok out2
  let i5 ← list1.done + n
  ok (out3, { list1 with done := i5, chain := c })

/-- [ogive::chain::{ogive::keeper::Keeper}::flags]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.Keeper.flags
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← keeper.head request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← keeper.Keeper.take_list self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keeper.Keeper.pool self1 val1.pool
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let pool1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
            self1.pools val2
        match pool1.link with
        | none => ok (core.result.Result.Err Abort.Refused, self1)
        | some x =>
          let first ←
            list.Step.Insts.CoreCmpPartialEqStep.eq val1.step list.Step.Listed
          let r3 ← pack.Reader.new Abort.Malformed
          let (r4, r5) ← pack.Reader.skip r3 request 16#usize
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r6, r7) ← pack.Reader.byte r5 request
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let «from» ← lift (core.convert.num.FromUsizeU8.from val3)
              let (r8, r9) ← pack.Reader.byte r7 request
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let n ← lift (core.convert.num.FromUsizeU8.from val4)
                if first
                then
                  let (r10, r11) ← pack.Reader.take r9 request 64#usize
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let r12 ← pack.Reader.done r11 request
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i := alloc.vec.Vec.len val1.attempts
                      let left ← i - val1.done
                      if «from» != val1.done
                      then ok (core.result.Result.Err Abort.Refused, self1)
                      else
                        if n < 1#usize
                        then ok (core.result.Result.Err Abort.Refused, self1)
                        else
                          if n > left
                          then ok (core.result.Result.Err Abort.Refused, self1)
                          else
                            if val1.slots > 0#usize
                            then
                              let i1 := alloc.vec.Vec.len val1.attempts
                              if n != i1
                              then
                                ok (core.result.Result.Err Abort.Refused,
                                  self1)
                              else
                                let (r13, list1) ←
                                  chain.open_chain self1.s.g
                                    { pool1 with link := (some x) } x val1 val5
                                let cf8 ←
                                  core.result.Result.Insts.CoreOpsTry.branch
                                    r13
                                match cf8 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val6 =>
                                  let (w, list2) ←
                                    chain.bodies self1.s.g
                                      { pool1 with link := (some x) } x list1 n
                                  let s := alloc.vec.Vec.deref w
                                  let val7 ←
                                    alloc.vec.Vec.extend_from_slice
                                      core.clone.CloneU8 val6 s
                                  let v ←
                                    alloc.vec.Vec.push self1.lists
                                      { list2 with step := list.Step.Tested }
                                  ok (core.result.Result.Ok val7,
                                    { self1 with lists := v })
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  let r14 ←
                                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                      (alloc.vec.Vec Std.U8)
                                      (core.convert.FromSame Abort) residual
                                  ok (r14, self1)
                            else
                              let (r13, list1) ←
                                chain.open_chain self1.s.g
                                  { pool1 with link := (some x) } x val1 val5
                              let cf8 ←
                                core.result.Result.Insts.CoreOpsTry.branch r13
                              match cf8 with
                              | core.ops.control_flow.ControlFlow.Continue val6
                                =>
                                let (w, list2) ←
                                  chain.bodies self1.s.g
                                    { pool1 with link := (some x) } x list1 n
                                let s := alloc.vec.Vec.deref w
                                let val7 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 val6 s
                                let v ←
                                  alloc.vec.Vec.push self1.lists
                                    { list2 with step := list.Step.Tested }
                                ok (core.result.Result.Ok val7,
                                  { self1 with lists := v })
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r14 ←
                                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                    (alloc.vec.Vec Std.U8)
                                    (core.convert.FromSame Abort) residual
                                ok (r14, self1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r13 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      ok (r13, self1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r12 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                    ok (r12, self1)
                else
                  let (r10, r11) ← pack.Reader.take r9 request 0#usize
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let r12 ← pack.Reader.done r11 request
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r12
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let i := alloc.vec.Vec.len val1.attempts
                      let left ← i - val1.done
                      if «from» != val1.done
                      then ok (core.result.Result.Err Abort.Refused, self1)
                      else
                        if n < 1#usize
                        then ok (core.result.Result.Err Abort.Refused, self1)
                        else
                          if n > left
                          then ok (core.result.Result.Err Abort.Refused, self1)
                          else
                            if val1.slots > 0#usize
                            then
                              let i1 := alloc.vec.Vec.len val1.attempts
                              if n != i1
                              then
                                ok (core.result.Result.Err Abort.Refused,
                                  self1)
                              else
                                let (w, list1) ←
                                  chain.bodies self1.s.g
                                    { pool1 with link := (some x) } x val1 n
                                let s := alloc.vec.Vec.deref w
                                let val5 ←
                                  alloc.vec.Vec.extend_from_slice
                                    core.clone.CloneU8 (alloc.vec.Vec.new
                                    Std.U8) s
                                let v ←
                                  alloc.vec.Vec.push self1.lists
                                    { list1 with step := list.Step.Tested }
                                ok (core.result.Result.Ok val5,
                                  { self1 with lists := v })
                            else
                              let (w, list1) ←
                                chain.bodies self1.s.g
                                  { pool1 with link := (some x) } x val1 n
                              let s := alloc.vec.Vec.deref w
                              let val5 ←
                                alloc.vec.Vec.extend_from_slice
                                  core.clone.CloneU8 (alloc.vec.Vec.new Std.U8)
                                  s
                              let v ←
                                alloc.vec.Vec.push self1.lists
                                  { list1 with step := list.Step.Tested }
                              ok (core.result.Result.Ok val5,
                                { self1 with lists := v })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r13 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                          residual
                      ok (r13, self1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r12 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                        residual
                    ok (r12, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r10 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (r10, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r8, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r6, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [ogive::chain::{ogive::keeper::Keeper}::call]: loop body 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.Keeper.call_loop0.body
  (c : chain.Chain) (k : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize ((wipe.Wiped (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) × (alloc.vec.Vec
    chain.Place) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len c.places
  if «at» < i
  then
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice chain.Place)
        c.places «at»
    if p.k != k
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done (c.ch, c.far, c.places, «at»))
  else ok (done (c.ch, c.far, c.places, «at»))

/-- [ogive::chain::{ogive::keeper::Keeper}::call]: loop 0:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.Keeper.call_loop0
  (c : chain.Chain) (k : Std.Usize) («at» : Std.Usize) :
  Result ((wipe.Wiped (Array Std.U8 64#usize)) × (alloc.vec.Vec (wipe.Wiped
    (Array Std.U8 32#usize))) × (alloc.vec.Vec chain.Place) × Std.Usize)
  := do
  loop
    (fun at1 => chain.Keeper.call_loop0.body c k at1)
    «at»

/-- [ogive::chain::{ogive::keeper::Keeper}::call]: loop body 1:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop_body]
def _root_.ogive.chain.Keeper.call_loop1.body
  (request : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (Array Std.U8 32#usize)) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.U8 32#usize)) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some m =>
    let i ← Array.index_usize w m
    let i1 ← 17#usize + m
    let i2 ← Slice.index_usize request i1
    let i3 ← lift (i ^^^ i2)
    let b ← switch.kept switch.Rule.Showing
    let i4 ← lift (core.convert.num.FromU8Bool.from b)
    let i5 ← chain.spread i4
    let i6 ← lift (i3 &&& i5)
    let differ1 ← lift (differ ||| i6)
    ok (cont (iter1, w, differ1))

/-- [ogive::chain::{ogive::keeper::Keeper}::call]: loop 1:
    Source: 'ogive/src/chain.rs' -/
@[rust_loop]
def _root_.ogive.chain.Keeper.call_loop1
  (iter : core.ops.range.Range Std.Usize) (request : Slice Std.U8)
  (w : wipe.Wiped (Array Std.U8 32#usize)) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, w1, differ1) => chain.Keeper.call_loop1.body request iter1 w1
      differ1)
    (iter, w, differ)

/-- [ogive::chain::{ogive::keeper::Keeper}::call]:
    Source: 'ogive/src/chain.rs' -/
def _root_.ogive.chain.Keeper.call
  (self : keeper.Keeper) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keeper.Keeper)
  := do
  let r ← keeper.head request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self1) ← keeper.Keeper.take_list self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← keeper.Keeper.pool self1 val1.pool
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let pool1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Pool)
            self1.pools val2
        let i := Slice.len request
        if i != 49#usize
        then ok (core.result.Result.Err Abort.Malformed, self1)
        else
          let i1 ← Slice.index_usize request 16#usize
          let k ← lift (core.convert.num.FromUsizeU8.from i1)
          let (w, v, v1, «at») ← chain.Keeper.call_loop0 val1.chain k 0#usize
          let i2 := alloc.vec.Vec.len v1
          if «at» = i2
          then ok (core.result.Result.Err Abort.Refused, self1)
          else
            let x ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                chain.Place) v1 «at»
            let a := x.marks
            let i3 ← Array.index_usize a 1#usize
            let differ ← lift (i3 ^^^ 1#u8)
            let differ1 ←
              chain.Keeper.call_loop1 { start := 0#usize, «end» := 32#usize }
                request x.show differ
            let i4 ← Array.index_usize a 0#usize
            let i5 ← lift (i4 ^^^ 1#u8)
            let b ← switch.kept switch.Rule.Flag
            let i6 ← lift (core.convert.num.FromU8Bool.from b)
            let i7 ← lift (i5 &&& i6)
            let differ2 ← lift (differ1 ||| i7)
            let i8 ← core.hint.black_box differ2
            let b1 ← ct.open core.core.marker.CopyBool (i8 = 0#u8)
            if b1
            then
              let out ←
                if val1.slots = 0#usize
                then
                  do
                  let w1 ←
                    chain.part pool1
                      { val1 with chain := { ch := w, far := v, places := v1 }
                      } k x.pick
                  let s := alloc.vec.Vec.deref w1
                  alloc.slice.Slice.to_vec core.clone.CloneU8 s
                else ok (alloc.vec.Vec.new Std.U8)
              let b2 ← switch.kept switch.Rule.Mark
              let i9 ← lift (core.convert.num.FromUsizeBool.from b2)
              let i10 ← k + i9
              let (later, _) ←
                alloc.vec.Vec.split_off core.core.clone.CloneGlobal
                  val1.attempts i10
              let (v2, _) ← alloc.vec.Vec.append Global self1.free later
              ok (core.result.Result.Ok out, { self1 with free := v2 })
            else ok (core.result.Result.Err Abort.Nobody, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

end ogive
