-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingTransfers.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::links::pair_name]:
    Source: 'glaze/lasting/src/setup/links.rs' -/
def _root_.glaze_lasting.setup.links.pair_name
  (sid : Array Std.U8 64#usize) (a : Std.Usize) (b : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let numbers ←
    if a < b
    then
      do
      let i ← lift (UScalar.cast .U8 a)
      let i1 ← lift (UScalar.cast .U8 b)
      ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
    else
      do
      let i ← lift (UScalar.cast .U8 b)
      let i1 ← lift (UScalar.cast .U8 a)
      ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
  let out := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice numbers)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/pair-sid") s2
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← glaze.draw.Draw.fill d s3
  ok (to_slice_mut_back s4)

/-- [glaze_lasting::setup::links::pad]: loop body 0:
    Source: 'glaze/lasting/src/setup/links.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.links.pad_loop.body
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) pad
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← Slice.index_usize bytes i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update bytes i i3
    ok (cont (iter1, s))

/-- [glaze_lasting::setup::links::pad]: loop 0:
    Source: 'glaze/lasting/src/setup/links.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.links.pad_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => setup.links.pad_loop.body pad iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting::setup::links::pad]:
    Source: 'glaze/lasting/src/setup/links.rs' -/
def _root_.glaze_lasting.setup.links.pad
  (pairs1 : pairs.Pairs) («name» : Array Std.U8 64#usize) (other : Std.Usize)
  (way : Array Std.Usize 2#usize) (number : Std.U8) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len bytes
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let pad ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← lift (Array.to_slice «name»)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ number ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s3 ←
    pairs.Pairs.stream pairs1 other (Rust.toStr "glaze-lasting/link-pad") way s2
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) pad
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let i1 := Slice.len bytes
  let v2 := deref_mut_back1 s5
  let pad1 := deref_mut_back v2
  setup.links.pad_loop { start := 0#usize, «end» := i1 } bytes pad1

/-- [glaze_lasting::setup::links::tag]:
    Source: 'glaze/lasting/src/setup/links.rs' -/
def _root_.glaze_lasting.setup.links.tag
  (pairs1 : pairs.Pairs) (names : Array (Array Std.U8 64#usize) 2#usize)
  (other : Std.Usize) (way : Array Std.Usize 2#usize) (number : Std.U8)
  (bytes : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let a ← Array.index_usize names 0#usize
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ number ]))
  let a1 ← Array.index_usize names 1#usize
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, bytes ]))
  let s4 ←
    pairs.Pairs.stream pairs1 other (Rust.toStr "glaze-lasting/link-tag") way s3
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  ok (to_slice_mut_back s6)

/-- [glaze_lasting::setup::links::seal]:
    Source: 'glaze/lasting/src/setup/links.rs' -/
def _root_.glaze_lasting.setup.links.seal
  (pairs1 : pairs.Pairs) (sid : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) (other : Std.Usize) (number : Std.U8)
  (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← pairs.Pairs.party pairs1
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      pairs1.set other
  let i2 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 0#usize
  let i3 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 1#usize
  let «name» ← setup.links.pair_name sid i2 i3
  let i4 := Slice.len message
  let i5 ← i4 + pairs.TAG
  let out := alloc.vec.Vec.with_capacity Std.U8 i5
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out message
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s1 ←
    setup.links.pad pairs1 «name» other (Array.make 2#usize [ i, i1 ]) number s
  let out2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref out2
  let made ←
    setup.links.tag pairs1 (Array.make 2#usize [ «name», digest ]) other
      (Array.make 2#usize [ i, i1 ]) number s2
  let s3 ← lift (Array.to_slice made)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let s4 := alloc.vec.Vec.deref out3
  ct.open_slice core.marker.CopyU8 s4
  ok out3

/-- [glaze_lasting::setup::links::open]:
    Source: 'glaze/lasting/src/setup/links.rs' -/
def _root_.glaze_lasting.setup.links.open
  (pairs1 : pairs.Pairs) (sid : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) (other : Std.Usize) (number : Std.U8)
  (bytes : Slice Std.U8) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      pairs1.set other
  let i1 ← pairs.Pairs.party pairs1
  let i2 := Slice.len bytes
  let o ← lift (Usize.checked_sub i2 pairs.TAG)
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 0#usize
    let i4 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) 1#usize
    let «name» ← setup.links.pair_name sid i3 i4
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := val }
    let due ←
      setup.links.tag pairs1 (Array.make 2#usize [ «name», digest ]) other
        (Array.make 2#usize [ i, i1 ]) number s
    let s1 ← lift (Array.to_slice due)
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := val }
    let b ← moulin_mpc.channel.same s1 s2
    if b
    then
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := val }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let out ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out
      let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s5 ←
        setup.links.pad pairs1 «name» other (Array.make 2#usize [ i, i1 ])
          number s4
      let v2 := deref_mut_back1 s5
      let out1 := deref_mut_back v2
      ok (some out1)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) residual

end glaze_lasting
