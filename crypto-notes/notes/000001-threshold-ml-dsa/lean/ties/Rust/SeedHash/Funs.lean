-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_hash

/-- [varve::field::P]
    Source: 'varve/src/field.rs' -/
@[global_simps, irreducible] def _root_.varve_hash.field.P : Std.U32 := 3329#u32

/-- [varve::hash::start]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.start
  (label : Slice Std.U8) (first : Slice Std.U8) : Result mldsa.keccak.Xof := do
  let x ← mldsa.keccak.Xof.labelled label
  mldsa.keccak.Xof.with x first

/-- [varve::hash::bytes]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.bytes
  (N : Std.Usize) (h : mldsa.keccak.Xof) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let stream ← mldsa.keccak.Xof.finish h
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← mldsa.keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [varve::hash::keep]: loop body 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop_body]
def _root_.varve_hash.hash.keep_loop.body
  (b : Array Std.U8 24#usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Array.index_usize b i1
    let x ← lift (UScalar.cast .U16 i2)
    let i3 ← 3#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize b i4
    let y ← lift (UScalar.cast .U16 i5)
    let i6 ← 3#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Array.index_usize b i7
    let z ← lift (UScalar.cast .U16 i8)
    let i9 ← lift (y &&& 15#u16)
    let i10 ← i9 <<< 8#i32
    let first ← lift (x ||| i10)
    let i11 ← y >>> 4#i32
    let i12 ← z <<< 4#i32
    let second ← lift (i11 ||| i12)
    let i13 ← lift (UScalar.cast .U32 first)
    let b1 ← ct.open core.core.marker.CopyBool (i13 < field.P)
    let (out1, iter2) ←
      if b1
      then
        do
        let i14 := alloc.vec.Vec.len out
        let v ← if i14 < n
                then alloc.vec.Vec.push out first
                else ok out
        ok (v, iter1)
      else ok (out, iter1)
    let i14 ← lift (UScalar.cast .U32 second)
    let b2 ← ct.open core.core.marker.CopyBool (i14 < field.P)
    if b2
    then
      let i15 := alloc.vec.Vec.len out1
      if i15 < n
      then let out2 ← alloc.vec.Vec.push out1 second
           ok (cont (iter2, out2))
      else ok (cont (iter2, out1))
    else ok (cont (iter2, out1))

/-- [varve::hash::keep]: loop 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop]
def _root_.varve_hash.hash.keep_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 24#usize)
  (n : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => hash.keep_loop.body b n iter1 out1)
    (iter, out)

/-- [varve::hash::keep]:
    Source: 'varve/src/hash.rs' -/
@[reducible]
def _root_.varve_hash.hash.keep
  (b : Array Std.U8 24#usize) (n : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  hash.keep_loop { start := 0#usize, «end» := 8#usize } b n out

/-- [varve::hash::values]: loop body 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop_body]
def _root_.varve_hash.hash.values_loop.body
  (n : Std.Usize) (out : alloc.vec.Vec Std.U16) (stream : mldsa.keccak.Stream)
  :
  Result (ControlFlow ((alloc.vec.Vec Std.U16) × mldsa.keccak.Stream)
    (alloc.vec.Vec Std.U16))
  := do
  let i := alloc.vec.Vec.len out
  if i < n
  then
    let b := Array.repeat 24#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let out1 ← hash.keep b1 n out
    ok (cont (out1, stream1))
  else ok (done out)

/-- [varve::hash::values]: loop 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop]
def _root_.varve_hash.hash.values_loop
  (n : Std.Usize) (out : alloc.vec.Vec Std.U16) (stream : mldsa.keccak.Stream)
  :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (out1, stream1) => hash.values_loop.body n out1 stream1)
    (out, stream)

/-- [varve::hash::values]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.values
  (h : mldsa.keccak.Xof) (n : Std.Usize) : Result (alloc.vec.Vec Std.U16) := do
  let out := alloc.vec.Vec.with_capacity Std.U16 n
  let stream ← mldsa.keccak.Xof.finish h
  hash.values_loop n out stream

/-- [varve::hash::draw]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.draw
  (seed : Array Std.U8 32#usize) (owner : Std.U8)
  (context : Array Std.U8 48#usize) (purpose : Std.U8) (index : Std.U16) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let s1 ← lift (Array.to_slice context)
  let x ← hash.start s s1
  let i ← lift (UScalar.cast .U8 index)
  let i1 ← index >>> 8#i32
  let i2 ← lift (UScalar.cast .U8 i1)
  let s2 ← lift (Array.to_slice (Array.make 4#usize [ owner, purpose, i, i2 ]))
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice seed)
  mldsa.keccak.Xof.with x1 s3

/-- [varve::hash::draw_key]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.draw_key
  (seed : Array Std.U8 32#usize) (owner : Std.U8)
  (context : Array Std.U8 48#usize) (purpose : Std.U8) (index : Std.U16) :
  Result (Array Std.U8 32#usize)
  := do
  let x ← hash.draw seed owner context purpose index
  hash.bytes 32#usize x

/-- [varve::hash::draw_wide]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.draw_wide
  (seed : Array Std.U8 32#usize) (owner : Std.U8)
  (context : Array Std.U8 48#usize) (purpose : Std.U8) (index : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← hash.draw seed owner context purpose index
  hash.bytes 64#usize x

/-- [varve::hash::draw_values]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.draw_values
  (seed : Array Std.U8 32#usize) (owner : Std.U8)
  (context : Array Std.U8 48#usize) (purpose : Std.U8) (index : Std.U16)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let x ← hash.draw seed owner context purpose index
  hash.values x n

/-- [varve::hash::sid]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.sid
  («name» : Array Std.U8 32#usize) (committee : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice «name»)
  let x ← hash.start s s1
  let x1 ← mldsa.keccak.Xof.with x committee
  hash.bytes 48#usize x1

/-- [varve::hash::kem_seed]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.kem_seed
  (secret : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 107#u8, 101#u8, 109#u8
        ]))
  let s1 ← lift (Array.to_slice secret)
  let x ← hash.start s s1
  hash.bytes 64#usize x

/-- [varve::hash::own]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.own
  (secret : Array Std.U8 64#usize) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 111#u8, 119#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice secret)
  let x ← hash.start s s1
  hash.bytes 32#usize x

/-- [varve::hash::process]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.process
  (owner : Std.U8) (secret : Array Std.U8 64#usize)
  (fresh : Array Std.U8 32#usize) (context : Array Std.U8 48#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 112#u8, 114#u8, 111#u8, 99#u8, 101#u8, 115#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice context)
  let x ← hash.start s s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ owner ]))
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice secret)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  let s4 ← lift (Array.to_slice fresh)
  let x3 ← mldsa.keccak.Xof.with x2 s4
  hash.bytes 32#usize x3

/-- [varve::hash::run]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.run
  (context : Array Std.U8 48#usize) (joins : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 114#u8, 117#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice context)
  let x ← hash.start s s1
  let x1 ← mldsa.keccak.Xof.with x joins
  hash.bytes 48#usize x1

/-- [varve::hash::part]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.part (part : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 112#u8, 97#u8, 114#u8, 116#u8
        ]))
  let x ← hash.start s part
  hash.bytes 48#usize x

/-- [varve::hash::post]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.post
  (run : Array Std.U8 48#usize) (sender : Std.U8) (head : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 112#u8, 111#u8, 115#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice run)
  let x ← hash.start s s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ sender ]))
  let x1 ← mldsa.keccak.Xof.with x s2
  let x2 ← mldsa.keccak.Xof.with x1 head
  hash.bytes 48#usize x2

/-- [varve::hash::stream]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.stream
  (run : Array Std.U8 48#usize) (kind : Std.U8) (dealer : Std.U8)
  («to» : Std.U8) (key : Array Std.U8 32#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 115#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8
        ]))
  let s1 ← lift (Array.to_slice run)
  let x ← hash.start s s1
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ kind, dealer, «to» ]))
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice key)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  hash.values x2 n

/-- [varve::hash::weigh]: loop body 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop_body]
def _root_.varve_hash.hash.weigh_loop.body
  (parts : Slice (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (h : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some j =>
    let a ← Slice.index_usize parts j
    let s ← lift (Array.to_slice a)
    let h1 ← mldsa.keccak.Xof.absorb h s
    ok (cont (iter1, h1))

/-- [varve::hash::weigh]: loop 0:
    Source: 'varve/src/hash.rs' -/
@[rust_loop]
def _root_.varve_hash.hash.weigh_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Array Std.U8 48#usize)) (h : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, h1) => hash.weigh_loop.body parts iter1 h1)
    (iter, h)

/-- [varve::hash::weigh]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.weigh
  (run : Array Std.U8 48#usize) (kind : Std.U8) (dealer : Std.U8)
  (parts : Slice (Array Std.U8 48#usize)) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 119#u8, 101#u8, 105#u8, 103#u8, 104#u8
        ]))
  let s1 ← lift (Array.to_slice run)
  let x ← hash.start s s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ kind, dealer ]))
  let h ← mldsa.keccak.Xof.with x s2
  let i := Slice.len parts
  let h1 ← hash.weigh_loop { start := 0#usize, «end» := i } parts h
  hash.values h1 n

/-- [varve::hash::counted]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.counted
  (run : Array Std.U8 48#usize) (posts : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 99#u8, 111#u8, 117#u8, 110#u8, 116#u8, 101#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice run)
  let x ← hash.start s s1
  let x1 ← mldsa.keccak.Xof.with x posts
  hash.bytes 48#usize x1

/-- [varve::hash::listed]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.listed
  (context : Array Std.U8 48#usize) (files : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 108#u8, 105#u8, 115#u8, 116#u8, 101#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice context)
  let x ← hash.start s s1
  let x1 ← mldsa.keccak.Xof.with x files
  hash.bytes 48#usize x1

/-- [varve::hash::address]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.address
  (label : Slice Std.U8) (run : Array Std.U8 48#usize) (u : Std.U32)
  (j : Std.U8) (h : Std.U8) :
  Result mldsa.keccak.Xof
  := do
  let s ← lift (Array.to_slice run)
  let x ← hash.start label s
  let a ← lift (core.num.U32.to_le_bytes u)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ j, h ]))
  mldsa.keccak.Xof.with x1 s2

/-- [varve::hash::key]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.key
  (run : Array Std.U8 48#usize) (u : Std.U32) (j : Std.U8) (h : Std.U8)
  (secret : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let x ← hash.address s run u j h
  let s1 ← lift (Array.to_slice secret)
  let x1 ← mldsa.keccak.Xof.with x s1
  hash.bytes 32#usize x1

/-- [varve::hash::pad]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.pad
  (run : Array Std.U8 48#usize) (u : Std.U32) (j : Std.U8) (h : Std.U8)
  (key : Array Std.U8 32#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 112#u8, 97#u8, 100#u8
        ]))
  let x ← hash.address s run u j h
  let s1 ← lift (Array.to_slice key)
  let x1 ← mldsa.keccak.Xof.with x s1
  hash.values x1 n

/-- [varve::hash::seed]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.seed
  (run : Array Std.U8 48#usize) (view : Std.U64) (head : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice run)
  let x ← hash.start s s1
  let a ← lift (core.num.U64.to_le_bytes view)
  let s2 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s2
  let x2 ← mldsa.keccak.Xof.with x1 head
  hash.bytes 32#usize x2

/-- [varve::hash::capsules]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.capsules
  (capsules : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 99#u8, 97#u8, 112#u8, 115#u8, 117#u8, 108#u8, 101#u8,
        115#u8
        ]))
  let x ← hash.start s capsules
  hash.bytes 48#usize x

/-- [varve::hash::leaf]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.leaf
  (run : Array Std.U8 48#usize) (u : Std.U32) (row : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let s1 ← lift (Array.to_slice run)
  let x ← hash.start s s1
  let a ← lift (core.num.U32.to_le_bytes u)
  let s2 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s2
  let x2 ← mldsa.keccak.Xof.with x1 row
  hash.bytes 48#usize x2

/-- [varve::hash::node]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.node
  (left : Array Std.U8 48#usize) (right : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 110#u8, 111#u8, 100#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice left)
  let x ← hash.start s s1
  let s2 ← lift (Array.to_slice right)
  let x1 ← mldsa.keccak.Xof.with x s2
  hash.bytes 48#usize x1

/-- [varve::hash::root]:
    Source: 'varve/src/hash.rs' -/
def _root_.varve_hash.hash.root
  (head : Slice Std.U8) (top : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 47#u8, 116#u8, 97#u8, 98#u8, 108#u8, 101#u8
        ]))
  let x ← hash.start s head
  let s1 ← lift (Array.to_slice top)
  let x1 ← mldsa.keccak.Xof.with x s1
  hash.bytes 48#usize x1

end varve_hash
