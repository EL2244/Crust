-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::hash::absorb]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.absorb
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
    hash.absorb x1 parts i1
  else ok x
partial_fixpoint

/-- [seed_engine::hash::oracle]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.oracle
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  let s ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← hash.absorb x parts 0#usize
  mldsa.keccak.Xof.finish x1

/-- [seed_engine::hash::digest]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.digest
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← hash.oracle label parts
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [seed_engine::hash::residues]: loop body 1:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop_body]
def _root_.seed_engine.hash.residues_loop0_loop0.body
  (bytes : Array Std.U8 408#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.U32) ((Slice Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Array.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Array.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Array.index_usize bytes i11
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← lift (i13 &&& 127#u32)
    let i15 ← i14 <<< 16#i32
    let x ← lift (i9 ||| i15)
    let i16 ← «at» + i
    let s ← Slice.update out i16 x
    let i17 ← mldsa.ring.Q - 1#u32
    let i18 ← lift (core.num.U32.wrapping_sub i17 x)
    let over1 ← lift («over» ||| i18)
    ok (cont (iter1, s, over1))

/-- [seed_engine::hash::residues]: loop 1:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop]
def _root_.seed_engine.hash.residues_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (bytes : Array Std.U8 408#usize) («at» : Std.Usize) («over» : Std.U32) :
  Result ((Slice Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, over1) => hash.residues_loop0_loop0.body bytes «at»
      iter1 out1 over1)
    (iter, out, «over»)

/-- [seed_engine::hash::residues]: loop body 2:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop_body]
def _root_.seed_engine.hash.residues_loop0_loop1.body
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.Usize) ((Slice Std.U32) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some i =>
    let i1 ← «from» + i
    let x ← Slice.index_usize out i1
    let s ← Slice.update out «at» x
    let i2 ← lift (core.num.U32.wrapping_sub x mldsa.ring.Q)
    let i3 ← i2 >>> 31#i32
    let i4 ← ct.open core.marker.CopyU32 i3
    let i5 ← lift (UScalar.cast .Usize i4)
    let at1 ← «at» + i5
    ok (cont (iter1, s, at1))

/-- [seed_engine::hash::residues]: loop 2:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop]
def _root_.seed_engine.hash.residues_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  («at» : Std.Usize) («from» : Std.Usize) :
  Result ((Slice Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => hash.residues_loop0_loop1.body «from» iter1 out1
      at1)
    (iter, out, «at»)

/-- [seed_engine::hash::residues]: loop body 0:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop_body]
def _root_.seed_engine.hash.residues_loop0.body
  (s : mldsa.keccak.Stream) (out : Slice Std.U32)
  (bytes : Array Std.U8 408#usize) («at» : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Slice Std.U32) × (Array Std.U8
    408#usize) × Std.Usize) (mldsa.keccak.Stream × (Slice Std.U32) × (Array
    Std.U8 408#usize)))
  := do
  let i := Slice.len out
  if «at» < i
  then
    let i1 := Slice.len out
    let i2 ← i1 - «at»
    let count ←
      if i2 < 136#usize
      then let i3 := Slice.len out
           i3 - «at»
      else ok 136#usize
    let i3 ← 3#usize * count
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := i3 }
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let bytes1 := index_mut_back s3
    let (out1, «over») ←
      hash.residues_loop0_loop0 { start := 0#usize, «end» := count } out bytes1
        «at» 0#u32
    let i4 ← «over» >>> 31#i32
    let i5 ← ct.open core.marker.CopyU32 i4
    if i5 = 0#u32
    then let at1 ← «at» + count
         ok (cont (s2, out1, bytes1, at1))
    else
      let (out2, at1) ←
        hash.residues_loop0_loop1 { start := 0#usize, «end» := count } out1
          «at» «at»
      ok (cont (s2, out2, bytes1, at1))
  else ok (done (s, out, bytes))

/-- [seed_engine::hash::residues]: loop 0:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop]
def _root_.seed_engine.hash.residues_loop0
  (s : mldsa.keccak.Stream) (out : Slice Std.U32)
  (bytes : Array Std.U8 408#usize) («at» : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U32) × (Array Std.U8 408#usize))
  := do
  loop
    (fun (s1, out1, bytes1, at1) => hash.residues_loop0.body s1 out1 bytes1
      at1)
    (s, out, bytes, «at»)

/-- [seed_engine::hash::residues]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.residues
  (s : mldsa.keccak.Stream) (out : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let bytes := Array.repeat 408#usize 0#u8
  let (s1, out1, bytes1) ← hash.residues_loop0 s out bytes 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (s1, out1)

/-- [seed_engine::hash::end]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.end
  (label : Str) (b : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref b
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let «end» ← hash.digest label s1
  let s2 ← lift (Array.to_slice «end»)
  let b1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b s2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) «end»
  ok b1

/-- [seed_engine::hash::same]: loop body 0:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop_body]
def _root_.seed_engine.hash.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (differs : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let differs1 ← lift (differs ||| i3)
    ok (cont (iter1, differs1))

/-- [seed_engine::hash::same]: loop 0:
    Source: 'seed-engine/src/hash.rs' -/
@[rust_loop]
def _root_.seed_engine.hash.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (differs : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differs1) => hash.same_loop.body a b iter1 differs1)
    (iter, differs)

/-- [seed_engine::hash::same]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  let differs ← lift (UScalar.cast_fromBool .U8 (i != i1))
  let i2 := Slice.len a
  let i3 := Slice.len b
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i3
  let differs1 ← hash.same_loop { start := 0#usize, «end» := i4 } a b differs
  ct.open core.core.marker.CopyBool (differs1 = 0#u8)

/-- [seed_engine::hash::whole]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.whole
  (label : Str) (b : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := Slice.len b
  if i < 64#usize
  then ok none
  else
    let i1 := Slice.len b
    let len ← i1 - 64#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := len }
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let «end» ← hash.digest label s1
    let s2 ← lift (Array.to_slice «end»)
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := len }
    let good ← hash.same s2 s3
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) «end»
    if good
    then ok (some len)
    else ok none

/-- [seed_engine::hash::prf]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.prf
  (key : Array Std.U8 32#usize) (label : Str) (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice key)
  let s1 ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let x1 ← hash.absorb x parts 0#usize
  mldsa.keccak.Xof.finish_kmac_xof x1

/-- [seed_engine::hash::short]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.short
  (key : Array Std.U8 32#usize) (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← hash.prf key label parts
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [seed_engine::hash::close]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.close
  (x : mldsa.keccak.Xof) :
  Result ((Array Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  let coins ← mldsa.keccak.Xof.finish x
  let g := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut g)
  let (coins1, s1) ← mldsa.keccak.Stream.squeeze coins s
  let g1 := to_slice_mut_back s1
  ok (g1, coins1)

/-- [seed_engine::hash::chain]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.chain
  (r : Std.Usize) (before : Array Std.U8 64#usize) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8, 105#u8,
        110#u8, 101#u8, 47#u8, 99#u8, 104#u8, 97#u8, 105#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let i ← lift (UScalar.cast .U16 r)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice before)
  mldsa.keccak.Xof.with x1 s2

/-- [seed_engine::hash::part]:
    Source: 'seed-engine/src/hash.rs' -/
def _root_.seed_engine.hash.part
  (r : Std.Usize) (before : Array Std.U8 64#usize) (i : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8, 105#u8,
        110#u8, 101#u8, 47#u8, 112#u8, 97#u8, 114#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let i1 ← lift (UScalar.cast .U16 r)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice before)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let i2 ← lift (UScalar.cast .U8 i)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  mldsa.keccak.Xof.with x2 s3

end seed_engine
