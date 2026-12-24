-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingStreams.Types
import Rust.GlazeLastingStreams.Funs.Pairs
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::draws::MOST]
    Source: 'glaze/lasting/src/draws.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.draws.MOST : Std.Usize := 46#usize

/-- [glaze_lasting::draws::weights]: loop body 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.weights_loop.body
  (out : Array moulin_mpc.ring.int192.I192 45#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array moulin_mpc.ring.int192.I192 45#usize) ×
    Std.Usize) (Array moulin_mpc.ring.int192.I192 45#usize))
  := do
  let i1 ← draws.MOST - 1#usize
  if i < i1
  then
    let i2 ← i - 1#usize
    let i3 ← Array.index_usize out i2
    let i4 ← moulin_mpc.ring.int192.I192.mul_u64 i3 7#u64
    let i5 ←
      if i = 1#usize
      then ok moulin_mpc.ring.int192.I192.ONE
      else do
           let i6 ← i - 2#usize
           Array.index_usize out i6
    let i6 ← moulin_mpc.ring.int192.I192.sub i4 i5
    let a ← Array.update out i i6
    let i7 ← i + 1#usize
    ok (cont (a, i7))
  else ok (done out)

/-- [glaze_lasting::draws::weights]: loop 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.weights_loop
  (out : Array moulin_mpc.ring.int192.I192 45#usize) (i : Std.Usize) :
  Result (Array moulin_mpc.ring.int192.I192 45#usize)
  := do
  loop
    (fun (out1, i1) => draws.weights_loop.body out1 i1)
    (out, i)

/-- [glaze_lasting::draws::weights]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.weights : Result (Array moulin_mpc.ring.int192.I192 45#usize) := do
  let out := Array.repeat 45#usize moulin_mpc.ring.int192.I192.ONE
  draws.weights_loop out 1#usize

/-- [glaze_lasting::draws::WEIGHTS]
    Source: 'glaze/lasting/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.draws.WEIGHTS : Result (Array moulin_mpc.ring.int192.I192 45#usize) :=
  draws.weights

/-- [glaze_lasting::draws::WORD]
    Source: 'glaze/lasting/src/draws.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.draws.WORD : Result moulin_core.field.Fp := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← moulin_core.field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i % i2
  let i4 ← lift (UScalar.cast .U64 i3)
  moulin_core.field.Fp.residue i4

/-- [glaze_lasting::draws::sum]: loop body 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.sum_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.ring.int192.I192) moulin_mpc.ring.int192.I192)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← draws.WEIGHTS
    let i1 ← Array.index_usize a i
    let out1 ← moulin_mpc.ring.int192.I192.add out i1
    ok (cont (iter1, out1))

/-- [glaze_lasting::draws::sum]: loop 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.sum_loop
  (iter : core.ops.range.Range Std.Usize) (out : moulin_mpc.ring.int192.I192) :
  Result moulin_mpc.ring.int192.I192
  := do
  loop
    (fun (iter1, out1) => draws.sum_loop.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::draws::sum]:
    Source: 'glaze/lasting/src/draws.rs' -/
@[reducible]
def _root_.glaze_lasting.draws.sum (chain : params.Chain) : Result moulin_mpc.ring.int192.I192 := do
  draws.sum_loop { start := 0#usize, «end» := chain.draws } chain.extra

/-- [glaze_lasting::draws::pieces]: loop body 1:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.pieces_loop0_loop0.body
  (weight : moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (parts : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some l =>
    let i ← lift (UScalar.cast .U32 l)
    let i1 ← 32#u32 * i
    let i2 ← moulin_mpc.ring.int192.I192.shr weight i1
    let i3 ← Array.index_usize i2 0#usize
    let i4 ← lift (i3 &&& 4294967295#u64)
    let a ← Array.update parts l i4
    ok (cont (iter1, a))

/-- [glaze_lasting::draws::pieces]: loop 1:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.pieces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weight : moulin_mpc.ring.int192.I192) (parts : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, parts1) => draws.pieces_loop0_loop0.body weight iter1 parts1)
    (iter, parts)

/-- [glaze_lasting::draws::pieces]: loop body 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.pieces_loop0.body
  (i : Std.Usize) (i1 : moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) (bits : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize)) × Std.U32) ((alloc.vec.Vec (Array Std.U64 4#usize)) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bits))
  | some k =>
    let weight ←
      if k < i
      then do
           let a ← draws.WEIGHTS
           Array.index_usize a k
      else ok i1
    let parts := Array.repeat 4#usize 0#u64
    let parts1 ←
      draws.pieces_loop0_loop0 { start := 0#usize, «end» := 4#usize } weight
        parts
    let i2 ← moulin_mpc.ring.int192.I192.bits weight
    let bits1 ←
      if i2 > bits
      then moulin_mpc.ring.int192.I192.bits weight
      else ok bits
    let out1 ← alloc.vec.Vec.push out parts1
    ok (cont (iter1, out1, bits1))

/-- [glaze_lasting::draws::pieces]: loop 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : moulin_mpc.ring.int192.I192)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) (bits : Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × Std.U32)
  := do
  loop
    (fun (iter1, out1, bits1) => draws.pieces_loop0.body i i1 iter1 out1 bits1)
    (iter, out, bits)

/-- [glaze_lasting::draws::pieces]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.pieces
  (chain : params.Chain) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × Std.Usize)
  := do
  let i ← moulin_mpc.ring.int192.I192.bits chain.extra
  let i1 ← lift (UScalar.cast_fromBool .Usize (i > 0#u32))
  let count ← chain.draws + i1
  let (out, bits) ←
    draws.pieces_loop0 { start := 0#usize, «end» := count } chain.draws
      chain.extra (alloc.vec.Vec.new (Array Std.U64 4#usize)) 0#u32
  let i2 ← core.num.U32.div_ceil bits 32#u32
  let i3 ← lift (UScalar.cast .Usize i2)
  ok (out, i3)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::new]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.new
  (secret : Array Std.U8 64#usize) (sid : Array Std.U8 64#usize) :
  Result draws.Draws
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let key ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let s ← lift (Array.to_slice secret)
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/draw-key") s2
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) key
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s4) ← glaze.draw.Draw.fill d s3
  let v2 := deref_mut_back1 s4
  let key1 := deref_mut_back v2
  ok key1

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::stream]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.stream
  (self : draws.Draws) («name» : Str) (number : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self
  let s1 := alloc.vec.Vec.deref v
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← core.str.Str.as_bytes «name»
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let i ← lift (UScalar.cast .U32 number)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  mldsa.keccak.Xof.finish x3

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::four]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.four
  (self : draws.Draws) («name» : Str) (number : Std.Usize) :
  Result moulin_core.hash.Four
  := do
  let a := Array.repeat 256#usize 0#u8
  let seeds ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 256#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ← draws.Draws.stream self «name» number
  let (a1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 256#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seeds
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a2 := index_mut_back s2
  let seeds1 := deref_mut_back a2
  let a3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 256#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seeds1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a3
      { «end» := 64#usize }
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
  let s5 ← moulin_core.hash.shake 136#usize s4
  let a4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 256#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seeds1
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a4
      { start := 64#usize, «end» := 128#usize }
  let s7 ← lift (Array.to_slice (Array.make 1#usize [ s6 ]))
  let s8 ← moulin_core.hash.shake 136#usize s7
  let a5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 256#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seeds1
  let s9 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a5
      { start := 128#usize, «end» := 192#usize }
  let s10 ← lift (Array.to_slice (Array.make 1#usize [ s9 ]))
  let s11 ← moulin_core.hash.shake 136#usize s10
  let a6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 256#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seeds1
  let s12 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a6
      { start := 192#usize }
  let s13 ← lift (Array.to_slice (Array.make 1#usize [ s12 ]))
  let s14 ← moulin_core.hash.shake 136#usize s13
  moulin_core.hash.Four.new (Array.make 4#usize [ s5, s8, s11, s14 ])

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop body 3:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop0_loop0_loop0.body
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize)) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let i ← Array.index_usize drawn j
    let i1 ← lift (i &&& 511#u64)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) pieces k
    let i2 ← Array.index_usize a l
    let i3 ← lift (i2 &&& 4294967295#u64)
    let term ← lift (core.num.U64.wrapping_mul i1 i3)
    let a1 ← Array.index_usize sums l
    let i4 ← Array.index_usize a1 j
    let i5 ← lift (core.num.U64.wrapping_add i4 term)
    let (a2, index_mut_back) ← Array.index_mut_usize sums l
    let a3 ← Array.update a2 j i5
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop 3:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize))
  (sums : Array (Array Std.U64 4#usize) 4#usize) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => draws.Draws.chain_loop0_loop0_loop0_loop0.body
      pieces k drawn l iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop body 2:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop0_loop0.body
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize)) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let sums1 ←
      draws.Draws.chain_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } pieces sums k drawn l
    ok (cont (iter1, sums1))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop 2:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize))
  (sums : Array (Array Std.U64 4#usize) 4#usize) (k : Std.Usize)
  (drawn : Array Std.U64 4#usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => draws.Draws.chain_loop0_loop0_loop0.body pieces k
      drawn iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop body 1:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop0.body
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize)) (used : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (scan : moulin_core.gauss.scan.Scan)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.gauss.scan.Scan × (Array (Array Std.U64 4#usize) 4#usize))
    (moulin_core.gauss.scan.Scan × (Array (Array Std.U64 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (scan, sums))
  | some k =>
    let (drawn, scan1) ← moulin_core.gauss.scan.Scan.next scan
    let sums1 ←
      draws.Draws.chain_loop0_loop0_loop0 { start := 0#usize, «end» := used }
        pieces sums k drawn
    ok (cont (iter1, scan1, sums1))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop 1:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (scan : moulin_core.gauss.scan.Scan)
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize)) (used : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (moulin_core.gauss.scan.Scan × (Array (Array Std.U64 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, scan1, sums1) => draws.Draws.chain_loop0_loop0.body pieces
      used iter1 scan1 sums1)
    (iter, scan, sums)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop body 5:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop1_loop0.body
  (first : Std.Usize) (sums : Array (Array Std.U64 4#usize) 4#usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Array.index_usize sums l
    let i ← Array.index_usize a j
    let i1 ← lift (UScalar.cast .U32 l)
    let i2 ← 32#u32 * i1
    let part ←
      moulin_mpc.ring.int192.I192.shl (Array.make 3#usize [ i, 0#u64, 0#u64 ])
        i2
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let i3 ← 4#usize * first
    let i4 ← i3 + j
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v i4
    let i6 ← moulin_mpc.ring.int192.I192.add i5 part
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let i7 ← 4#usize * first
    let i8 ← i7 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 i8
    let v2 := index_mut_back i6
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop 5:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (first : Std.Usize) (sums : Array (Array Std.U64 4#usize) 4#usize)
  (j : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => draws.Draws.chain_loop0_loop1_loop0.body first sums j
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop body 4:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop1.body
  (count : Std.Usize) (used : Std.Usize) (first : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 4#usize * first
    let i1 ← i + j
    if i1 < count
    then
      let out1 ←
        draws.Draws.chain_loop0_loop1_loop0 { start := 0#usize, «end» := used }
          out first sums j
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop 4:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.chain_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (first : Std.Usize) (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => draws.Draws.chain_loop0_loop1.body count used first
      sums iter1 out1)
    (iter, out)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop body 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.chain_loop0.body
  (count : Std.Usize) (pieces : alloc.vec.Vec (Array Std.U64 4#usize))
  (used : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (scan : moulin_core.gauss.scan.Scan)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_core.gauss.scan.Scan × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))) (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let a := Array.repeat 4#usize 0#u64
    let sums := Array.repeat 4#usize a
    let i := alloc.vec.Vec.len pieces
    let (scan1, sums1) ←
      draws.Draws.chain_loop0_loop0 { start := 0#usize, «end» := i } scan
        pieces used sums
    let out1 ←
      draws.Draws.chain_loop0_loop1 { start := 0#usize, «end» := 4#usize }
        count used out first sums1
    ok (cont (iter1, scan1, out1))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]: loop 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.chain_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (scan : moulin_core.gauss.scan.Scan)
  (pieces : alloc.vec.Vec (Array Std.U64 4#usize)) (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, scan1, out1) => draws.Draws.chain_loop0.body count pieces used
      iter1 scan1 out1)
    (iter, scan, out)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::chain]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.chain
  (self : draws.Draws) («name» : Str) (number : Std.Usize)
  (chain : params.Chain) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let f ← draws.Draws.four self «name» number
  let scan ← moulin_core.gauss.scan.Scan.new f
  let (pieces, used) ← draws.pieces chain
  let i ← draws.sum chain
  let i1 ← moulin_mpc.ring.int192.I192.mul_u64 i moulin_core.gauss.scan.BIAS
  let i2 ← moulin_mpc.ring.int192.I192.negate i1
  let v ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone i2
      count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  let i3 ← core.num.Usize.div_ceil count 4#usize
  draws.Draws.chain_loop0 { start := 0#usize, «end» := i3 } count scan pieces
    used out

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::uniform_p]: loop body 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.draws.Draws.uniform_p_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (f, s1) ← pairs.draw_p s
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let v1 := index_mut_back f
    let out1 := deref_mut_back v1
    ok (cont (iter1, s1, out1))

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::uniform_p]: loop 0:
    Source: 'glaze/lasting/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_lasting.draws.Draws.uniform_p_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1, out1) => draws.Draws.uniform_p_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::uniform_p]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.uniform_p
  (self : draws.Draws) («name» : Str) (number : Std.Usize) (count : Std.Usize)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let s ← draws.Draws.stream self «name» number
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  draws.Draws.uniform_p_loop { start := 0#usize, «end» := count } s out

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::uniform_q]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.uniform_q
  (self : draws.Draws) («name» : Str) (number : Std.Usize) (count : Std.Usize)
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let s ← draws.Draws.stream self «name» number
  let v ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO count
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) out
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s2) ← zq.Zq.fill s s1
  let v2 := deref_mut_back1 s2
  ok (deref_mut_back v2)

/-- [glaze_lasting::draws::{glaze_lasting::draws::Draws}::bytes]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.Draws.bytes
  (self : draws.Draws) («name» : Str) (number : Std.Usize) (out : Slice Std.U8)
  :
  Result (Slice Std.U8)
  := do
  let s ← draws.Draws.stream self «name» number
  let (_, out1) ← mldsa.keccak.Stream.squeeze s out
  ok out1

/-- [glaze_lasting::draws::mod_p]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.mod_p
  (x : moulin_mpc.ring.int192.I192) : Result moulin_core.field.Fp := do
  let i ← Array.index_usize x 2#usize
  let f ← moulin_core.field.Fp.reduce i
  let f1 ← draws.WORD
  let i1 ← moulin_core.field.Fp.value f1
  let i2 ← moulin_mpc.ring.int192.I192.sign x
  let i3 ← core.hint.black_box i2
  let i4 ← lift (i1 &&& i3)
  let f2 ← moulin_core.field.Fp.residue i4
  let top ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
  let f3 ← draws.WORD
  let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul top f3
  let i5 ← Array.index_usize x 1#usize
  let f5 ← moulin_core.field.Fp.reduce i5
  let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f4 f5
  let f7 ← draws.WORD
  let f8 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let i6 ← Array.index_usize x 0#usize
  let f9 ← moulin_core.field.Fp.reduce i6
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 f9

/-- [glaze_lasting::draws::near]:
    Source: 'glaze/lasting/src/draws.rs' -/
def _root_.glaze_lasting.draws.near
  (x : moulin_mpc.ring.int192.I192) (y : moulin_core.field.Fp) :
  Result moulin_mpc.ring.int192.I192
  := do
  let f ← draws.mod_p x
  let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub y f
  let i ← moulin_core.field.Fp.centred f1
  let i1 ← moulin_mpc.ring.int192.I192.from_i64 i
  moulin_mpc.ring.int192.I192.add x i1

end glaze_lasting
