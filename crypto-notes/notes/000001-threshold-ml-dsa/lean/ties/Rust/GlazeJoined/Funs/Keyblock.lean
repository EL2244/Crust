-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.GlazeJoined.Funs.Argument
import Rust.GlazeJoined.Funs.Form
import Rust.GlazeJoined.Funs.Range
import Rust.GlazeJoined.Funs.Relation
import Rust.GlazeJoined.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::keyblock::BOUNDS]
    Source: 'glaze/joined/src/keyblock.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.keyblock.BOUNDS : Array Std.I64 2#usize :=
  Array.make 2#usize [ 29524#i64, 364#i64 ]

/-- [glaze_joined::keyblock::FIRST]
    Source: 'glaze/joined/src/keyblock.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.keyblock.FIRST : Std.Usize := 4#usize

/-- [glaze_joined::keyblock::BITS]
    Source: 'glaze/joined/src/keyblock.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.keyblock.BITS : Result Std.Usize := do
  let i ← 127#usize * 10#usize
  16#usize + i

/-- [glaze_joined::keyblock::setup]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.setup_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some r =>
    let pairs1 ← alloc.vec.Vec.push pairs (r, r)
    ok (cont (iter1, pairs1))

/-- [glaze_joined::keyblock::setup]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.setup_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => keyblock.setup_loop.body iter1 pairs1)
    (iter, pairs)

/-- [glaze_joined::keyblock::setup]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.setup (l : form.Layout) : Result argument.Setup := do
  let pairs := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) l.key.rows
  let pairs1 ←
    keyblock.setup_loop { start := 0#usize, «end» := l.key.rows } pairs
  argument.Setup.new l.key pairs1

/-- [glaze_joined::keyblock::end]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.end (l : form.Layout) : Result Std.Usize := do
  l.key.rows * l.key.width

/-- [glaze_joined::keyblock::places]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.places
  (t : Std.Usize) : Result (Std.Usize × Std.Usize × Std.I64) := do
  if t = 0#usize
  then
    let i ← Array.index_usize keyblock.BOUNDS 0#usize
    ok (keyblock.FIRST, 16#usize, i)
  else
    let i ← keyblock.FIRST + 16#usize
    let i1 ← t - 1#usize
    let i2 ← 10#usize * i1
    let i3 ← i + i2
    let i4 ← Array.index_usize keyblock.BOUNDS 1#usize
    ok (i3, 10#usize, i4)

/-- [glaze_joined::keyblock::tie]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.tie_loop.body
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (hat : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (f, index_mut_back) ← Array.index_mut_usize out j
    let a ← Array.index_usize upsilon j
    let s ← lift (Array.to_slice a)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) hat
    let s1 := alloc.vec.Vec.deref v
    let f1 ← glaze_proof.poly.dot s s1 128#usize
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let a1 := index_mut_back f2
    ok (cont (iter1, a1))

/-- [glaze_joined::keyblock::tie]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.tie_loop
  (iter : core.ops.range.Range Std.Usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (hat : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, out1) => keyblock.tie_loop.body upsilon hat iter1 out1)
    (iter, out)

/-- [glaze_joined::keyblock::tie]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.tie
  (kappa : Array Std.I32 128#usize) (nu : Array glaze_proof.field.Fp 4#usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  let hat ← relation.kappa_hat kappa
  keyblock.tie_loop { start := 0#usize, «end» := 4#usize } upsilon hat nu

/-- [glaze_joined::keyblock::values]: loop body 1:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.values_loop0_loop0.body
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← glaze_proof.field.Fp.new i2
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let i3 ← «at» + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i3
    let v2 := index_mut_back f
    let v3 := deref_mut_back v2
    ok (cont (iter1, v3))

/-- [glaze_joined::keyblock::values]: loop 1:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) («at» : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, v1) => keyblock.values_loop0_loop0.body bits «at» iter1 v1)
    (iter, v)

/-- [glaze_joined::keyblock::values]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.values_loop0.body
  (a : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) (left : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp)) × (zeroize.Zeroizing (Array Std.U8
    16#usize)) × Std.U64) ((zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, left))
  | some t =>
    let («at», n, bound1) ← keyblock.places t
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← i1 + bound1
    let i3 ← lift (IScalar.hcast .U64 bound1)
    let i4 ← 2#u64 * i3
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bits
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := n }
    let (i5, s1) ← range.split i2 i4 s
    let left1 ← lift (left ||| i5)
    let a2 := index_mut_back s1
    let bits1 := deref_mut_back a2
    let v1 ←
      keyblock.values_loop0_loop0 { start := 0#usize, «end» := n } v bits1 «at»
    ok (cont (iter1, v1, bits1, left1))

/-- [glaze_joined::keyblock::values]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.values_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 128#usize)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (bits : zeroize.Zeroizing (Array Std.U8 16#usize)) (left : Std.U64) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64)
  := do
  loop
    (fun (iter1, v1, bits1, left1) => keyblock.values_loop0.body a iter1 v1
      bits1 left1)
    (iter, v, bits, left)

/-- [glaze_joined::keyblock::values]: loop body 2:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.values_loop1.body
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, v))
  | some «at» =>
    let (f, coins1) ← glaze_proof.hash.sample_fp coins
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 «at»
    let v2 := index_mut_back f
    let v3 := deref_mut_back v2
    ok (cont (iter1, coins1, v3))

/-- [glaze_joined::keyblock::values]: loop 2:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.values_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, v1) => keyblock.values_loop1.body iter1 coins1 v1)
    (iter, coins, v)

/-- [glaze_joined::keyblock::values]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.values
  (block : relation.Block) (coins : mldsa.keccak.Stream) :
  Result (((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Std.U64)
    × mldsa.keccak.Stream)
  := do
  let i ← keyblock.end block.layout
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let v1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) v2 { «end» := keyblock.FIRST }
  let s1 ← lift (Array.to_slice block.nu)
  let s2 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s s1
  let a := Array.repeat 16#usize 0#u8
  let bits ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let v3 := index_mut_back s2
  let v4 := deref_mut_back v3
  let (v5, left) ←
    keyblock.values_loop0 { start := 0#usize, «end» := 128#usize } block.kappa
      v4 bits 0#u64
  let i1 ← keyblock.BITS
  let i2 ← keyblock.FIRST + i1
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v5
  let i3 := alloc.vec.Vec.len v6
  let (coins1, v7) ←
    keyblock.values_loop1 { start := i2, «end» := i3 } coins v5
  ok ((v7, left), coins1)

/-- [glaze_joined::keyblock::commit]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.commit
  (block : relation.Block) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice block.context)
  let coins ← argument.coins s block.seed
  let ((v, _), coins1) ← keyblock.values block coins
  let s1 ← keyblock.setup block.layout
  let s2 ← lift (Array.to_slice block.context)
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let s3 := alloc.vec.Vec.deref v1
  let ((a, _), _) ← argument.commit s1 s2 s3 coins1
  ok a

/-- [glaze_joined::keyblock::opening]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.opening_loop.body
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (t : glaze_proof.hash.Transcript) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.hash.Transcript) glaze_proof.hash.Transcript)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let s ←
      lift (Array.to_slice
        (Array.make 7#usize [
          117#u8, 112#u8, 115#u8, 105#u8, 108#u8, 111#u8, 110#u8
          ]))
    let a ← Array.index_usize upsilon j
    let s1 ← lift (Array.to_slice a)
    let t1 ← glaze_proof.hash.Transcript.absorb_fps t s s1
    ok (cont (iter1, t1))

/-- [glaze_joined::keyblock::opening]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.opening_loop
  (iter : core.ops.range.Range Std.Usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (t : glaze_proof.hash.Transcript) :
  Result glaze_proof.hash.Transcript
  := do
  loop
    (fun (iter1, t1) => keyblock.opening_loop.body upsilon iter1 t1)
    (iter, t)

/-- [glaze_joined::keyblock::opening]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.opening
  (su : argument.Setup) (context : Slice Std.U8)
  (digest : Array Std.U8 64#usize) (binding : Array Std.U8 64#usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize) :
  Result glaze_proof.hash.Transcript
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 107#u8, 101#u8, 121#u8, 45#u8, 112#u8,
        114#u8, 111#u8, 111#u8, 102#u8
        ]))
  let t ← glaze_proof.hash.Transcript.new s
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 120#u8, 116#u8
        ]))
  let t1 ← glaze_proof.hash.Transcript.absorb t s1 context
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 98#u8, 108#u8, 111#u8, 99#u8, 107#u8 ]))
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
      { «end» := su.p.digest }
  let t2 ← glaze_proof.hash.Transcript.absorb t1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        98#u8, 105#u8, 110#u8, 100#u8, 105#u8, 110#u8, 103#u8
        ]))
  let s5 ← lift (Array.to_slice binding)
  let t3 ← glaze_proof.hash.Transcript.absorb t2 s4 s5
  let t4 ←
    keyblock.opening_loop { start := 0#usize, «end» := 4#usize } upsilon t3
  let s6 ←
    lift (Array.to_slice (Array.make 3#usize [ 116#u8, 105#u8, 101#u8 ]))
  let s7 ← lift (Array.to_slice tie)
  glaze_proof.hash.Transcript.absorb_fps t4 s6 s7

/-- [glaze_joined::keyblock::sum]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.sum_loop0.body
  (gamma : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize gamma i
    let i1 ← keyblock.FIRST + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.quad i1
    let f1 ← Slice.index_usize gamma i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f1
    let i2 ← keyblock.FIRST + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i2
    let v := index_mut_back1 f2
    let v1 := index_mut_back f
    ok (cont (iter1, { out with lin := v, quad := v1 }))

/-- [glaze_joined::keyblock::sum]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.sum_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : Slice glaze_proof.field.Fp)
  (out : argument.Sum) :
  Result argument.Sum
  := do
  loop
    (fun (iter1, out1) => keyblock.sum_loop0.body gamma iter1 out1)
    (iter, out)

/-- [glaze_joined::keyblock::sum]: loop body 2:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.sum_loop1_loop0.body
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (j : Std.Usize) (g : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some i =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) h i
    let a ← Array.index_usize upsilon j
    let f1 ← Array.index_usize a i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul g f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let h1 := index_mut_back f3
    ok (cont (iter1, h1))

/-- [glaze_joined::keyblock::sum]: loop 2:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.sum_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (h : alloc.vec.Vec glaze_proof.field.Fp) (j : Std.Usize)
  (g : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, h1) => keyblock.sum_loop1_loop0.body upsilon j g iter1 h1)
    (iter, h)

/-- [glaze_joined::keyblock::sum]: loop body 1:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.sum_loop1.body
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize)
  (gamma : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : argument.Sum) (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum ×
    (alloc.vec.Vec glaze_proof.field.Fp)) (argument.Sum × (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, h))
  | some j =>
    let i ← keyblock.BITS
    let i1 ← i + j
    let g ← Slice.index_usize gamma i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin j
    let f ← Array.index_usize tie j
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul g f
    let f2 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out.target
        f1
    let v := index_mut_back g
    let h1 ←
      keyblock.sum_loop1_loop0 { start := 0#usize, «end» := 128#usize } upsilon
        h j g
    ok (cont (iter1, { out with lin := v, target := f2 }, h1))

/-- [glaze_joined::keyblock::sum]: loop 1:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.sum_loop1
  (iter : core.ops.range.Range Std.Usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize)
  (gamma : Slice glaze_proof.field.Fp) (out : argument.Sum)
  (h : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (argument.Sum × (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, out1, h1) => keyblock.sum_loop1.body upsilon tie gamma iter1
      out1 h1)
    (iter, out, h)

/-- [glaze_joined::keyblock::sum]: loop body 4:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.sum_loop2_loop0.body
  (weight : glaze_proof.field.Fp) («at» : Std.Usize) (bound1 : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «at» + i
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) out.lin i1
    let i2 ← lift (IScalar.hcast .U64 bound1)
    let i3 ← 2#u64 * i2
    let i4 ← range.weight i3 i
    let f1 ← glaze_proof.field.Fp.new i4
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let v := index_mut_back f3
    ok (cont (iter1, { out with lin := v }))

/-- [glaze_joined::keyblock::sum]: loop 4:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.sum_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum)
  (weight : glaze_proof.field.Fp) («at» : Std.Usize) (bound1 : Std.I64) :
  Result argument.Sum
  := do
  loop
    (fun (iter1, out1) => keyblock.sum_loop2_loop0.body weight «at» bound1
      iter1 out1)
    (iter, out)

/-- [glaze_joined::keyblock::sum]: loop body 3:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.sum_loop2.body
  (w : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Sum)
    argument.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let weight ←
      if t = 0#usize
      then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) w 0#usize
      else
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) w t
        let i ← 256#usize - t
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) w i
        glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let («at», n, bound1) ← keyblock.places t
    let out1 ←
      keyblock.sum_loop2_loop0 { start := 0#usize, «end» := n } out weight «at»
        bound1
    let f ← glaze_proof.field.Fp.from_i64 bound1
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let f2 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign out1.target
        f1
    ok (cont (iter1, { out1 with target := f2 }))

/-- [glaze_joined::keyblock::sum]: loop 3:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.sum_loop2
  (iter : core.ops.range.Range Std.Usize) (out : argument.Sum)
  (w : alloc.vec.Vec glaze_proof.field.Fp) :
  Result argument.Sum
  := do
  loop
    (fun (iter1, out1) => keyblock.sum_loop2.body w iter1 out1)
    (iter, out)

/-- [glaze_joined::keyblock::sum]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.sum
  (su : argument.Setup)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize)
  (gamma : Slice glaze_proof.field.Fp) :
  Result argument.Sum
  := do
  let out ← argument.Sum.new su
  let i ← keyblock.BITS
  let out1 ← keyblock.sum_loop0 { start := 0#usize, «end» := i } gamma out
  let h ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO 256#usize
  let (out2, h1) ←
    keyblock.sum_loop1 { start := 0#usize, «end» := 4#usize } upsilon tie gamma
      out1 h
  let w ← relation.back_from_roots h1
  keyblock.sum_loop2 { start := 0#usize, «end» := 128#usize } out2 w

/-- [glaze_joined::keyblock::sums]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.sums_loop.body
  (su : argument.Setup)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize)
  (gamma : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec argument.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    argument.Sum)) (alloc.vec.Vec argument.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) gamma k
    let s := alloc.vec.Vec.deref v
    let s1 ← keyblock.sum su upsilon tie s
    let out1 ← alloc.vec.Vec.push out s1
    ok (cont (iter1, out1))

/-- [glaze_joined::keyblock::sums]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.sums_loop
  (iter : core.ops.range.Range Std.Usize) (su : argument.Setup)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize)
  (gamma : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (out : alloc.vec.Vec argument.Sum) :
  Result (alloc.vec.Vec argument.Sum)
  := do
  loop
    (fun (iter1, out1) => keyblock.sums_loop.body su upsilon tie gamma iter1
      out1)
    (iter, out)

/-- [glaze_joined::keyblock::sums]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.sums
  (su : argument.Setup)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize) (t : glaze_proof.hash.Transcript)
  :
  Result (alloc.vec.Vec argument.Sum)
  := do
  let i ← keyblock.BITS
  let i1 ← i + 4#usize
  let gamma ← argument.combinations su t i1
  let i2 := alloc.vec.Vec.len gamma
  let out := alloc.vec.Vec.with_capacity argument.Sum i2
  let i3 := alloc.vec.Vec.len gamma
  keyblock.sums_loop { start := 0#usize, «end» := i3 } su upsilon tie gamma out

/-- [glaze_joined::keyblock::argue]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.argue
  (block : relation.Block) (v : Slice glaze_proof.field.Fp)
  (coins : mldsa.keccak.Stream) (binding : Array Std.U8 64#usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) relation.Fail) ×
    mldsa.keccak.Stream)
  := do
  let su ← keyblock.setup block.layout
  let s ← lift (Array.to_slice block.context)
  let ((_, cap), coins1) ← argument.commit su s v coins
  let s1 ← lift (Array.to_slice block.context)
  let coins2 ← argument.coins s1 block.seed
  let (_, coins3) ← keyblock.values block coins2
  let s2 ← lift (Array.to_slice block.context)
  let s3 := alloc.vec.Vec.deref cap
  let (o, _) ← argument.reopen su s2 v coins3 s3
  let r ← core.option.Option.ok_or o relation.Fail.Form
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← argument.Committed.root val
    let s4 ← lift (Array.to_slice a)
    ct.open_slice core.marker.CopyU8 s4
    let s5 ← argument.Committed.test val
    ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s5
    let s6 ← lift (Array.to_slice tie)
    ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s6
    let s7 ← lift (Array.to_slice block.context)
    let a1 ← argument.Committed.root val
    let s8 ← argument.Committed.test val
    let digest ← argument.digest su.p s7 a1 s8
    let s9 ← lift (Array.to_slice block.context)
    let t ← keyblock.opening su s9 digest binding upsilon tie
    let i ← form.Layout.key_proof block.layout
    let w ← argument.Writer.new i
    let a2 ← argument.Committed.root val
    let s10 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a2
        { «end» := su.p.digest }
    let w1 ← argument.Writer.bytes w s10
    let s11 ← argument.Committed.test val
    let w2 ← argument.Writer.fps w1 s11
    let i1 := Slice.len v
    let offsets ←
      alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
        glaze_proof.field.Fp.ZERO i1
    let s12 ← lift (Array.to_slice block.context)
    let s13 := alloc.vec.Vec.deref offsets
    let v1 ← keyblock.sums su upsilon tie t
    let s14 := alloc.vec.Vec.deref v1
    let (b, w3) ← argument.finish su s12 val s13 s14 t w2
    if b
    then
      let out ← argument.Writer.finish w3
      let i2 ← form.Layout.key_proof block.layout
      let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out i2 0#u8
      let s15 := alloc.vec.Vec.deref out1
      ct.open_slice core.marker.CopyU8 s15
      ok (core.result.Result.Ok out1, coins1)
    else ok (core.result.Result.Err relation.Fail.Tries, coins1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame relation.Fail) residual
    ok (r1, coins1)

/-- [glaze_joined::keyblock::prove]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.prove
  (block : relation.Block) (binding : Array Std.U8 64#usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) relation.Fail)
  := do
  let s ← lift (Array.to_slice block.context)
  let coins ← argument.coins s block.seed
  let ((v, left), coins1) ← keyblock.values block coins
  let b ← ct.open core.core.marker.CopyBool (left != 0#u64)
  if b
  then ok (core.result.Result.Err relation.Fail.Witness)
  else
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let s1 := alloc.vec.Vec.deref v1
    let a ← keyblock.tie block.kappa block.nu upsilon
    let (r, _) ← keyblock.argue block s1 coins1 binding upsilon a
    ok r

/-- [glaze_joined::keyblock::verify]: loop body 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.keyblock.verify_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (padding : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.pack.Reader × Std.U64) ((Slice Std.U8) × Std.Usize × Bool ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, r.ok, padding))
  | some _ =>
    let (i, r1) ← glaze_proof.pack.Reader.bits r 8#u32
    let padding1 ← lift (padding ||| i)
    ok (cont (iter1, r1, padding1))

/-- [glaze_joined::keyblock::verify]: loop 0:
    Source: 'glaze/joined/src/keyblock.rs' -/
@[rust_loop]
def _root_.glaze_joined.keyblock.verify_loop
  (iter : core.ops.range.Range Std.Usize) (r : glaze_proof.pack.Reader)
  (padding : Std.U64) :
  Result ((Slice Std.U8) × Std.Usize × Bool × Std.U64)
  := do
  loop
    (fun (iter1, r1, padding1) => keyblock.verify_loop.body iter1 r1 padding1)
    (iter, r, padding)

/-- [glaze_joined::keyblock::verify]:
    Source: 'glaze/joined/src/keyblock.rs' -/
def _root_.glaze_joined.keyblock.verify
  (l : form.Layout) (context : Array Std.U8 70#usize)
  (digest : Array Std.U8 64#usize) (binding : Array Std.U8 64#usize)
  (upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  (tie : Array glaze_proof.field.Fp 4#usize) (proof : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len proof
  let i1 ← form.Layout.key_proof l
  if i != i1
  then ok false
  else
    let su ← keyblock.setup l
    let r ← glaze_proof.pack.Reader.new proof
    let (root, r1) ← glaze_proof.pack.Reader.digest r su.p.digest
    let i2 ← glaze_proof.pcs.Shape.test_len su.shape
    let (test, r2) ← glaze_proof.pack.Reader.fps r1 i2
    let s ← lift (Array.to_slice context)
    let s1 := alloc.vec.Vec.deref test
    let a ← argument.digest su.p s root s1
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a digest
    if b
    then ok false
    else
      let s2 ← lift (Array.to_slice context)
      let t ← keyblock.opening su s2 digest binding upsilon tie
      let i3 ← keyblock.end l
      let offsets ←
        alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
          glaze_proof.field.Fp.ZERO i3
      let s3 ← lift (Array.to_slice context)
      let s4 := alloc.vec.Vec.deref test
      let s5 := alloc.vec.Vec.deref offsets
      let v ← keyblock.sums su upsilon tie t
      let s6 := alloc.vec.Vec.deref v
      let (o, r3) ← argument.check su s3 root s4 s5 s6 t r2
      match o with
      | none => ok false
      | some nodes =>
        let i4 ← form.Params.most_nodes su.p
        let i5 ← i4 - nodes
        let i6 ← i5 * su.p.digest
        let (s7, i7, b1, padding) ←
          keyblock.verify_loop { start := 0#usize, «end» := i6 } r3 0#u64
        if padding = 0#u64
        then
          let (b2, _) ←
            glaze_proof.pack.Reader.end { b := s7, «at» := i7, ok := b1 }
          ok b2
        else ok false

end glaze_joined
