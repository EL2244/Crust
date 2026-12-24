-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.GlazeJoined.Funs.AllocSrcVecMod
import Rust.GlazeJoined.Funs.Form
import Rust.GlazeJoined.Funs.GlazeProofSrcHash
import Rust.GlazeJoined.Funs.GlazeProofSrcPcs
import Rust.GlazeJoined.Funs.GlazeProofSrcPoly
import Rust.GlazeJoined.Funs.Tree
import Rust.GlazeJoined.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::argument::COUNTER_END]
    Source: 'glaze/joined/src/argument.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.argument.COUNTER_END : Result Std.U32 := 1#u32 <<< 24#i32

/-- [glaze_joined::argument::{glaze_joined::argument::Setup}::new]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Setup.new
  (p : form.Params) (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result argument.Setup
  := do
  let i ← form.Params.layer p
  let i1 ← i - 1#usize
  let i2 ← p.rows + 1#usize
  let degrees ← alloc.vec.from_elem core.clone.CloneUsize i1 i2
  let i3 ← p.rows + 1#usize
  let i4 ← i3 + p.combinations
  let i5 ← form.Params.degree p
  let degrees1 ← alloc.vec.Vec.resize core.clone.CloneUsize degrees i4 i5
  let s := alloc.vec.Vec.deref degrees1
  let shape ←
    glaze_proof.pcs.Shape.new s p.width p.layers p.points p.positions 
      p.tests p.log_leaves
  let i6 ← form.Params.layer p
  let v ← glaze_proof.poly.small_points 0#u64 i6
  let row ← glaze_proof.poly.Interp.new v
  let v1 ← glaze_proof.poly.small_points 0#u64 p.width
  let places ← glaze_proof.poly.Interp.new v1
  ok { p, pairs, shape, row, places }

/-- [glaze_joined::argument::{glaze_joined::argument::Setup}::domain]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Setup.domain (self : argument.Setup) : Result Std.Usize := do
  let i ← form.Params.degree self.p
  let i1 ← i + 1#usize
  core.num.Usize.next_power_of_two i1

/-- [glaze_joined::argument::{glaze_joined::argument::Setup}::down]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Setup.down (self : argument.Setup) : Result Std.Usize := do
  let i ← form.Params.mask_columns self.p
  let i1 ← i * self.p.width
  let i2 ← i1 + self.p.points
  let i3 ← form.Params.degree self.p
  let i4 ← i2 - i3
  i4 - 1#usize

/-- [glaze_joined::argument::{glaze_joined::argument::Setup}::solved]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Setup.solved
  (self : argument.Setup) (i : Std.Usize) (k : Std.Usize) :
  Result Std.Usize
  := do
  let i1 ← i * self.shape.nu
  let i2 ← 1#usize + self.p.rows
  let i3 ← i2 + k
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.shape.first i3
  i1 + i4

/-- [glaze_joined::argument::{impl core::ops::drop::Drop for glaze_joined::argument::Writer}::drop]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Writer.Insts.CoreOpsDropDrop.drop
  (self : argument.Writer) : Result argument.Writer := do
  let i ←
    zeroize.Zeroize.Blanket.zeroize U128.Insts.ZeroizeDefaultIsZeroes self.acc
  ok { self with acc := i }

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::new]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Writer.new (room : Std.Usize) : Result argument.Writer := do
  let v := alloc.vec.Vec.with_capacity Std.U8 room
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  ok { out := z, acc := 0#u128, held := 0#u32 }

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::bits]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.Writer.bits_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (i : Std.U128) (i1 : Std.U32)
  :
  Result (ControlFlow ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × Std.U128 ×
    Std.U32) ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × Std.U128 × Std.U32))
  := do
  if i1 >= 8#u32
  then
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i2 ← lift (UScalar.cast .U8 i)
    let v1 ← alloc.vec.Vec.push v i2
    let i3 ← i >>> 8#i32
    let i4 ← i1 - 8#u32
    let z1 := deref_mut_back v1
    ok (cont (z1, i3, i4))
  else ok (done (z, i, i1))

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::bits]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.Writer.bits_loop
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (i : Std.U128) (i1 : Std.U32)
  :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × Std.U128 × Std.U32)
  := do
  loop
    (fun (z1, i2, i3) => argument.Writer.bits_loop.body z1 i2 i3)
    (z, i, i1)

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::bits]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Writer.bits
  (self : argument.Writer) (v : Std.U64) (n : Std.U32) :
  Result argument.Writer
  := do
  let i ← lift (UScalar.cast .U128 v)
  let i1 ← i <<< self.held
  let i2 ← lift (self.acc ||| i1)
  let i3 ← self.held + n
  let (z, i4, i5) ← argument.Writer.bits_loop self.out i2 i3
  ok { out := z, acc := i4, held := i5 }

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::fps]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.Writer.fps_loop.body
  (v : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (self : argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer)
    argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let f ← Slice.index_usize v i
    let i1 ← glaze_proof.field.Fp.to_u64 f
    let self1 ← argument.Writer.bits self i1 glaze_proof.field.BITS
    ok (cont (iter1, self1))

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::fps]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.Writer.fps_loop
  (iter : core.ops.range.Range Std.Usize) (self : argument.Writer)
  (v : Slice glaze_proof.field.Fp) :
  Result argument.Writer
  := do
  loop
    (fun (iter1, self1) => argument.Writer.fps_loop.body v iter1 self1)
    (iter, self)

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::fps]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Writer.fps
  (self : argument.Writer) (v : Slice glaze_proof.field.Fp) :
  Result argument.Writer
  := do
  let i := Slice.len v
  argument.Writer.fps_loop { start := 0#usize, «end» := i } self v

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::bytes]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.Writer.bytes_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer)
    argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let self1 ← argument.Writer.bits self i2 8#u32
    ok (cont (iter1, self1))

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::bytes]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.Writer.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : argument.Writer)
  (b : Slice Std.U8) :
  Result argument.Writer
  := do
  loop
    (fun (iter1, self1) => argument.Writer.bytes_loop.body b iter1 self1)
    (iter, self)

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::bytes]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Writer.bytes
  (self : argument.Writer) (b : Slice Std.U8) : Result argument.Writer := do
  let i := Slice.len b
  argument.Writer.bytes_loop { start := 0#usize, «end» := i } self b

/-- [glaze_joined::argument::{glaze_joined::argument::Writer}::finish]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Writer.finish
  (self : argument.Writer) : Result (alloc.vec.Vec Std.U8) := do
  let z ←
    if self.held > 0#u32
    then
      do
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.out
      let i ← lift (UScalar.cast .U8 self.acc)
      let v1 ← alloc.vec.Vec.push v i
      ok (deref_mut_back v1)
    else ok self.out
  let (v, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
  ok v1

/-- [glaze_joined::argument::coins]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.coins
  (context : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result mldsa.keccak.Stream
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8,
        45#u8, 99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s1 ← lift (Array.to_slice seed)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  mldsa.keccak.Xof.finish x2

/-- [glaze_joined::argument::digest]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.digest
  (p : form.Params) (context : Slice Std.U8) (root : Array Std.U8 64#usize)
  (test : Slice glaze_proof.field.Fp) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 25#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8,
        45#u8, 100#u8, 105#u8, 103#u8, 101#u8, 115#u8, 116#u8
        ]))
  let h ← glaze_proof.hash.Hasher.with_context s context p.digest
  let x ← glaze_proof.hash.Hasher.start h
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
      { «end» := p.digest }
  let x1 ← mldsa.keccak.Xof.absorb x s1
  let x2 ← glaze_proof.hash.absorb_elements x1 test
  glaze_proof.hash.Hasher.end h x2

/-- [glaze_joined::argument::test_challenge]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.test_challenge
  (su : argument.Setup) (context : Slice Std.U8) (root : Array Std.U8 64#usize)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 100#u8, 101#u8, 103#u8, 114#u8, 101#u8,
        101#u8, 45#u8, 116#u8, 101#u8, 115#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
      { «end» := su.p.digest }
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let s2 ← mldsa.keccak.Xof.finish x2
  let (v, _) ← glaze_proof.pcs.test_challenge su.shape s2
  ok v

/-- [glaze_joined::argument::{glaze_joined::argument::Committed}::root]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Committed.root
  (self : argument.Committed) : Result (Array Std.U8 64#usize) := do
  ok self.batch.root

/-- [glaze_joined::argument::{glaze_joined::argument::Committed}::test]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Committed.test
  (self : argument.Committed) : Result (Slice glaze_proof.field.Fp) := do
  ok (alloc.vec.Vec.deref self.batch.test)

/-- [glaze_joined::argument::read_cap]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.read_cap_loop.body
  (i : Std.Usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i1
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i }
    let i2 ← i1 * i
    let i3 ← i1 + 1#usize
    let i4 ← i3 * i
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i2, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := index_mut_back1 s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [glaze_joined::argument::read_cap]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.read_cap_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (bytes : Slice Std.U8) (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => argument.read_cap_loop.body i bytes iter1 out1)
    (iter, out)

/-- [glaze_joined::argument::read_cap]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.read_cap
  (p : form.Params) (bytes : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let i := Slice.len bytes
  let i1 ← form.Params.cap_bytes p
  if i != i1
  then ok none
  else
    let a := Array.repeat 64#usize 0#u8
    let i2 := Slice.len bytes
    let i3 ← i2 / p.digest
    let out ←
      alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
        i3
    let i4 := alloc.vec.Vec.len out
    let out1 ←
      argument.read_cap_loop { start := 0#usize, «end» := i4 } p.digest bytes
        out
    ok (some out1)

/-- [glaze_joined::argument::mask]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.mask_loop.body
  (i : glaze_proof.poly.Interp) (m : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let s := alloc.vec.Vec.deref m
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) i.points c
    let f1 ← glaze_proof.poly.eval s f
    let sum1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign sum f1
    ok (cont (iter1, sum1))

/-- [glaze_joined::argument::mask]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.mask_loop
  (iter : core.ops.range.Range Std.Usize) (i : glaze_proof.poly.Interp)
  (m : alloc.vec.Vec glaze_proof.field.Fp) (sum : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, sum1) => argument.mask_loop.body i m iter1 sum1)
    (iter, sum)

/-- [glaze_joined::argument::mask]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.mask
  (su : argument.Setup) (coins : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × mldsa.keccak.Stream)
  := do
  let i ← form.Params.degree su.p
  let i1 ← i + 1#usize
  let (m, coins1) ← glaze_proof.hash.sample_fps coins i1
  let sum ←
    argument.mask_loop { start := 0#usize, «end» := su.p.width } su.places m
      glaze_proof.field.Fp.ZERO
  let (f, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) m 0#usize
  let i2 ← lift (UScalar.cast .U64 su.p.width)
  let f1 ← glaze_proof.field.Fp.new i2
  let f2 ← glaze_proof.field.Fp.inverse f1
  let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul sum f2
  let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f f3
  let m1 := index_mut_back f4
  ok (m1, coins1)

/-- [glaze_joined::argument::polynomials]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.polynomials_loop0_loop0.body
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
  | some _ =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (f, coins1) ← glaze_proof.hash.sample_fp coins
    let v2 ← alloc.vec.Vec.push v1 f
    let v3 := deref_mut_back v2
    ok (cont (iter1, coins1, v3))

/-- [glaze_joined::argument::polynomials]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.polynomials_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (v : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, v1) => argument.polynomials_loop0_loop0.body iter1
      coins1 v1)
    (iter, coins, v)

/-- [glaze_joined::argument::polynomials]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.polynomials_loop0.body
  (i : glaze_proof.poly.Interp) (values : Slice glaze_proof.field.Fp)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.U32) (i8 : Std.Usize)
  (i9 : Std.Usize) (a : Array Std.U32 2#usize)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, polys))
  | some r =>
    let i10 ←
      form.Params.layer
        {
          digest := i1,
          width := i2,
          rows := i3,
          layers := i4,
          points := i5,
          combinations := i6,
          log_leaves := i7,
          positions := i8,
          tests := i9,
          work := a
        }
    let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i10
    let v1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
    let i11 ← r * i2
    let i12 ← r + 1#usize
    let i13 ← i12 * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) values { start := i11, «end» := i13 }
    let v3 ←
      alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
        v2 s
    let v4 := deref_mut_back v3
    let (coins1, v5) ←
      argument.polynomials_loop0_loop0 { start := 0#usize, «end» := i5 } coins
        v4
    let (v6, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v5
    let s1 := alloc.vec.Vec.deref v7
    let v8 ← glaze_proof.poly.Interp.coeffs i s1
    let v9 ← alloc.vec.Vec.push v6 v8
    let polys1 := deref_mut_back1 v9
    ok (cont (iter1, coins1, polys1))

/-- [glaze_joined::argument::polynomials]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.polynomials_loop0
  (iter : core.ops.range.Range Std.Usize) (i : glaze_proof.poly.Interp)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.U32) (i8 : Std.Usize)
  (i9 : Std.Usize) (a : Array Std.U32 2#usize)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  loop
    (fun (iter1, coins1, polys1) => argument.polynomials_loop0.body i values i1
      i2 i3 i4 i5 i6 i7 i8 i9 a iter1 coins1 polys1)
    (iter, coins, polys)

/-- [glaze_joined::argument::polynomials]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.polynomials_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.Usize) (i17 : Std.U32) (i18 : glaze_proof.poly.Interp)
  (i19 : glaze_proof.poly.Interp) (i20 : glaze_proof.poly.Interp)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (polys, coins))
  | some _ =>
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let (v5, coins1) ←
      argument.mask
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape :=
            {
              lp := i9,
              mu := i10,
              beta := i11,
              degs := v1,
              cols := v2,
              first := v3,
              nu := i12,
              nc := i13,
              nr := i14,
              queries := i15,
              eta := i16,
              log_n := i17,
              lvcs := i18
            },
          row := i19,
          places := i20
        } coins
    let v6 ← alloc.vec.Vec.push v4 v5
    let polys1 := deref_mut_back v6
    ok (cont (iter1, coins1, polys1))

/-- [glaze_joined::argument::polynomials]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.polynomials_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.Usize) (i17 : Std.U32) (i18 : glaze_proof.poly.Interp)
  (i19 : glaze_proof.poly.Interp) (i20 : glaze_proof.poly.Interp)
  (coins : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp))) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, polys1) => argument.polynomials_loop1.body i i1 i2 i3
      i4 i5 i6 i7 i8 a v i9 i10 i11 v1 v2 v3 i12 i13 i14 i15 i16 i17 i18 i19
      i20 iter1 coins1 polys1)
    (iter, coins, polys)

/-- [glaze_joined::argument::polynomials]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.polynomials
  (su : argument.Setup) (values : Slice glaze_proof.field.Fp)
  (coins : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp))) × mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len su.shape.degs
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp) i
  let polys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
  let i1 ← form.Params.layer su.p
  let (v2, coins1) ← glaze_proof.hash.sample_fps coins i1
  let v3 ← alloc.vec.Vec.push v1 v2
  let polys1 := deref_mut_back v3
  let (coins2, polys2) ←
    argument.polynomials_loop0 { start := 0#usize, «end» := su.p.rows } 
      su.row values coins1 su.p.digest su.p.width su.p.rows su.p.layers
      su.p.points su.p.combinations su.p.log_leaves su.p.positions su.p.tests
      su.p.work polys1
  argument.polynomials_loop1 { start := 0#usize, «end» := su.p.combinations }
    su.p.digest su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
    su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape.lp
    su.shape.mu su.shape.beta su.shape.degs su.shape.cols su.shape.first
    su.shape.nu su.shape.nc su.shape.nr su.shape.queries su.shape.eta
    su.shape.log_n su.shape.lvcs su.row su.places coins2 polys2

/-- [glaze_joined::argument::columns]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.columns_loop0.body
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (layer : Std.Usize)
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some j =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) m
    let i ← j * layer
    let i1 ← j + 1#usize
    let i2 ← i1 * layer
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) v { start := i, «end» := i2 }
    let v1 ← Slice.index_usize polys j
    let s1 := alloc.vec.Vec.deref v1
    let s2 ←
      core.slice.Slice.copy_from_slice
        glaze_proof.field.Fp.Insts.CoreMarkerCopy s s1
    let v2 := index_mut_back s2
    let m1 := deref_mut_back v2
    ok (cont (iter1, m1))

/-- [glaze_joined::argument::columns]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.columns_loop0
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (layer : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, m1) => argument.columns_loop0.body polys layer iter1 m1)
    (iter, m)

/-- [glaze_joined::argument::columns]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.columns_loop1_loop0.body
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (i : Std.Usize)
  (layer : Std.Usize) (last : Std.Usize) (down : Std.Usize) (j : Std.Usize)
  (first : Std.Usize) (iter : core.ops.range.RangeInclusive Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i1 =>
    let i2 ← i1 / i
    let c ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 last
    let v ← Slice.index_usize polys j
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) m
    let i3 ← c * layer
    let i4 ← first + i3
    let i5 ← i4 + i1
    let i6 ← c * i
    let i7 ← i5 - i6
    let down1 ← if c = last
                then ok down
                else ok 0#usize
    let i8 ← i7 + down1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i8
    let v2 := index_mut_back f
    let m1 := deref_mut_back v2
    ok (cont (iter1, m1))

/-- [glaze_joined::argument::columns]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.columns_loop1_loop0
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (i : Std.Usize)
  (layer : Std.Usize) (last : Std.Usize) (down : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) (j : Std.Usize)
  (first : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, m1) => argument.columns_loop1_loop0.body polys i layer last
      down j first iter1 m1)
    (iter, m)

/-- [glaze_joined::argument::columns]: loop body 4:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.columns_loop1_loop1_loop0.body
  (i : Std.Usize) (layer : Std.Usize) (last : Std.Usize) (down : Std.Usize)
  (first : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, m))
  | some i1 =>
    let (x, coins1) ← glaze_proof.hash.sample_fp coins
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) m
    let i2 ← c - 1#usize
    let i3 ← i2 * layer
    let i4 ← first + i3
    let i5 ← i4 + i
    let i6 ← i5 + i1
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i6
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f x
    let v1 := index_mut_back f1
    let m1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) m1
    let i7 ← c * layer
    let i8 ← first + i7
    let i9 ← i8 + i1
    let down1 ← if c = last
                then ok down
                else ok 0#usize
    let i10 ← i9 + down1
    let (f2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 i10
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f2 x
    let v3 := index_mut_back1 f3
    let m2 := deref_mut_back1 v3
    ok (cont (iter1, coins1, m2))

/-- [glaze_joined::argument::columns]: loop 4:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.columns_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (i : Std.Usize) (layer : Std.Usize) (last : Std.Usize) (down : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (first : Std.Usize) (c : Std.Usize) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, m1) => argument.columns_loop1_loop1_loop0.body i layer
      last down first c iter1 coins1 m1)
    (iter, coins, m)

/-- [glaze_joined::argument::columns]: loop body 3:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.columns_loop1_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (layer : Std.Usize) (last : Std.Usize)
  (down : Std.Usize) (first : Std.Usize)
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (coins : mldsa.keccak.Stream)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) ×
    mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp))) (mldsa.keccak.Stream × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, m))
  | some c =>
    let (coins1, m1) ←
      argument.columns_loop1_loop1_loop0 { start := 0#usize, «end» := i1 }
        coins i layer last down m first c
    ok (cont (iter1, coins1, m1))

/-- [glaze_joined::argument::columns]: loop 3:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.columns_loop1_loop1
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (coins : mldsa.keccak.Stream) (i : Std.Usize) (i1 : Std.Usize)
  (layer : Std.Usize) (last : Std.Usize) (down : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (first : Std.Usize) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, m1) => argument.columns_loop1_loop1.body i i1 layer
      last down first iter1 coins1 m1)
    (iter, coins, m)

/-- [glaze_joined::argument::columns]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.columns_loop1.body
  (v : alloc.vec.Vec Std.Usize)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize)
  (a : Array Std.U32 2#usize) (layer : Std.Usize) (last : Std.Usize)
  (down : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, coins))
  | some j =>
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let first ← i9 * layer
    let i10 ←
      form.Params.degree
        {
          digest := i,
          width := i1,
          rows := i2,
          layers := i3,
          points := i4,
          combinations := i5,
          log_leaves := i6,
          positions := i7,
          tests := i8,
          work := a
        }
    let iter2 ← core.ops.range.RangeInclusive.new 0#usize i10
    let m1 ←
      argument.columns_loop1_loop0 iter2 polys i1 layer last down m j first
    let iter3 ← core.ops.range.RangeInclusive.new 1#usize last
    let (coins1, m2) ←
      argument.columns_loop1_loop1 iter3 coins i1 i4 layer last down m1 first
    ok (cont (iter1, coins1, m2))

/-- [glaze_joined::argument::columns]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.columns_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (layer : Std.Usize) (last : Std.Usize) (down : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, m1) => argument.columns_loop1.body v polys i i1 i2 i3
      i4 i5 i6 i7 i8 a layer last down iter1 coins1 m1)
    (iter, coins, m)

/-- [glaze_joined::argument::columns]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.columns
  (su : argument.Setup) (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  let layer ← form.Params.layer su.p
  let i ← form.Params.mask_columns su.p
  let last ← i - 1#usize
  let down ← argument.Setup.down su
  let i1 ← su.shape.beta * su.shape.nc
  let i2 ← i1 * layer
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i2
  let m ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let iter ← core.ops.range.RangeInclusive.new 0#usize su.p.rows
  let m1 ← argument.columns_loop0 iter polys layer m
  let i3 ← su.p.rows + 1#usize
  let i4 := Slice.len polys
  argument.columns_loop1 { start := i3, «end» := i4 } su.shape.first polys
    coins su.p.digest su.p.width su.p.rows su.p.layers su.p.points
    su.p.combinations su.p.log_leaves su.p.positions su.p.tests su.p.work layer
    last down m1

/-- [glaze_joined::argument::leaf_polys]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.leaf_polys_loop0_loop0.body
  (i : Std.Usize) (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (layer : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) m
    let i2 ← i1 / layer
    let i3 ← i2 * i
    let i4 ← i3 + c
    let i5 ← i4 * layer
    let i6 ← i1 % layer
    let i7 ← i5 + i6
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i7
    let v2 ← alloc.vec.Vec.push v f
    let values1 := deref_mut_back v2
    ok (cont (iter1, values1))

/-- [glaze_joined::argument::leaf_polys]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.leaf_polys_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (layer : Std.Usize) (i1 : Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, values1) => argument.leaf_polys_loop0_loop0.body i m layer i1
      iter1 values1)
    (iter, values)

/-- [glaze_joined::argument::leaf_polys]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.leaf_polys_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, values))
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values
    let (f, coins1) ← glaze_proof.hash.sample_fp coins
    let v1 ← alloc.vec.Vec.push v f
    let values1 := deref_mut_back v1
    ok (cont (iter1, coins1, values1))

/-- [glaze_joined::argument::leaf_polys]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.leaf_polys_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (values : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, values1) => argument.leaf_polys_loop0_loop1.body iter1
      coins1 values1)
    (iter, coins, values)

/-- [glaze_joined::argument::leaf_polys]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.leaf_polys_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : glaze_proof.poly.Interp)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, out))
  | some i3 =>
    let i4 ← i + i1
    let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i4
    let values ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let values1 ←
      argument.leaf_polys_loop0_loop0 { start := 0#usize, «end» := i } i m
        layer i3 values
    let (coins1, values2) ←
      argument.leaf_polys_loop0_loop1 { start := 0#usize, «end» := i1 } coins
        values1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) out
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values2
    let s := alloc.vec.Vec.deref v2
    let v3 ← glaze_proof.poly.Interp.coeffs i2 s
    let v4 ← alloc.vec.Vec.push v1 v3
    let out1 := deref_mut_back v4
    ok (cont (iter1, coins1, out1))

/-- [glaze_joined::argument::leaf_polys]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.leaf_polys_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : glaze_proof.poly.Interp)
  (m : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (layer : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  loop
    (fun (iter1, coins1, out1) => argument.leaf_polys_loop0.body i i1 i2 m
      layer iter1 coins1 out1)
    (iter, coins, out)

/-- [glaze_joined::argument::leaf_polys]: loop body 3:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.leaf_polys_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, coins))
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) out
    let i2 ← i + i1
    let (v1, coins1) ← glaze_proof.hash.sample_fps coins i2
    let v2 ← alloc.vec.Vec.push v v1
    let out1 := deref_mut_back v2
    ok (cont (iter1, coins1, out1))

/-- [glaze_joined::argument::leaf_polys]: loop 3:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.leaf_polys_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (i : Std.Usize) (i1 : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp))) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, out1) => argument.leaf_polys_loop1.body i i1 iter1
      coins1 out1)
    (iter, coins, out)

/-- [glaze_joined::argument::leaf_polys]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.leaf_polys
  (su : argument.Setup) (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp))) × mldsa.keccak.Stream)
  := do
  let (m, coins1) ← argument.columns su polys coins
  let layer ← form.Params.layer su.p
  let i ← su.shape.nr + su.shape.eta
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp) i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  let (coins2, out1) ←
    argument.leaf_polys_loop0 { start := 0#usize, «end» := su.shape.nr } coins1
      su.shape.nc su.shape.queries su.shape.lvcs m layer out
  argument.leaf_polys_loop1 { start := 0#usize, «end» := su.shape.eta } coins2
    su.shape.nc su.shape.queries out1

/-- [glaze_joined::argument::planted]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.planted_loop.body
  (p : form.Params) (nodes : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (cap : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (form.Params × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, cap))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) nodes i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := p.digest }
    let cap1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cap s
    ok (cont (iter1, cap1))

/-- [glaze_joined::argument::planted]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.planted_loop
  (iter : core.ops.range.Range Std.Usize) (p : form.Params)
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize)) (cap : alloc.vec.Vec Std.U8)
  :
  Result (form.Params × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, cap1) => argument.planted_loop.body p nodes iter1 cap1)
    (iter, cap)

/-- [glaze_joined::argument::planted]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.planted
  (su : argument.Setup) (context : Slice Std.U8)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let nodes ← tree.cap su.p context rows1
  let i ← form.Params.cap_bytes su.p
  let cap := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := alloc.vec.Vec.len nodes
  let (p, cap1) ←
    argument.planted_loop { start := 0#usize, «end» := i1 } su.p nodes cap
  let h ← tree.hashers p context
  let t ← glaze_proof.hash.Tree.build nodes h.node
  let a ← glaze_proof.hash.Tree.root t
  ok (a, cap1)

/-- [glaze_joined::argument::tested]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.tested_loop0_loop0_loop0.body
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (k : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (test : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done test)
  | some t =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) test
    let i1 ← k * len
    let i2 ← i1 + t
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i2
    let v1 ← Slice.index_usize gamma k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i
    let v2 ← Slice.index_usize rows1 i
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 t
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
    let v3 := index_mut_back f4
    let test1 := deref_mut_back v3
    ok (cont (iter1, test1))

/-- [glaze_joined::argument::tested]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.tested_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (test : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (k : Std.Usize) (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, test1) => argument.tested_loop0_loop0_loop0.body rows1 gamma
      len k i iter1 test1)
    (iter, test)

/-- [glaze_joined::argument::tested]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.tested_loop0_loop0.body
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (test : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done test)
  | some i =>
    let test1 ←
      argument.tested_loop0_loop0_loop0 { start := 0#usize, «end» := len }
        rows1 gamma len test k i
    ok (cont (iter1, test1))

/-- [glaze_joined::argument::tested]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.tested_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (test : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (k : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, test1) => argument.tested_loop0_loop0.body rows1 gamma len k
      iter1 test1)
    (iter, test)

/-- [glaze_joined::argument::tested]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.tested_loop0.body
  (su : argument.Setup) (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (test : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done test)
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) test
    let i ← su.shape.nr + k
    let v1 ← Slice.index_usize rows1 i
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
        v s
    let test1 := deref_mut_back v2
    let test2 ←
      argument.tested_loop0_loop0 { start := 0#usize, «end» := su.shape.nr }
        rows1 gamma len test1 k
    ok (cont (iter1, test2))

/-- [glaze_joined::argument::tested]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.tested_loop0
  (su : argument.Setup) (iter : core.ops.range.Range Std.Usize)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (test : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, test1) => argument.tested_loop0.body su rows1 gamma len iter1
      test1)
    (iter, test)

/-- [glaze_joined::argument::tested]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.tested
  (su : argument.Setup) (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let len ← form.Params.test_length su.p
  let i ← su.p.tests * len
  let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
  let test ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  argument.tested_loop0 su { start := 0#usize, «end» := su.p.tests } rows1
    gamma len test

/-- [glaze_joined::argument::commit]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.commit
  (su : argument.Setup) (context : Slice Std.U8)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream) :
  Result (((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) ×
    mldsa.keccak.Stream)
  := do
  let (z, coins1) ← argument.polynomials su values coins
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) z
  let s := alloc.vec.Vec.deref v
  let (rows1, coins2) ← argument.leaf_polys su s coins1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) rows1
  let s1 := alloc.vec.Vec.deref v1
  let (root, cap) ← argument.planted su context s1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) rows1
  let s2 := alloc.vec.Vec.deref v2
  let v3 ← argument.test_challenge su context root
  let s3 := alloc.vec.Vec.deref v3
  let z1 ← argument.tested su s2 s3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
  let s4 := alloc.vec.Vec.deref v4
  let a ← argument.digest su.p context root s4
  ok ((a, cap), coins2)

/-- [glaze_joined::argument::untested]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.untested
  (su : argument.Setup) (context : Slice Std.U8)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream)
  (cap : Slice Std.U8) :
  Result ((Option argument.Committed) × mldsa.keccak.Stream)
  := do
  let (polys, coins1) ← argument.polynomials su values coins
  let h ← tree.hashers su.p context
  let o ← argument.read_cap su.p cap
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let s := alloc.vec.Vec.deref v
    let (o1, coins2) ← glaze_proof.pcs.commit_from_cap su.shape s coins1 h val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (some { polys, batch := val1 }, coins2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          argument.Committed residual
      ok (o2, coins2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        argument.Committed residual
    ok (o1, coins1)

/-- [glaze_joined::argument::reopen]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.reopen
  (su : argument.Setup) (context : Slice Std.U8)
  (values : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream)
  (cap : Slice Std.U8) :
  Result ((Option argument.Committed) × mldsa.keccak.Stream)
  := do
  let (o, coins1) ← argument.untested su context values coins cap
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let gamma ← argument.test_challenge su context val.batch.root
    let s := alloc.vec.Vec.deref gamma
    let b ← glaze_proof.pcs.Batch.set_test val.batch su.shape s
    ok (some { val with batch := b }, coins1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        argument.Committed residual
    ok (o1, coins1)

/-- [glaze_joined::argument::{impl core::ops::drop::Drop for glaze_joined::argument::Sum}::drop]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Sum.Insts.CoreOpsDropDrop.drop
  (self : argument.Sum) : Result argument.Sum := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.lin
  let f ←
    zeroize.Zeroize.Blanket.zeroize
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes self.target
  ok { self with lin := v, target := f }

/-- [glaze_joined::argument::{glaze_joined::argument::Sum}::new]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.Sum.new (su : argument.Setup) : Result argument.Sum := do
  let i ← su.p.rows * su.p.width
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let i1 := alloc.vec.Vec.len su.pairs
  let i2 ← i1 * su.p.width
  let v1 ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i2
  ok { lin := v, quad := v1, target := glaze_proof.field.Fp.ZERO }

/-- [glaze_joined::argument::combinations]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.combinations
  (su : argument.Setup) (t : glaze_proof.hash.Transcript)
  (constraints : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        99#u8, 111#u8, 109#u8, 98#u8, 105#u8, 110#u8, 97#u8, 116#u8, 105#u8,
        111#u8, 110#u8, 115#u8
        ]))
  let s1 ← glaze_proof.hash.Transcript.stream t s
  let (v, _) ← glaze_proof.hash.sample_rows s1 su.p.combinations constraints
  ok v

/-- [glaze_joined::argument::spread]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.spread
  (su : argument.Setup) (c : Slice glaze_proof.field.Fp)
  (w : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let i ← argument.Setup.domain su
  let a ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let i1 := Slice.len c
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_proof.field.Fp) a { «end» := i1 }
  let s1 ←
    core.slice.Slice.copy_from_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy
      s c
  let a1 := index_mut_back s1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a1)
  let s3 ← glaze_proof.poly.ntt s2 w
  ok (deref_mut_back s3)

/-- [glaze_joined::argument::witness_rows]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.witness_rows_loop0_loop0.body
  (c : argument.Committed) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (p : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (argument.Committed ×
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, p))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) p
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) c.polys
    let i1 ← 1#usize + r
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v1 i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let v3 := index_mut_back f2
    let p1 := deref_mut_back v3
    ok (cont (iter1, p1))

/-- [glaze_joined::argument::witness_rows]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.witness_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : argument.Committed)
  (r : Std.Usize) (p : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  :
  Result (argument.Committed × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, p1) => argument.witness_rows_loop0_loop0.body c r iter1 p1)
    (iter, p)

/-- [glaze_joined::argument::witness_rows]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.witness_rows_loop0.body
  (su : argument.Setup) (i : Std.Usize) (width : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32)
  (i6 : Std.Usize) (i7 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i8 : glaze_proof.poly.Interp) (i9 : glaze_proof.poly.Interp)
  (offsets : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (c : argument.Committed)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Committed ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i10 ← r * su.p.width
    let i11 ← r + 1#usize
    let i12 ← i11 * su.p.width
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) offsets { start := i10, «end» := i12 }
    let v1 ← glaze_proof.poly.Interp.coeffs i8 s1
    let p ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) p
    let i13 := alloc.vec.Vec.len v2
    let (c1, p1) ←
      argument.witness_rows_loop0_loop0 { start := 0#usize, «end» := i13 } c r
        p
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) out
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) p1
    let s2 := alloc.vec.Vec.deref v4
    let v5 ←
      argument.spread
        {
          p :=
            {
              digest := i,
              width,
              rows := i1,
              layers := i2,
              points := i3,
              combinations := i4,
              log_leaves := i5,
              positions := i6,
              tests := i7,
              work := a
            },
          pairs := v,
          shape := s,
          row := i8,
          places := i9
        } s2 w
    let v6 ← alloc.vec.Vec.push v3 v5
    let out1 := deref_mut_back v6
    ok (cont (iter1, c1, out1))

/-- [glaze_joined::argument::witness_rows]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.witness_rows_loop0
  (su : argument.Setup) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (width : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize) (i7 : Std.Usize)
  (a : Array Std.U32 2#usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (s : glaze_proof.pcs.Shape) (i8 : glaze_proof.poly.Interp)
  (i9 : glaze_proof.poly.Interp) (c : argument.Committed)
  (offsets : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, c1, out1) => argument.witness_rows_loop0.body su i width i1 i2
      i3 i4 i5 i6 i7 a v s i8 i9 offsets w iter1 c1 out1)
    (iter, c, out)

/-- [glaze_joined::argument::witness_rows]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.witness_rows
  (su : argument.Setup) (c : argument.Committed)
  (offsets : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let v :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp) su.p.rows
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  argument.witness_rows_loop0 su { start := 0#usize, «end» := su.p.rows }
    su.p.digest su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
    su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape
    su.row su.places c offsets w out

/-- [glaze_joined::argument::sent_poly]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.sent_poly_loop0_loop0.body
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (r : Std.Usize)
  (weight : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) acc
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) weight x
    let v1 ← Slice.index_usize rows1 r
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 x
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
    let v2 := index_mut_back f4
    let acc1 := deref_mut_back v2
    ok (cont (iter1, acc1))

/-- [glaze_joined::argument::sent_poly]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.sent_poly_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (r : Std.Usize) (weight : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, acc1) => argument.sent_poly_loop0_loop0.body rows1 r weight
      iter1 acc1)
    (iter, acc)

/-- [glaze_joined::argument::sent_poly]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.sent_poly_loop0.body
  (su : argument.Setup) (i : Std.Usize) (width : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32)
  (i6 : Std.Usize) (i7 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i8 : glaze_proof.poly.Interp) (i9 : glaze_proof.poly.Interp)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (sum : argument.Sum)
  (w : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (argument.Sum × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, acc))
  | some r =>
    let i10 ← r * su.p.width
    let i11 ← r + 1#usize
    let i12 ← i11 * su.p.width
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) sum.lin { start := i10, «end» := i12 }
    let v1 ← glaze_proof.poly.Interp.coeffs i9 s1
    let s2 := alloc.vec.Vec.deref v1
    let weight ←
      argument.spread
        {
          p :=
            {
              digest := i,
              width,
              rows := i1,
              layers := i2,
              points := i3,
              combinations := i4,
              log_leaves := i5,
              positions := i6,
              tests := i7,
              work := a
            },
          pairs := v,
          shape := s,
          row := i8,
          places := i9
        } s2 w
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) acc
    let i13 := alloc.vec.Vec.len v2
    let acc1 ←
      argument.sent_poly_loop0_loop0 { start := 0#usize, «end» := i13 } rows1
        acc r weight
    ok (cont (iter1, acc1))

/-- [glaze_joined::argument::sent_poly]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.sent_poly_loop0
  (su : argument.Setup) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (width : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize) (i7 : Std.Usize)
  (a : Array Std.U32 2#usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (s : glaze_proof.pcs.Shape) (i8 : glaze_proof.poly.Interp)
  (i9 : glaze_proof.poly.Interp)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (sum : argument.Sum)
  (w : glaze_proof.field.Fp)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (argument.Sum × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, acc1) => argument.sent_poly_loop0.body su i width i1 i2 i3 i4
      i5 i6 i7 a v s i8 i9 rows1 sum w iter1 acc1)
    (iter, acc)

/-- [glaze_joined::argument::sent_poly]: loop body 3:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.sent_poly_loop1_loop0.body
  (products : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (p : Std.Usize)
  (weight : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) acc
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) weight x
    let v1 ← Slice.index_usize products p
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 x
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
    let v2 := index_mut_back f4
    let acc1 := deref_mut_back v2
    ok (cont (iter1, acc1))

/-- [glaze_joined::argument::sent_poly]: loop 3:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.sent_poly_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (products : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (p : Std.Usize) (weight : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, acc1) => argument.sent_poly_loop1_loop0.body products p weight
      iter1 acc1)
    (iter, acc)

/-- [glaze_joined::argument::sent_poly]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.sent_poly_loop1.body
  (su : argument.Setup) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (products : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (sum : argument.Sum)
  (w : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some p =>
    let i11 ← p * su.p.width
    let i12 ← p + 1#usize
    let i13 ← i12 * su.p.width
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) sum.quad { start := i11, «end» := i13 }
    let v1 ← glaze_proof.poly.Interp.coeffs i10 s1
    let s2 := alloc.vec.Vec.deref v1
    let weight ←
      argument.spread
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape := s,
          row := i9,
          places := i10
        } s2 w
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) acc
    let i14 := alloc.vec.Vec.len v2
    let acc1 ←
      argument.sent_poly_loop1_loop0 { start := 0#usize, «end» := i14 }
        products acc p weight
    ok (cont (iter1, acc1))

/-- [glaze_joined::argument::sent_poly]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.sent_poly_loop1
  (su : argument.Setup) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize)
  (a : Array Std.U32 2#usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (s : glaze_proof.pcs.Shape) (i9 : glaze_proof.poly.Interp)
  (i10 : glaze_proof.poly.Interp)
  (products : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (sum : argument.Sum)
  (w : glaze_proof.field.Fp)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, acc1) => argument.sent_poly_loop1.body su i i1 i2 i3 i4 i5 i6
      i7 i8 a v s i9 i10 products sum w iter1 acc1)
    (iter, acc)

/-- [glaze_joined::argument::sent_poly]: loop body 4:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.sent_poly_loop2.body
  (mask : Slice glaze_proof.field.Fp)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (q : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.Usize) ×
    (alloc.vec.Vec glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) acc
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let f1 ← Slice.index_usize mask i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let q1 ← alloc.vec.Vec.push q f2
    ok (cont (iter1, q1))

/-- [glaze_joined::argument::sent_poly]: loop 4:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.sent_poly_loop2
  (iter : core.ops.range.RangeInclusive Std.Usize)
  (mask : Slice glaze_proof.field.Fp)
  (acc : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (q : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, q1) => argument.sent_poly_loop2.body mask acc iter1 q1)
    (iter, q)

/-- [glaze_joined::argument::sent_poly]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.sent_poly
  (su : argument.Setup) (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (products : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (sum : argument.Sum)
  (mask : Slice glaze_proof.field.Fp) (w : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let i ← argument.Setup.domain su
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let acc ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (sum1, acc1) ←
    argument.sent_poly_loop0 su { start := 0#usize, «end» := su.p.rows }
      su.p.digest su.p.width su.p.rows su.p.layers su.p.points
      su.p.combinations su.p.log_leaves su.p.positions su.p.tests su.p.work
      su.pairs su.shape su.row su.places rows1 sum w acc
  let i1 := alloc.vec.Vec.len su.pairs
  let acc2 ←
    argument.sent_poly_loop1 su { start := 0#usize, «end» := i1 } su.p.digest
      su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
      su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape
      su.row su.places products sum1 w acc1
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) acc2
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← glaze_proof.poly.intt s w
  let i2 ← form.Params.degree su.p
  let q := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i2
  let i3 ← form.Params.degree su.p
  let iter ← core.ops.range.RangeInclusive.new 1#usize i3
  let v2 := deref_mut_back1 s1
  let acc3 := deref_mut_back v2
  argument.sent_poly_loop2 iter mask acc3 q

/-- [glaze_joined::argument::POINTS]
    Source: 'glaze/joined/src/argument.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.argument.POINTS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
      110#u8, 101#u8, 100#u8, 47#u8, 112#u8, 111#u8, 105#u8, 110#u8, 116#u8,
      115#u8
      ])

/-- [glaze_joined::argument::POSITIONS]
    Source: 'glaze/joined/src/argument.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.argument.POSITIONS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
      110#u8, 101#u8, 100#u8, 47#u8, 112#u8, 111#u8, 115#u8, 105#u8, 116#u8,
      105#u8, 111#u8, 110#u8, 115#u8
      ])

/-- [glaze_joined::argument::work_digest]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.work_digest
  (t : glaze_proof.hash.Transcript) : Result (Array Std.U8 64#usize) := do
  let d := Array.repeat 64#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 119#u8, 111#u8, 114#u8, 107#u8 ]))
  let s1 ← glaze_proof.hash.Transcript.stream t s
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut d)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let d1 := to_slice_mut_back s3
  ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) d1

/-- [glaze_joined::argument::worked]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.worked
  (label : Slice Std.U8) (bits : Std.U32) (d : Array Std.U8 64#usize)
  (counter : Std.U32) :
  Result (Option mldsa.keccak.Stream)
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice d)
  let x1 ← mldsa.keccak.Xof.with x s
  let i ← lift (UScalar.cast .U64 counter)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let s2 ← mldsa.keccak.Xof.finish x2
  let b := Array.repeat 4#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let b1 := to_slice_mut_back s5
  let i1 ← lift (core.num.U32.from_le_bytes b1)
  let i2 ← 1#u32 <<< bits
  let i3 ← i2 - 1#u32
  let i4 ← lift (i1 &&& i3)
  if i4 = 0#u32
  then ok (some s4)
  else ok none

/-- [glaze_joined::argument::work]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.work
  (label : Slice Std.U8) (bits : Std.U32) (t : glaze_proof.hash.Transcript) :
  Result (Option (Std.U32 × mldsa.keccak.Stream))
  := do
  let d ← argument.work_digest t
  let i ← argument.COUNTER_END
  let o ← tree.work label d bits i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← argument.worked label bits d val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => ok (some (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.U32 × mldsa.keccak.Stream) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.U32 × mldsa.keccak.Stream) residual

/-- [glaze_joined::argument::draw_points]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.draw_points_loop.body
  (i : Std.Usize) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec
    glaze_proof.field.Fp)) ((alloc.vec.Vec glaze_proof.field.Fp) ×
    mldsa.keccak.Stream))
  := do
  let i1 := alloc.vec.Vec.len v
  if i1 < i
  then
    let (x, s1) ← glaze_proof.hash.sample_fp s
    let i2 ← glaze_proof.field.Fp.to_u64 x
    let i3 ← 1#u64 <<< 20#i32
    if i2 >= i3
    then
      let s2 := alloc.vec.Vec.deref v
      let b ←
        core.slice.Slice.contains glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp
          s2 x
      if b
      then ok (cont (s1, v))
      else let v1 ← alloc.vec.Vec.push v x
           ok (cont (s1, v1))
    else ok (cont (s1, v))
  else ok (done (v, s))

/-- [glaze_joined::argument::draw_points]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.draw_points_loop
  (i : Std.Usize) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × mldsa.keccak.Stream)
  := do
  loop
    (fun (s1, v1) => argument.draw_points_loop.body i s1 v1)
    (s, v)

/-- [glaze_joined::argument::draw_points]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.draw_points
  (p : form.Params) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × mldsa.keccak.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp p.points
  argument.draw_points_loop p.points s v

/-- [glaze_joined::argument::draw_positions]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.draw_positions_loop.body
  (i : Std.U32) (i1 : Std.Usize) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize))
    (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize)))
  := do
  let i2 := alloc.vec.Vec.len v
  if i2 < i1
  then
    let i3 ← 1#usize <<< i
    let (x, s1) ← glaze_proof.hash.sample_index s i3
    let s2 := alloc.vec.Vec.deref v
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s2 x
    if b
    then ok (cont (s1, v))
    else let v1 ← alloc.vec.Vec.push v x
         ok (cont (s1, v1))
  else ok (done (s, v))

/-- [glaze_joined::argument::draw_positions]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.draw_positions_loop
  (i : Std.U32) (i1 : Std.Usize) (s : mldsa.keccak.Stream)
  (v : alloc.vec.Vec Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (s1, v1) => argument.draw_positions_loop.body i i1 s1 v1)
    (s, v)

/-- [glaze_joined::argument::draw_positions]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.draw_positions
  (p : form.Params) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.Usize) × mldsa.keccak.Stream)
  := do
  let v := alloc.vec.Vec.with_capacity Std.Usize p.positions
  let (s1, v1) ← argument.draw_positions_loop p.log_leaves p.positions s v
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← core.slice.Slice.sort_unstable core.cmp.OrdUsize s2
  let v2 := deref_mut_back s3
  ok (v2, s1)

/-- [glaze_joined::argument::absorb_polys]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.absorb_polys_loop.body
  (q : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (t : glaze_proof.hash.Transcript) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    glaze_proof.hash.Transcript) glaze_proof.hash.Transcript)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let s ←
      lift (Array.to_slice
        (Array.make 10#usize [
          112#u8, 111#u8, 108#u8, 121#u8, 110#u8, 111#u8, 109#u8, 105#u8,
          97#u8, 108#u8
          ]))
    let v ← Slice.index_usize q k
    let s1 := alloc.vec.Vec.deref v
    let t1 ← glaze_proof.hash.Transcript.absorb_fps t s s1
    ok (cont (iter1, t1))

/-- [glaze_joined::argument::absorb_polys]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.absorb_polys_loop
  (iter : core.ops.range.Range Std.Usize) (t : glaze_proof.hash.Transcript)
  (q : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result glaze_proof.hash.Transcript
  := do
  loop
    (fun (iter1, t1) => argument.absorb_polys_loop.body q iter1 t1)
    (iter, t)

/-- [glaze_joined::argument::absorb_polys]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.absorb_polys
  (t : glaze_proof.hash.Transcript)
  (q : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result glaze_proof.hash.Transcript
  := do
  let i := Slice.len q
  argument.absorb_polys_loop { start := 0#usize, «end» := i } t q

/-- [glaze_joined::argument::absorb_values]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.absorb_values
  (t : glaze_proof.hash.Transcript) (counter : Std.U32)
  (v : Slice glaze_proof.field.Fp) (masked : Slice glaze_proof.field.Fp) :
  Result glaze_proof.hash.Transcript
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 117#u8, 110#u8, 116#u8, 101#u8, 114#u8
        ]))
  let i ← lift (UScalar.cast .U64 counter)
  let t1 ← glaze_proof.hash.Transcript.absorb_number t s i
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 118#u8, 97#u8, 108#u8, 117#u8, 101#u8, 115#u8 ]))
  let t2 ← glaze_proof.hash.Transcript.absorb_fps t1 s1 v
  let s2 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        109#u8, 97#u8, 115#u8, 107#u8, 101#u8, 100#u8, 32#u8, 118#u8, 97#u8,
        108#u8, 117#u8, 101#u8, 115#u8
        ]))
  glaze_proof.hash.Transcript.absorb_fps t2 s2 masked

/-- [glaze_joined::argument::is_solved]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.is_solved_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let i11 ← «at» / s.nu
    let i12 ←
      argument.Setup.solved
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape := s,
          row := i9,
          places := i10
        } i11 k
    ok (cont (iter1, found || («at» = i12)))

/-- [glaze_joined::argument::is_solved]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.is_solved_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  («at» : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => argument.is_solved_loop.body i i1 i2 i3 i4 i5 i6 i7
      i8 a v s i9 i10 «at» iter1 found1)
    (iter, found)

/-- [glaze_joined::argument::is_solved]:
    Source: 'glaze/joined/src/argument.rs' -/
@[reducible]
def _root_.glaze_joined.argument.is_solved
  (su : argument.Setup) («at» : Std.Usize) : Result Bool := do
  argument.is_solved_loop { start := 0#usize, «end» := su.p.combinations }
    su.p.digest su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
    su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape
    su.row su.places «at» false

/-- [glaze_joined::argument::write_values]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.write_values_loop.body
  (su : argument.Setup) (v : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer)
    argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let b ← argument.is_solved su «at»
    if b
    then ok (cont (iter1, out))
    else
      let i ← «at» + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice glaze_proof.field.Fp) v
          { start := «at», «end» := i }
      let out1 ← argument.Writer.fps out s
      ok (cont (iter1, out1))

/-- [glaze_joined::argument::write_values]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.write_values_loop
  (iter : core.ops.range.Range Std.Usize) (su : argument.Setup)
  (v : Slice glaze_proof.field.Fp) (out : argument.Writer) :
  Result argument.Writer
  := do
  loop
    (fun (iter1, out1) => argument.write_values_loop.body su v iter1 out1)
    (iter, out)

/-- [glaze_joined::argument::write_values]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.write_values
  (su : argument.Setup) (v : Slice glaze_proof.field.Fp)
  (out : argument.Writer) :
  Result argument.Writer
  := do
  let i := Slice.len v
  argument.write_values_loop { start := 0#usize, «end» := i } su v out

/-- [glaze_joined::argument::write_nodes]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.write_nodes_loop.body
  (nodes : Slice (Array Std.U8 64#usize)) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : argument.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer)
    argument.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize nodes i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := size }
    let out1 ← argument.Writer.bytes out s
    ok (cont (iter1, out1))

/-- [glaze_joined::argument::write_nodes]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.write_nodes_loop
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U8 64#usize)) (size : Std.Usize)
  (out : argument.Writer) :
  Result argument.Writer
  := do
  loop
    (fun (iter1, out1) => argument.write_nodes_loop.body nodes size iter1 out1)
    (iter, out)

/-- [glaze_joined::argument::write_nodes]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.write_nodes
  (nodes : Slice (Array Std.U8 64#usize)) (size : Std.Usize)
  (out : argument.Writer) :
  Result argument.Writer
  := do
  let i := Slice.len nodes
  argument.write_nodes_loop { start := 0#usize, «end» := i } nodes size out

/-- [glaze_joined::argument::with_gaps]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.with_gaps_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.Usize) (i17 : Std.U32) (i18 : glaze_proof.poly.Interp)
  (i19 : glaze_proof.poly.Interp) (i20 : glaze_proof.poly.Interp)
  (sent : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec glaze_proof.field.Fp) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × Std.Usize) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v4)
  | some «at» =>
    let b ←
      argument.is_solved
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape :=
            {
              lp := i9,
              mu := i10,
              beta := i11,
              degs := v1,
              cols := v2,
              first := v3,
              nu := i12,
              nc := i13,
              nr := i14,
              queries := i15,
              eta := i16,
              log_n := i17,
              lvcs := i18
            },
          row := i19,
          places := i20
        } «at»
    if b
    then ok (cont (iter1, v4, next))
    else
      let f ← Slice.index_usize sent next
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) v4 «at»
      let next1 ← next + 1#usize
      let v5 := index_mut_back f
      ok (cont (iter1, v5, next1))

/-- [glaze_joined::argument::with_gaps]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.with_gaps_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.Usize) (i17 : Std.U32) (i18 : glaze_proof.poly.Interp)
  (i19 : glaze_proof.poly.Interp) (i20 : glaze_proof.poly.Interp)
  (sent : Slice glaze_proof.field.Fp) (v4 : alloc.vec.Vec glaze_proof.field.Fp)
  (next : Std.Usize) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v5, next1) => argument.with_gaps_loop.body i i1 i2 i3 i4 i5 i6
      i7 i8 a v i9 i10 i11 v1 v2 v3 i12 i13 i14 i15 i16 i17 i18 i19 i20 sent
      iter1 v5 next1)
    (iter, v4, next)

/-- [glaze_joined::argument::with_gaps]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.with_gaps
  (su : argument.Setup) (sent : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let i ← su.p.points * su.shape.nu
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i
  let i1 := alloc.vec.Vec.len v
  argument.with_gaps_loop { start := 0#usize, «end» := i1 } su.p.digest
    su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
    su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape.lp
    su.shape.mu su.shape.beta su.shape.degs su.shape.cols su.shape.first
    su.shape.nu su.shape.nc su.shape.nr su.shape.queries su.shape.eta
    su.shape.log_n su.shape.lvcs su.row su.places sent v 0#usize

/-- [glaze_joined::argument::front]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.front_loop0_loop0.body
  (rows1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (a : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) rows1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v1 a
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 x
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) rows1
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v3 b
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v4 x
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let v5 ← alloc.vec.Vec.push v f2
    ok (cont (iter1, v5))

/-- [glaze_joined::argument::front]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.front_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (a : Std.Usize) (b : Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => argument.front_loop0_loop0.body rows1 a b iter1 v1)
    (iter, v)

/-- [glaze_joined::argument::front]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.front_loop0.body
  (p : form.Params) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (s : glaze_proof.pcs.Shape) (i : glaze_proof.poly.Interp)
  (i1 : glaze_proof.poly.Interp)
  (rows1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (iter : core.ops.range.Range Std.Usize)
  (products : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some i2 =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v i2
    let i3 ←
      argument.Setup.domain
        { p, pairs := v, shape := s, row := i, places := i1 }
    let v1 := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i3
    let i4 ←
      argument.Setup.domain
        { p, pairs := v, shape := s, row := i, places := i1 }
    let v2 ←
      argument.front_loop0_loop0 { start := 0#usize, «end» := i4 } rows1 a b v1
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) products
    let v4 ← alloc.vec.Vec.push v3 v2
    let products1 := deref_mut_back v4
    ok (cont (iter1, products1))

/-- [glaze_joined::argument::front]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.front_loop0
  (iter : core.ops.range.Range Std.Usize) (p : form.Params)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i : glaze_proof.poly.Interp) (i1 : glaze_proof.poly.Interp)
  (rows1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp)))
  (products : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, products1) => argument.front_loop0.body p v s i i1 rows1 iter1
      products1)
    (iter, products)

/-- [glaze_joined::argument::front]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.front_loop1.body
  (p : form.Params) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (s : glaze_proof.pcs.Shape) (i : glaze_proof.poly.Interp)
  (i1 : glaze_proof.poly.Interp) (c : argument.Committed)
  (sums : Slice argument.Sum) (i2 : Std.Usize) (w : glaze_proof.field.Fp)
  (rows1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp)))
  (products : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (iter : core.ops.range.Range Std.Usize)
  (out : argument.Writer)
  (q : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × argument.Writer ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    (argument.Committed × argument.Writer × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out, q))
  | some k =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) q
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) rows1
    let s1 := alloc.vec.Vec.deref v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) products
    let s2 := alloc.vec.Vec.deref v3
    let s3 ← Slice.index_usize sums k
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) c.polys
    let i3 ← 1#usize + i2
    let i4 ← i3 + k
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v4 i4
    let s4 := alloc.vec.Vec.deref v5
    let v6 ←
      argument.sent_poly { p, pairs := v, shape := s, row := i, places := i1 }
        s1 s2 s3 s4 w
    let v7 ← alloc.vec.Vec.push v1 v6
    let q1 := deref_mut_back v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) q1
    let v9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v8 k
    let s5 := alloc.vec.Vec.deref v9
    let out1 ← argument.Writer.fps out s5
    ok (cont (iter1, out1, q1))

/-- [glaze_joined::argument::front]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.front_loop1
  (iter : core.ops.range.Range Std.Usize) (p : form.Params)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i : glaze_proof.poly.Interp) (i1 : glaze_proof.poly.Interp)
  (c : argument.Committed) (sums : Slice argument.Sum) (out : argument.Writer)
  (i2 : Std.Usize) (w : glaze_proof.field.Fp)
  (rows1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp)))
  (products : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp)))
  (q : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  :
  Result (argument.Committed × argument.Writer × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  loop
    (fun (iter1, out1, q1) => argument.front_loop1.body p v s i i1 c sums i2 w
      rows1 products iter1 out1 q1)
    (iter, out, q)

/-- [glaze_joined::argument::front]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.front
  (su : argument.Setup) (c : argument.Committed)
  (offsets : Slice glaze_proof.field.Fp) (sums : Slice argument.Sum)
  (t : glaze_proof.hash.Transcript) (out : argument.Writer) :
  Result (Bool × glaze_proof.hash.Transcript × argument.Writer)
  := do
  let i ← argument.Setup.domain su
  let w ← glaze_proof.field.Fp.root_of_unity i
  let rows1 ← argument.witness_rows su c offsets w
  let i1 := alloc.vec.Vec.len su.pairs
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp) i1
  let products ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  let i2 := alloc.vec.Vec.len su.pairs
  let products1 ←
    argument.front_loop0 { start := 0#usize, «end» := i2 } su.p su.pairs
      su.shape su.row su.places rows1 products
  let v1 :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp)
      su.p.combinations
  let q ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v1
  let (c1, out1, q1) ←
    argument.front_loop1 { start := 0#usize, «end» := su.p.combinations } 
      su.p su.pairs su.shape su.row su.places c sums out su.p.rows w rows1
      products1 q
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) q1
  let s := alloc.vec.Vec.deref v2
  let t1 ← argument.absorb_polys t s
  let i3 ← Array.index_usize su.p.work 0#usize
  let o ← argument.work argument.POINTS i3 t1
  match o with
  | none => ok (false, t1, out1)
  | some p =>
    let (first, s1) := p
    let (points, _) ← argument.draw_points su.p s1
    let s2 := alloc.vec.Vec.deref points
    let (v3, masked) ← glaze_proof.pcs.Batch.evals c1.batch su.shape s2
    let v4 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v3
    let masked1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked
    let i4 ← lift (UScalar.cast .U64 first)
    let out2 ← argument.Writer.bits out1 i4 32#u32
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v4
    let s3 := alloc.vec.Vec.deref v5
    let out3 ← argument.write_values su s3 out2
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s4 := alloc.vec.Vec.deref v6
    let out4 ← argument.Writer.fps out3 s4
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v4
    let s5 := alloc.vec.Vec.deref v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s6 := alloc.vec.Vec.deref v8
    let t2 ← argument.absorb_values t1 first s5 s6
    ok (true, t2, out4)

/-- [glaze_joined::argument::back]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.back
  (su : argument.Setup) (context : Slice Std.U8) (c : argument.Committed)
  (positions : Slice Std.Usize) (out : argument.Writer) :
  Result argument.Writer
  := do
  let h ← tree.hashers su.p context
  let (columns, _, nodes) ←
    glaze_proof.pcs.Batch.open c.batch su.shape positions h
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) columns
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let out1 ← argument.Writer.fps out s
  let s1 := alloc.vec.Vec.deref nodes
  argument.write_nodes s1 su.p.digest out1

/-- [glaze_joined::argument::finish]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.finish
  (su : argument.Setup) (context : Slice Std.U8) (c : argument.Committed)
  (offsets : Slice glaze_proof.field.Fp) (sums : Slice argument.Sum)
  (t : glaze_proof.hash.Transcript) (out : argument.Writer) :
  Result (Bool × argument.Writer)
  := do
  let (b, t1, out1) ← argument.front su c offsets sums t out
  if b
  then
    let i ← Array.index_usize su.p.work 1#usize
    let o ← argument.work argument.POSITIONS i t1
    match o with
    | none => ok (false, out1)
    | some p =>
      let (second, s) := p
      let i1 ← lift (UScalar.cast .U64 second)
      let out2 ← argument.Writer.bits out1 i1 32#u32
      let (v, _) ← argument.draw_positions su.p s
      let s1 := alloc.vec.Vec.deref v
      let out3 ← argument.back su context c s1 out2
      ok (true, out3)
  else ok (false, out1)

/-- [glaze_joined::argument::with_constant]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.with_constant_loop.body
  (i : glaze_proof.poly.Interp) (whole : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let s := alloc.vec.Vec.deref whole
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) i.points c
    let f1 ← glaze_proof.poly.eval s f
    let sum1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign sum f1
    ok (cont (iter1, sum1))

/-- [glaze_joined::argument::with_constant]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.with_constant_loop
  (iter : core.ops.range.Range Std.Usize) (i : glaze_proof.poly.Interp)
  (whole : alloc.vec.Vec glaze_proof.field.Fp) (sum : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, sum1) => argument.with_constant_loop.body i whole iter1 sum1)
    (iter, sum)

/-- [glaze_joined::argument::with_constant]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.with_constant
  (su : argument.Setup) (q : Slice glaze_proof.field.Fp)
  (target : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let i := Slice.len q
  let i1 ← i + 1#usize
  let whole := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i1
  let whole1 ← alloc.vec.Vec.push whole glaze_proof.field.Fp.ZERO
  let whole2 ←
    alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
      whole1 q
  let sum ←
    argument.with_constant_loop { start := 0#usize, «end» := su.p.width }
      su.places whole2 glaze_proof.field.Fp.ZERO
  let f ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub target sum
  let i2 ← lift (UScalar.cast .U64 su.p.width)
  let f1 ← glaze_proof.field.Fp.new i2
  let f2 ← glaze_proof.field.Fp.inverse f1
  let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) whole2 0#usize
  ok (index_mut_back f3)

/-- [glaze_joined::argument::with_constants]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.with_constants_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (sent : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (sums : Slice argument.Sum) (iter : core.ops.range.Range Std.Usize)
  (q : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some k =>
    let v1 ← Slice.index_usize sent k
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← Slice.index_usize sums k
    let v2 ←
      argument.with_constant
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape := s,
          row := i9,
          places := i10
        } s1 s2.target
    let q1 ← alloc.vec.Vec.push q v2
    ok (cont (iter1, q1))

/-- [glaze_joined::argument::with_constants]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.with_constants_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (sent : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (sums : Slice argument.Sum)
  (q : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, q1) => argument.with_constants_loop.body i i1 i2 i3 i4 i5 i6
      i7 i8 a v s i9 i10 sent sums iter1 q1)
    (iter, q)

/-- [glaze_joined::argument::with_constants]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.with_constants
  (su : argument.Setup) (sent : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (sums : Slice argument.Sum) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let q :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp)
      su.p.combinations
  argument.with_constants_loop { start := 0#usize, «end» := su.p.combinations }
    su.p.digest su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
    su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape
    su.row su.places sent sums q

/-- [glaze_joined::argument::at_point]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.at_point_loop0.body
  (su : argument.Setup) (sum : argument.Sum)
  (weights : Slice glaze_proof.field.Fp) (rows1 : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (acc : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    (argument.Sum × glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, acc))
  | some r =>
    let i ← r * su.p.width
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_proof.field.Fp) sum.lin { start := i }
    let f ← glaze_proof.poly.dot s weights su.p.width
    let f1 ← Slice.index_usize rows1 r
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let acc1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign acc f2
    ok (cont (iter1, acc1))

/-- [glaze_joined::argument::at_point]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.at_point_loop0
  (su : argument.Setup) (iter : core.ops.range.Range Std.Usize)
  (sum : argument.Sum) (weights : Slice glaze_proof.field.Fp)
  (rows1 : Slice glaze_proof.field.Fp) (acc : glaze_proof.field.Fp) :
  Result (argument.Sum × glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, acc1) => argument.at_point_loop0.body su sum weights rows1
      iter1 acc1)
    (iter, acc)

/-- [glaze_joined::argument::at_point]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.at_point_loop1.body
  (su : argument.Setup) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (sum : argument.Sum) (weights : Slice glaze_proof.field.Fp)
  (rows1 : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (acc : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some p =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v p
    let i ← p * su.p.width
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        glaze_proof.field.Fp) sum.quad { start := i }
    let f ← glaze_proof.poly.dot s weights su.p.width
    let f1 ← Slice.index_usize rows1 a
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let f3 ← Slice.index_usize rows1 b
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f3
    let acc1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign acc f4
    ok (cont (iter1, acc1))

/-- [glaze_joined::argument::at_point]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.at_point_loop1
  (su : argument.Setup) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (sum : argument.Sum)
  (weights : Slice glaze_proof.field.Fp) (rows1 : Slice glaze_proof.field.Fp)
  (acc : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, acc1) => argument.at_point_loop1.body su v sum weights rows1
      iter1 acc1)
    (iter, acc)

/-- [glaze_joined::argument::at_point]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.at_point
  (su : argument.Setup) (sum : argument.Sum)
  (weights : Slice glaze_proof.field.Fp) (rows1 : Slice glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  let (sum1, acc) ←
    argument.at_point_loop0 su { start := 0#usize, «end» := su.p.rows } sum
      weights rows1 glaze_proof.field.Fp.ZERO
  let i := alloc.vec.Vec.len su.pairs
  argument.at_point_loop1 su { start := 0#usize, «end» := i } su.pairs sum1
    weights rows1 acc

/-- [glaze_joined::argument::solve]: loop body 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.solve_loop0_loop0.body
  (offsets : Slice glaze_proof.field.Fp) (v : Slice glaze_proof.field.Fp)
  (sh : glaze_proof.pcs.Shape) (i : Std.Usize) (i1 : Std.Usize)
  (wide : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (rows1 : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (glaze_proof.pcs.Shape × (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sh, rows1))
  | some r =>
    let i2 ← i1 * sh.nu
    let i3 ← i2 + 1#usize
    let i4 ← i3 + r
    let f ← Slice.index_usize v i4
    let i5 ← r * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice glaze_proof.field.Fp)
        offsets { start := i5 }
    let s1 := alloc.vec.Vec.deref wide
    let f1 ← glaze_proof.poly.dot s s1 i
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let rows2 ← alloc.vec.Vec.push rows1 f2
    ok (cont (iter1, rows2))

/-- [glaze_joined::argument::solve]: loop 1:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.solve_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (offsets : Slice glaze_proof.field.Fp) (v : Slice glaze_proof.field.Fp)
  (sh : glaze_proof.pcs.Shape) (i : Std.Usize) (i1 : Std.Usize)
  (wide : alloc.vec.Vec glaze_proof.field.Fp)
  (rows1 : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (glaze_proof.pcs.Shape × (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, rows2) => argument.solve_loop0_loop0.body offsets v sh i i1
      wide iter1 rows2)
    (iter, rows1)

/-- [glaze_joined::argument::solve]: loop body 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.solve_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (sums : Slice argument.Sum) (q : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (last : Std.Usize) (i11 : Std.Usize) (e : glaze_proof.field.Fp)
  (narrow : alloc.vec.Vec glaze_proof.field.Fp)
  (rows1 : alloc.vec.Vec glaze_proof.field.Fp) (step : glaze_proof.field.Fp)
  («end» : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v1 : Slice glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp)) (Slice glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k =>
    let «at» ←
      argument.Setup.solved
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape := s,
          row := i9,
          places := i10
        } i11 k
    let i12 ← «at» + 1#usize
    let i13 ← «at» + last
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) v1 { start := i12, «end» := i13 }
    let f ← glaze_proof.poly.eval s1 step
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f step
    let i14 ← «at» + last
    let f2 ← Slice.index_usize v1 i14
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 «end»
    let rest ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f3
    let v2 ← Slice.index_usize q k
    let s2 := alloc.vec.Vec.deref v2
    let f4 ← glaze_proof.poly.eval s2 e
    let s3 ← Slice.index_usize sums k
    let s4 := alloc.vec.Vec.deref narrow
    let s5 := alloc.vec.Vec.deref rows1
    let f5 ←
      argument.at_point
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape := s,
          row := i9,
          places := i10
        } s3 s4 s5
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f5
    let f7 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f6 rest
    let s6 ← Slice.update v1 «at» f7
    ok (cont (iter1, s6))

/-- [glaze_joined::argument::solve]: loop 2:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.solve_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (s : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (sums : Slice argument.Sum) (q : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (v1 : Slice glaze_proof.field.Fp) (last : Std.Usize) (i11 : Std.Usize)
  (e : glaze_proof.field.Fp) (narrow : alloc.vec.Vec glaze_proof.field.Fp)
  (rows1 : alloc.vec.Vec glaze_proof.field.Fp) (step : glaze_proof.field.Fp)
  («end» : glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v2) => argument.solve_loop0_loop1.body i i1 i2 i3 i4 i5 i6 i7
      i8 a v s i9 i10 sums q last i11 e narrow rows1 step «end» iter1 v2)
    (iter, v1)

/-- [glaze_joined::argument::solve]: loop body 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.argument.solve_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (sh : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (offsets : Slice glaze_proof.field.Fp) (sums : Slice argument.Sum)
  (q : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (points : Slice glaze_proof.field.Fp) (i11 : Std.Usize) (i12 : Std.Usize)
  (i13 : Std.Usize) (last : Std.Usize)
  (inverses : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (v1 : Slice glaze_proof.field.Fp)
  (sh1 : glaze_proof.pcs.Shape) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    glaze_proof.field.Fp) × glaze_proof.pcs.Shape) (Slice
    glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i14 =>
    let e ← Slice.index_usize points i14
    let wide ← glaze_proof.poly.Interp.weights i9 e
    let narrow ← glaze_proof.poly.Interp.weights i10 e
    let rows1 := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i12
    let (sh2, rows2) ←
      argument.solve_loop0_loop0 { start := 0#usize, «end» := i12 } offsets v1
        sh1 i11 i14 wide rows1
    let i15 ← lift (UScalar.cast .U64 i11)
    let step ← glaze_proof.field.Fp.pow e i15
    let i16 ← lift (UScalar.cast .U64 last)
    let f ← glaze_proof.field.Fp.pow step i16
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) inverses i14
    let i17 ←
      argument.Setup.down
        {
          p :=
            {
              digest := i,
              width := i1,
              rows := i2,
              layers := i3,
              points := i4,
              combinations := i5,
              log_leaves := i6,
              positions := i7,
              tests := i8,
              work := a
            },
          pairs := v,
          shape := sh,
          row := i9,
          places := i10
        }
    let i18 ← lift (UScalar.cast .U64 i17)
    let f2 ← glaze_proof.field.Fp.pow f1 i18
    let «end» ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
    let v2 ←
      argument.solve_loop0_loop1 { start := 0#usize, «end» := i13 } i i1 i2 i3
        i4 i5 i6 i7 i8 a v sh i9 i10 sums q v1 last i14 e narrow rows2 step
        «end»
    ok (cont (iter1, v2, sh2))

/-- [glaze_joined::argument::solve]: loop 0:
    Source: 'glaze/joined/src/argument.rs' -/
@[rust_loop]
def _root_.glaze_joined.argument.solve_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.U32 2#usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (sh : glaze_proof.pcs.Shape)
  (i9 : glaze_proof.poly.Interp) (i10 : glaze_proof.poly.Interp)
  (offsets : Slice glaze_proof.field.Fp) (sums : Slice argument.Sum)
  (q : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (points : Slice glaze_proof.field.Fp) (v1 : Slice glaze_proof.field.Fp)
  (sh1 : glaze_proof.pcs.Shape) (i11 : Std.Usize) (i12 : Std.Usize)
  (i13 : Std.Usize) (last : Std.Usize)
  (inverses : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v2, sh2) => argument.solve_loop0.body i i1 i2 i3 i4 i5 i6 i7
      i8 a v sh i9 i10 offsets sums q points i11 i12 i13 last inverses iter1 v2
      sh2)
    (iter, v1, sh1)

/-- [glaze_joined::argument::solve]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.solve
  (su : argument.Setup) (offsets : Slice glaze_proof.field.Fp)
  (sums : Slice argument.Sum) (q : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (points : Slice glaze_proof.field.Fp) (v : Slice glaze_proof.field.Fp) :
  Result (Slice glaze_proof.field.Fp)
  := do
  let i ← form.Params.mask_columns su.p
  let last ← i - 1#usize
  let inverses ←
    alloc.slice.Slice.to_vec glaze_proof.field.Fp.Insts.CoreCloneClone points
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut inverses)
  let s1 ← glaze_proof.field.batch_inverse s
  let inverses1 := deref_mut_back s1
  argument.solve_loop0 { start := 0#usize, «end» := su.p.points } su.p.digest
    su.p.width su.p.rows su.p.layers su.p.points su.p.combinations
    su.p.log_leaves su.p.positions su.p.tests su.p.work su.pairs su.shape
    su.row su.places offsets sums q points v su.shape su.p.width su.p.rows
    su.p.combinations last inverses1

/-- [glaze_joined::argument::check_front]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.check_front
  (su : argument.Setup) (offsets : Slice glaze_proof.field.Fp)
  (sums : Slice argument.Sum) (t : glaze_proof.hash.Transcript)
  (r : glaze_proof.pack.Reader) :
  Result ((Option argument.Claimed) × glaze_proof.hash.Transcript ×
    glaze_proof.pack.Reader)
  := do
  let i ← form.Params.degree su.p
  let (sent, r1) ← glaze_proof.pack.Reader.rows r su.p.combinations i
  let s := alloc.vec.Vec.deref sent
  let t1 ← argument.absorb_polys t s
  let (i1, r2) ← glaze_proof.pack.Reader.bits r1 32#u32
  let first ← lift (UScalar.cast .U32 i1)
  let i2 ← Array.index_usize su.p.work 0#usize
  let a ← argument.work_digest t1
  let o ← argument.worked argument.POINTS i2 a first
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (points, _) ← argument.draw_points su.p val
    let i3 ← su.shape.nu - su.p.combinations
    let i4 ← su.p.points * i3
    let (v, r3) ← glaze_proof.pack.Reader.fps r2 i4
    let s1 := alloc.vec.Vec.deref v
    let v1 ← argument.with_gaps su s1
    let i5 ← su.p.points * su.shape.beta
    let i6 ← i5 * su.p.positions
    let (masked, r4) ← glaze_proof.pack.Reader.fps r3 i6
    let s2 := alloc.vec.Vec.deref sent
    let v2 ← argument.with_constants su s2 sums
    let s3 := alloc.vec.Vec.deref v2
    let s4 := alloc.vec.Vec.deref points
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s6 ← argument.solve su offsets sums s3 s4 s5
    let v3 := deref_mut_back s6
    let s7 := alloc.vec.Vec.deref v3
    let s8 := alloc.vec.Vec.deref masked
    let t2 ← argument.absorb_values t1 first s7 s8
    ok (some { points, v := v3, masked }, t2, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        argument.Claimed residual
    ok (o1, t1, r2)

/-- [glaze_joined::argument::check_back]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.check_back
  (su : argument.Setup) (context : Slice Std.U8) (root : Array Std.U8 64#usize)
  (test : Slice glaze_proof.field.Fp)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (claimed : argument.Claimed) (positions : Slice Std.Usize)
  (r : glaze_proof.pack.Reader) :
  Result ((Option Std.Usize) × glaze_proof.pack.Reader)
  := do
  let i ← glaze_proof.pcs.Shape.column_len su.shape
  let i1 ← su.p.positions * i
  let (columns, r1) ← glaze_proof.pack.Reader.fps r i1
  let i2 ← glaze_proof.hash.nodes_needed positions su.p.log_leaves
  let (nodes, r2) ← glaze_proof.pack.Reader.digests r1 i2 su.p.digest
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      glaze_proof.field.Fp) claimed.v ()
  let vbar ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      glaze_proof.field.Fp) claimed.masked ()
  let s := alloc.vec.Vec.deref columns
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 := alloc.vec.Vec.deref nodes
  let s3 := alloc.vec.Vec.deref claimed.points
  let h ← tree.hashers su.p context
  let o ←
    glaze_proof.pcs.check su.shape
      { root, test, v, vbar, cols := s, salts := s1, nodes := s2 } gamma s3
      positions h
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i3 := alloc.vec.Vec.len nodes
    ok (some i3, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
    ok (o1, r2)

/-- [glaze_joined::argument::check]:
    Source: 'glaze/joined/src/argument.rs' -/
def _root_.glaze_joined.argument.check
  (su : argument.Setup) (context : Slice Std.U8) (root : Array Std.U8 64#usize)
  (test : Slice glaze_proof.field.Fp) (offsets : Slice glaze_proof.field.Fp)
  (sums : Slice argument.Sum) (t : glaze_proof.hash.Transcript)
  (r : glaze_proof.pack.Reader) :
  Result ((Option Std.Usize) × glaze_proof.pack.Reader)
  := do
  let (o, t1, r1) ← argument.check_front su offsets sums t r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (i, r2) ← glaze_proof.pack.Reader.bits r1 32#u32
    let second ← lift (UScalar.cast .U32 i)
    let i1 ← Array.index_usize su.p.work 1#usize
    let a ← argument.work_digest t1
    let o1 ← argument.worked argument.POSITIONS i1 a second
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (positions, _) ← argument.draw_positions su.p val1
      let v ← argument.test_challenge su context root
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref positions
      argument.check_back su context root test s val s1 r2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Std.Usize residual
      ok (o2, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
    ok (o1, r1)

end glaze_joined
