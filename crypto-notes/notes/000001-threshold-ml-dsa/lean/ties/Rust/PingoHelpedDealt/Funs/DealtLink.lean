-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.Pingo.Models
import Rust.PingoHelpedDealt.Funs.DealtFold
import Rust.PingoHelpedDealt.Funs.DealtFp
import Rust.PingoHelpedDealt.Funs.DealtGf
import Rust.PingoHelpedDealt.Funs.DealtRelation
import Rust.PingoHelpedDealt.Funs.DealtRelationRows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::link::TESTS]
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.link.TESTS : Std.Usize := 160#usize

/-- [glaze_helped::dealt::link::SCALE]
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.link.SCALE : dealt.relation.rows.Scale :=
  { b0 := 1100000#i64, bits := 26#u32 }

/-- [glaze_helped::dealt::link::FOLDING]
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.link.FOLDING : Str := Rust.toStr "pingo/dealt-link-fold"

/-- [glaze_helped::dealt::link::width]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.width (m : Std.Usize) : Result Std.Usize := do
  let i ← m + 2#usize
  let i1 ← pingo.tree.depth i
  i1 - 1#usize

/-- [glaze_helped::dealt::link::bits]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.bits (m : Std.Usize) : Result Std.Usize := do
  let i ← m + dealt.link.TESTS
  let i1 ← dealt.link.width m
  let i2 ← dealt.link.TESTS * i1
  i + i2

/-- [glaze_helped::dealt::link::levels]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.levels (m : Std.Usize) : Result Std.Usize := do
  let i ← dealt.link.bits m
  let i1 ← i + 1#usize
  pingo.tree.depth i1

/-- [glaze_helped::dealt::link::entries]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.entries (m : Std.Usize) : Result Std.Usize := do
  let i ← dealt.link.width m
  let i1 ← dealt.link.TESTS * i
  i1 + dealt.relation.rows.ROWS

/-- [glaze_helped::dealt::link::sharings]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.sharings (m : Std.Usize) : Result Std.Usize := do
  let i ← dealt.link.entries m
  let i1 ← dealt.link.levels m
  let i2 ← 2#usize * i1
  let i3 ← i2 + 1#usize
  let i4 ← 3#usize * i3
  i + i4

/-- [glaze_helped::dealt::link::body_len]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.body_len (m : Std.Usize) : Result Std.Usize := do
  let i ← dealt.link.TESTS / 8#usize
  let i1 ← dealt.link.sharings m
  let i2 ← dealt.fp.BYTES * i1
  let i3 ← i + i2
  let i4 ← dealt.relation.rows.Scale.len dealt.link.SCALE
  i3 + i4

/-- [glaze_helped::dealt::link::{impl core::clone::Clone for glaze_helped::dealt::link::Statement<'a>}::clone]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Statement.Insts.CoreCloneClone.clone
  (self : dealt.link.Statement) : Result dealt.link.Statement := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::link::{impl core::clone::Clone for glaze_helped::dealt::link::Statement<'a>}]
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.link.Statement.Insts.CoreCloneClone : core.clone.Clone
  dealt.link.Statement := {
  clone := dealt.link.Statement.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::link::{impl core::marker::Copy for glaze_helped::dealt::link::Statement<'a>}]
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.link.Statement.Insts.CoreMarkerCopy : core.marker.Copy
  dealt.link.Statement := {
  cloneInst := dealt.link.Statement.Insts.CoreCloneClone
}

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Tests}::new]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Tests.new
  (tr : Array Std.U8 64#usize) (party : Std.Usize) (m : Std.Usize) :
  Result dealt.link.Tests
  := do
  let s ← lift (Array.to_slice tr)
  let a ← pingo.hash.number party
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s3 ← pingo.hash.xof (Rust.toStr "pingo/dealt-tests") s2
  let i ← core.num.Usize.div_ceil m 8#usize
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  ok (s3, v)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Tests}::row]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.Tests.row_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I32))
    (Slice Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← s / 8#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← s % 8#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (UScalar.hcast .I32 i3)
    let i5 ← lift (i4 &&& 1#i32)
    let s1 ← Slice.update out s i5
    ok (cont (iter1, s1))

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Tests}::row]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.Tests.row_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (out : Slice Std.I32) :
  Result (Slice Std.I32)
  := do
  loop
    (fun (iter1, out1) => dealt.link.Tests.row_loop.body v iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Tests}::row]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Tests.row
  (self : dealt.link.Tests) (out : Slice Std.I32) :
  Result (dealt.link.Tests × (Slice Std.I32))
  := do
  let (s, v) := self
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let i := Slice.len out
  let v1 := deref_mut_back s3
  let out1 ← dealt.link.Tests.row_loop { start := 0#usize, «end» := i } v1 out
  ok ((s2, v1), out1)

/-- [glaze_helped::dealt::link::opening]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.opening
  (st : dealt.link.Statement) (parities : Slice Std.U8) (halves : Slice Std.U8)
  :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 100#u8, 101#u8, 97#u8,
        108#u8, 116#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 45#u8, 114#u8,
        111#u8, 119#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice st.tr)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let a ← pingo.hash.number st.party
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let s3 ← lift (Array.to_slice st.root)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let x4 ← mldsa.keccak.Xof.absorb_string x3 st.pool
  let x5 ← mldsa.keccak.Xof.absorb_string x4 parities
  mldsa.keccak.Xof.absorb_string x5 halves

/-- [glaze_helped::dealt::link::weights]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.weights
  (m : Std.Usize) (h : Array Std.U8 64#usize) (sums : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec dealt.fp.Ext))
  := do
  let i ← dealt.link.bits m
  let i1 ← i + dealt.link.TESTS
  let i2 ← i1 + dealt.relation.rows.ROWS
  dealt.relation.rows.weights (Rust.toStr "pingo/dealt-link-sums") h sums i2

/-- [glaze_helped::dealt::link::claim]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.claim_loop0.body
  (b : Slice dealt.fp.Ext) (twins : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let e ← Slice.index_usize b i
    let f ← Slice.index_usize twins i
    let c1 ← dealt.relation.bit e f c
    ok (cont (iter1, c1))

/-- [glaze_helped::dealt::link::claim]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.claim_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice dealt.fp.Ext)
  (twins : Slice dealt.fp.Fp) (c : dealt.fold.Claim) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.link.claim_loop0.body b twins iter1 c1)
    (iter, c)

/-- [glaze_helped::dealt::link::claim]: loop body 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.claim_loop1.body
  (b : Slice dealt.fp.Ext) (twins : Slice dealt.fp.Fp)
  (halves : Slice dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 := Slice.len twins
    let i2 ← i1 + i
    let e ← Slice.index_usize b i2
    let f ← Slice.index_usize halves i
    let c1 ← dealt.relation.bit e f c
    ok (cont (iter1, c1))

/-- [glaze_helped::dealt::link::claim]: loop 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.claim_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice dealt.fp.Ext)
  (twins : Slice dealt.fp.Fp) (halves : Slice dealt.fp.Fp)
  (c : dealt.fold.Claim) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.link.claim_loop1.body b twins halves iter1 c1)
    (iter, c)

/-- [glaze_helped::dealt::link::claim]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.claim
  (m : Std.Usize) (b : Slice dealt.fp.Ext) (twins : Slice dealt.fp.Fp)
  (halves : Slice dealt.fp.Fp) (last : dealt.fp.Ext) :
  Result dealt.fold.Claim
  := do
  let i ← dealt.link.levels m
  let c ← dealt.fold.Claim.new i
  let i1 := Slice.len twins
  let c1 ← dealt.link.claim_loop0 { start := 0#usize, «end» := i1 } b twins c
  let i2 := Slice.len halves
  let c2 ←
    dealt.link.claim_loop1 { start := 0#usize, «end» := i2 } b twins halves c1
  dealt.fold.Claim.close c2 last

/-- [glaze_helped::dealt::link::split]: loop body 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.split_loop0_loop0.body
  (bits : Slice Std.U8) (row : alloc.vec.Vec Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) row s
    let i1 ← lift (IScalar.hcast .U32 i)
    let i2 ← Slice.index_usize bits s
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (i1 &&& i3)
    let sum1 ← lift (core.num.U32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [glaze_helped::dealt::link::split]: loop 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.split_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (row : alloc.vec.Vec Std.I32) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => dealt.link.split_loop0_loop0.body bits row iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::dealt::link::split]: loop body 2:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.split_loop0_loop1.body
  (sum : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (halves : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done halves)
  | some u =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) halves
    let i ← u + 1#usize
    let i1 ← sum >>> i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (i2 &&& 1#u64)
    let f ← dealt.fp.Fp.small i3
    let v1 ← alloc.vec.Vec.push v f
    let halves1 := deref_mut_back v1
    ok (cont (iter1, halves1))

/-- [glaze_helped::dealt::link::split]: loop 2:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.split_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (halves : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) (sum : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, halves1) => dealt.link.split_loop0_loop1.body sum iter1
      halves1)
    (iter, halves)

/-- [glaze_helped::dealt::link::split]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.split_loop0.body
  (bits : Slice Std.U8) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tests : dealt.link.Tests) (row : alloc.vec.Vec Std.I32)
  (parities : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (halves : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.link.Tests ×
    (alloc.vec.Vec Std.I32) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parities, halves))
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let (tests1, s1) ← dealt.link.Tests.row tests s
    let i ← m + t
    let i1 ← Slice.index_usize bits i
    let sum ← lift (UScalar.cast .U32 i1)
    let row1 := deref_mut_back s1
    let sum1 ←
      dealt.link.split_loop0_loop0 { start := 0#usize, «end» := m } bits row1
        sum
    let i2 ← lift (UScalar.cast .U8 sum1)
    let i3 ← lift (i2 &&& 1#u8)
    let i4 ← t % 8#usize
    let i5 ← i3 <<< i4
    let (v, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) parities
    let i6 ← t / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i6
    let i8 ← lift (i7 ||| i5)
    let i9 ← dealt.link.width m
    let v1 := index_mut_back i8
    let parities1 := deref_mut_back1 v1
    let halves1 ←
      dealt.link.split_loop0_loop1 { start := 0#usize, «end» := i9 } halves
        sum1
    ok (cont (iter1, tests1, row1, parities1, halves1))

/-- [glaze_helped::dealt::link::split]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.split_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8) (m : Std.Usize)
  (tests : dealt.link.Tests) (row : alloc.vec.Vec Std.I32)
  (parities : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (halves : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp)))
  := do
  loop
    (fun (iter1, tests1, row1, parities1, halves1) =>
      dealt.link.split_loop0.body bits m iter1 tests1 row1 parities1 halves1)
    (iter, tests, row, parities, halves)

/-- [glaze_helped::dealt::link::split]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.split
  (st : dealt.link.Statement) (bits : Slice Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp)))
  := do
  let i := Slice.len bits
  let m ← i - dealt.link.TESTS
  let tests ← dealt.link.Tests.new st.tr st.party m
  let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 m
  let i1 ← dealt.link.TESTS / 8#usize
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let parities ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← dealt.link.width m
  let i3 ← dealt.link.TESTS * i2
  let v1 := alloc.vec.Vec.with_capacity dealt.fp.Fp i3
  let halves ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  dealt.link.split_loop0 { start := 0#usize, «end» := dealt.link.TESTS } bits m
    tests row parities halves

/-- [glaze_helped::dealt::link::lift]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.lift_loop.body
  (bits : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Slice.index_usize bits i
    let i2 ← lift (UScalar.cast .U64 i1)
    let f ← dealt.fp.Fp.small i2
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::link::lift]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.lift_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, out1) => dealt.link.lift_loop.body bits iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::link::lift]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.lift
  (bits : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let i := Slice.len bits
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len bits
  dealt.link.lift_loop { start := 0#usize, «end» := i1 } bits out

/-- [glaze_helped::dealt::link::close]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.close
  (m : Std.Usize) (c : dealt.fold.Claim) (h : Array Std.U8 64#usize)
  (drawn : dealt.relation.rows.Drawn) (zero : Slice dealt.fp.Fp)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref drawn.masked
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 := alloc.vec.Vec.deref drawn.sums
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i ← dealt.link.levels m
  let i1 ← dealt.link.entries m
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Fp) zero
      { start := i1 }
  let v ← dealt.fold.prove dealt.link.FOLDING i c h s2
  let s3 := alloc.vec.Vec.deref v
  dealt.fold.put s3 out2

/-- [glaze_helped::dealt::link::prove]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.prove
  (st : dealt.link.Statement) (kappa : Array Std.I64 128#usize)
  (bits : Slice Std.U8) (zero : Slice dealt.fp.Fp) (d : glaze.draw.Draw) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    glaze.draw.Draw)
  := do
  let i := Slice.len bits
  let m ← i - dealt.link.TESTS
  let (parities, halves) ← dealt.link.split st bits
  let i1 ← dealt.link.body_len m
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) parities
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) halves
  let s1 := alloc.vec.Vec.deref v4
  let out1 := deref_mut_back v3
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v6 ← dealt.relation.mask s1 zero v5
  let out2 := deref_mut_back1 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let i2 ← dealt.link.TESTS / 8#usize
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      v7 { «end» := i2 }
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let i3 ← dealt.link.TESTS / 8#usize
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v8 { start := i3 }
  let fixed ← dealt.link.opening st s2 s3
  let s4 ← lift (Array.to_slice kappa)
  let v9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) halves
  let i4 := alloc.vec.Vec.len v9
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Fp) zero
      { start := i4 }
  let (r, d1) ← dealt.relation.rows.draw dealt.link.SCALE fixed s4 s5 d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v10 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let s6 := alloc.vec.Vec.deref v10
    ct.open_slice core.marker.CopyU8 s6
    let s7 := alloc.vec.Vec.deref val.sums
    let (h, b) ← dealt.link.weights m val.h s7
    let s8 := alloc.vec.Vec.deref b
    let z ← dealt.link.lift bits
    let v11 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) z
    let s9 := alloc.vec.Vec.deref v11
    let v12 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) halves
    let s10 := alloc.vec.Vec.deref v12
    let i5 ← dealt.link.sharings m
    let i6 ← i5 - 3#usize
    let e ← dealt.fp.Ext.at zero i6
    let c ← dealt.link.claim m s8 s9 s10 e
    let (v13, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let v14 ← dealt.link.close m c h val zero v13
    let out3 := deref_mut_back2 v14
    let v15 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out3
    let s11 := alloc.vec.Vec.deref v15
    let v16 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s11
    ok (core.result.Result.Ok v16, d1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, d1)

/-- [glaze_helped::dealt::link::read]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.read
  (m : Std.Usize) (bytes : Slice Std.U8) :
  Result (core.result.Result dealt.link.Body pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let i ← dealt.link.TESTS / 8#usize
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← dealt.link.entries m
    let (r3, r4) ← dealt.relation.residues r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← dealt.relation.rows.Scale.len dealt.link.SCALE
      let (r5, r6) ← pingo.wire.Reader.take r4 i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i3 ← dealt.link.levels m
        let i4 ← 2#usize * i3
        let i5 ← i4 + 1#usize
        let (r7, r8) ← dealt.relation.elements r6 i5
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r9 ← pingo.wire.Reader.done r8
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
            let r10 ← dealt.relation.rows.Scale.read dealt.link.SCALE val1
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              ok (core.result.Result.Ok
                { m, bytes := v, masked := val, sums := val3, folding := val2 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                dealt.link.Body (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dealt.link.Body (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            dealt.link.Body (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dealt.link.Body (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dealt.link.Body (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dealt.link.Body (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::parity]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Body.parity
  (self : dealt.link.Body) (t : Std.Usize) : Result Std.U8 := do
  let i ← t / 8#usize
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.bytes i
  let i2 ← t % 8#usize
  let i3 ← i1 >>> i2
  ok (i3 &&& 1#u8)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::gaps]: loop body 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.Body.gaps_loop0_loop0.body
  (halves : Slice dealt.fp.Fp) (h : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (gap : dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fp.Fp)
    dealt.fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some u =>
    let i ← 2#u64 <<< u
    let f ← dealt.fp.Fp.small i
    let i1 ← t * h
    let i2 ← i1 + u
    let f1 ← Slice.index_usize halves i2
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let gap1 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub gap f2
    ok (cont (iter1, gap1))

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::gaps]: loop 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.Body.gaps_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (halves : Slice dealt.fp.Fp)
  (h : Std.Usize) (t : Std.Usize) (gap : dealt.fp.Fp) :
  Result dealt.fp.Fp
  := do
  loop
    (fun (iter1, gap1) => dealt.link.Body.gaps_loop0_loop0.body halves h t
      iter1 gap1)
    (iter, gap)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::gaps]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.Body.gaps_loop0.body
  (self : dealt.link.Body) (m : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec dealt.fp.Fp) (v2 : alloc.vec.Vec Std.I64)
  (v3 : alloc.vec.Vec dealt.fp.Ext) (bits : Slice dealt.fp.Fp)
  (halves : Slice dealt.fp.Fp) (h : Std.Usize)
  (twins : dealt.relation.rows.Halves) (iter : core.ops.range.Range Std.Usize)
  (tests : dealt.link.Tests) (row : alloc.vec.Vec Std.I32)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.link.Tests ×
    (alloc.vec.Vec Std.I32) × (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)))
    (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let (tests1, s1) ← dealt.link.Tests.row tests s
    let i ← self.m + t
    let f ← Slice.index_usize bits i
    let row1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref row1
    let f1 ← dealt.relation.rows.Halves.sum twins s2
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i1 ←
      dealt.link.Body.parity
        { m, bytes := v, masked := v1, sums := v2, folding := v3 } t
    let i2 ← lift (UScalar.cast .U64 i1)
    let f3 ← dealt.fp.Fp.small i2
    let gap ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let gap1 ←
      dealt.link.Body.gaps_loop0_loop0 { start := 0#usize, «end» := h } halves
        h t gap
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let v5 ← alloc.vec.Vec.push v4 gap1
    let out1 := deref_mut_back1 v5
    ok (cont (iter1, tests1, row1, out1))

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::gaps]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.Body.gaps_loop0
  (self : dealt.link.Body) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec dealt.fp.Fp)
  (v2 : alloc.vec.Vec Std.I64) (v3 : alloc.vec.Vec dealt.fp.Ext)
  (bits : Slice dealt.fp.Fp) (halves : Slice dealt.fp.Fp) (h : Std.Usize)
  (tests : dealt.link.Tests) (row : alloc.vec.Vec Std.I32)
  (twins : dealt.relation.rows.Halves)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, tests1, row1, out1) => dealt.link.Body.gaps_loop0.body self m
      v v1 v2 v3 bits halves h twins iter1 tests1 row1 out1)
    (iter, tests, row, out)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::gaps]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Body.gaps
  (self : dealt.link.Body) (st : dealt.link.Statement)
  (bits : Slice dealt.fp.Fp) (halves : Slice dealt.fp.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let h ← dealt.link.width self.m
  let tests ← dealt.link.Tests.new st.tr st.party self.m
  let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 self.m
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      dealt.fp.Fp) bits { «end» := self.m }
  let twins ← dealt.relation.rows.Halves.new s
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp dealt.link.TESTS
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  dealt.link.Body.gaps_loop0 self
    { start := 0#usize, «end» := dealt.link.TESTS } self.m self.bytes
    self.masked self.sums self.folding bits halves h tests row twins out

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::points]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.Body.points_loop.body
  (v : alloc.vec.Vec dealt.fp.Fp) (masks : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp) v
        i
    let f1 ← Slice.index_usize masks i
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let v2 ← alloc.vec.Vec.push v1 f2
    let x1 := deref_mut_back v2
    ok (cont (iter1, x1))

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::points]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.Body.points_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Fp)
  (masks : Slice dealt.fp.Fp)
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, x1) => dealt.link.Body.points_loop.body v masks iter1 x1)
    (iter, x)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::points]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Body.points
  (self : dealt.link.Body) (st : dealt.link.Statement)
  (masks : Slice dealt.fp.Fp) (kappa : Slice dealt.fp.Fp) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) × (Array Std.U8
    64#usize) × (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)))
  := do
  let count ← dealt.link.entries self.m
  let «from» ← dealt.link.TESTS / 8#usize
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp count
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let x1 ←
    dealt.link.Body.points_loop { start := 0#usize, «end» := count }
      self.masked masks x
  let i ← count - dealt.relation.rows.ROWS
  let i1 ← dealt.fp.BYTES * i
  let cut ← «from» + i1
  let i2 ← dealt.fp.BYTES * count
  let «end» ← «from» + i2
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.bytes { «end» := «from» }
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.bytes { start := «from», «end» := cut }
  let fixed ← dealt.link.opening st s s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self.bytes { start := cut, «end» }
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x1
  let i3 ← count - dealt.relation.rows.ROWS
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      dealt.fp.Fp) v1 { start := i3 }
  let s4 := alloc.vec.Vec.deref self.sums
  let (h, gaps) ← dealt.relation.rows.gaps fixed s2 kappa s3 s4
  ok (x1, h, gaps)

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::sums]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Body.impl.sums
  (self : dealt.link.Body) : Result (Slice Std.U8) := do
  let i ← dealt.link.TESTS / 8#usize
  let i1 ← dealt.link.entries self.m
  let i2 ← dealt.fp.BYTES * i1
  let «from» ← i + i2
  let i3 ← dealt.relation.rows.Scale.len dealt.link.SCALE
  let i4 ← «from» + i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.bytes { start := «from», «end» := i4 }

/-- [glaze_helped::dealt::link::{glaze_helped::dealt::link::Body}::fold]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Body.fold
  (self : dealt.link.Body) (st : dealt.link.Statement)
  (h : Array Std.U8 64#usize) (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp)
  (rows1 : Slice dealt.fp.Fp) (masks : Slice dealt.fp.Fp)
  (twins : Slice dealt.fp.Fp) :
  Result dealt.fp.Ext
  := do
  let i := Slice.len x
  let i1 ← i - dealt.relation.rows.ROWS
  let halves ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      dealt.fp.Fp) x { «end» := i1 }
  let i2 ← dealt.link.sharings self.m
  let i3 ← i2 - 3#usize
  let e ← dealt.fp.Ext.at masks i3
  let c ← dealt.link.claim self.m b twins halves e
  let i4 ← dealt.link.bits self.m
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Ext) b
      { start := i4 }
  let z ← dealt.link.Body.gaps self st twins halves
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let c1 ← dealt.relation.less c s s1
  let i5 ← dealt.link.bits self.m
  let i6 ← i5 + dealt.link.TESTS
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Ext) b
      { start := i6 }
  let c2 ← dealt.relation.less c1 s2 rows1
  let i7 ← dealt.link.levels self.m
  let s3 := alloc.vec.Vec.deref self.folding
  let i8 ← dealt.link.entries self.m
  let s4 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Fp) masks
      { start := i8 }
  dealt.fold.point dealt.link.FOLDING i7 c2 h s3 s4

/-- [glaze_helped::dealt::link::point]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.point
  (st : dealt.link.Statement) (body : dealt.link.Body)
  (masks : Slice dealt.fp.Fp) (kappa : Slice dealt.fp.Fp)
  (twins : Slice dealt.fp.Fp) :
  Result dealt.fp.Ext
  := do
  let (x, h, rows1) ← dealt.link.Body.points body st masks kappa
  let s ← dealt.link.Body.impl.sums body
  let (h1, b) ← dealt.link.weights body.m h s
  let s1 := alloc.vec.Vec.deref b
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x
  let s2 := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) rows1
  let s3 := alloc.vec.Vec.deref v1
  dealt.link.Body.fold body st h1 s1 s2 s3 masks twins

/-- [glaze_helped::dealt::link::small]: loop body 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.small_loop0_loop0.body
  (twins : Slice Std.U8) (row : alloc.vec.Vec Std.I32)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some s =>
    let i ← Slice.index_usize twins s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) row s
    let i2 ← lift (IScalar.hcast .U8 i1)
    let i3 ← core.num.U8.wrapping_neg i2
    let i4 ← lift (i &&& i3)
    let gap1 ← lift (gap ^^^ i4)
    ok (cont (iter1, gap1))

/-- [glaze_helped::dealt::link::small]: loop 1:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (twins : Slice Std.U8)
  (row : alloc.vec.Vec Std.I32) (gap : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, gap1) => dealt.link.small_loop0_loop0.body twins row iter1
      gap1)
    (iter, gap)

/-- [glaze_helped::dealt::link::small]: loop body 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.link.small_loop0.body
  (body : dealt.link.Body) (m : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec dealt.fp.Fp) (v2 : alloc.vec.Vec Std.I64)
  (v3 : alloc.vec.Vec dealt.fp.Ext) (twins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (tests : dealt.link.Tests) (row : alloc.vec.Vec Std.I32) (out : dealt.gf.Big)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    dealt.link.Tests × (alloc.vec.Vec Std.I32) × dealt.gf.Big) (dealt.gf.Big ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, weights))
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let (tests1, s1) ← dealt.link.Tests.row tests s
    let i ← body.m + t
    let i1 ← Slice.index_usize twins i
    let i2 ←
      dealt.link.Body.parity
        { m, bytes := v, masked := v1, sums := v2, folding := v3 } t
    let gap ← lift (i1 ^^^ i2)
    let row1 := deref_mut_back s1
    let gap1 ←
      dealt.link.small_loop0_loop0 { start := 0#usize, «end» := body.m } twins
        row1 gap
    let (b, weights1) ← dealt.gf.Big.draw weights
    let b1 ← dealt.gf.Big.times_small b gap1
    let out1 ← dealt.gf.Big.plus out b1
    ok (cont (iter1, weights1, tests1, row1, out1))

/-- [glaze_helped::dealt::link::small]: loop 0:
    Source: 'glaze/helped/src/dealt/link.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.link.small_loop0
  (body : dealt.link.Body) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec dealt.fp.Fp)
  (v2 : alloc.vec.Vec Std.I64) (v3 : alloc.vec.Vec dealt.fp.Ext)
  (twins : Slice Std.U8) (weights : mldsa.keccak.Stream)
  (tests : dealt.link.Tests) (row : alloc.vec.Vec Std.I32) (out : dealt.gf.Big)
  :
  Result (dealt.gf.Big × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, weights1, tests1, row1, out1) => dealt.link.small_loop0.body
      body m v v1 v2 v3 twins iter1 weights1 tests1 row1 out1)
    (iter, weights, tests, row, out)

/-- [glaze_helped::dealt::link::small]:
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.small
  (tr : Array Std.U8 64#usize) (party : Std.Usize) (body : dealt.link.Body)
  (twins : Slice Std.U8) (weights : mldsa.keccak.Stream) :
  Result (dealt.gf.Big × mldsa.keccak.Stream)
  := do
  let tests ← dealt.link.Tests.new tr party body.m
  let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 body.m
  dealt.link.small_loop0 body { start := 0#usize, «end» := dealt.link.TESTS }
    body.m body.bytes body.masked body.sums body.folding twins weights tests
    row dealt.gf.Big.ZERO

end glaze_helped
