-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Deal
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.PackedLayout
import Rust.MoulinMajority.Funs.Suite
import Rust.MoulinMajority.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::packed::dealing::own_row]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.own_row_loop.body
  (k : Std.Usize) («over» : moulin_core.field.Fp)
  (ties : Slice moulin_core.field.Fp) (others : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (row : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some g =>
    let i ← k * g
    let i1 := Slice.len ties
    let tie ←
      if i < i1
      then do
           let i2 ← k * g
           Slice.index_usize ties i2
      else ok moulin_core.field.Fp.ZERO
    let f ← Slice.index_usize others g
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub tie f
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul «over» f1
    let s ← Slice.update row g f2
    ok (cont (iter1, s))

/-- [moulin_majority::packed::dealing::own_row]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.own_row_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice moulin_core.field.Fp)
  (k : Std.Usize) («over» : moulin_core.field.Fp)
  (ties : Slice moulin_core.field.Fp) (others : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, row1) => packed.dealing.own_row_loop.body k «over» ties others
      iter1 row1)
    (iter, row)

/-- [moulin_majority::packed::dealing::own_row]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.own_row
  (row : Slice moulin_core.field.Fp) (k : Std.Usize)
  («over» : moulin_core.field.Fp) (ties : Slice moulin_core.field.Fp)
  (others : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len row
  packed.dealing.own_row_loop { start := 0#usize, «end» := i } row k «over» ties
    others

/-- [moulin_majority::packed::dealing::streams]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.streams_loop.body
  (ch : channel.Channel) (side : Slice Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (Array Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)) (channel.Channel ×
    (alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ch, pairs1, starts))
  | some j =>
    let i ← Slice.index_usize side j
    if i != ch.me
    then
      if out
      then
        let i1 ← Slice.index_usize side j
        let pairs2 ←
          alloc.vec.Vec.push pairs1 (Array.make 2#usize [ ch.me, i1 ] : Array
            Std.Usize 2#usize)
        let i2 ← count * j
        let starts1 ← alloc.vec.Vec.push starts i2
        ok (cont (iter1, true, pairs2, starts1))
      else
        let i1 ← Slice.index_usize side j
        let pairs2 ←
          alloc.vec.Vec.push pairs1 (Array.make 2#usize [ i1, ch.me ] : Array
            Std.Usize 2#usize)
        let i2 ← count * j
        let starts1 ← alloc.vec.Vec.push starts i2
        ok (cont (iter1, false, pairs2, starts1))
    else ok (cont (iter1, out, pairs1, starts))

/-- [moulin_majority::packed::dealing::streams]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.streams_loop
  (iter : core.ops.range.Range Std.Usize) (ch : channel.Channel)
  (side : Slice Std.Usize) (count : Std.Usize) (out : Bool)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result (channel.Channel × (alloc.vec.Vec (Array Std.Usize 2#usize)) ×
    (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1, pairs2, starts1) => packed.dealing.streams_loop.body ch
      side count iter1 out1 pairs2 starts1)
    (iter, out, pairs1, starts)

/-- [moulin_majority::packed::dealing::streams]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.streams
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (label : Str) (kept : Bool) (side : Slice Std.Usize)
  (count : Std.Usize) (out : Bool) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len side
  let (ch1, pairs1, starts) ←
    packed.dealing.streams_loop { start := 0#usize, «end» := i } ch side count
      out (alloc.vec.Vec.new (Array Std.Usize 2#usize)) (alloc.vec.Vec.new
      Std.Usize)
  let i1 := Slice.len side
  let i2 ← count * i1
  let t ← moulin_corefieldScalarInst.ZERO
  let v ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t i2
  let rows ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let v1 ← deal.Deal.name kept
  let s := alloc.vec.Vec.deref v1
  let s1 := alloc.vec.Vec.deref pairs1
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 := alloc.vec.Vec.deref starts
  let s4 ←
    channel.Channel.draw moulin_corefieldScalarInst ch1 label s s1 true count
      s2 s3
  let v3 := deref_mut_back1 s4
  ok (deref_mut_back v3)

/-- [moulin_majority::packed::dealing::outputs]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.outputs
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (l : packed.layout.Layout) (label : Str) (kept : Bool)
  (own : Slice F) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let v ← group.Group.olds ch.group
  let s := alloc.vec.Vec.deref v
  let i := Slice.len own
  let rows ←
    packed.dealing.streams moulin_corefieldScalarInst ch label kept s i false
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
  let i1 := Slice.len own
  let i2 ← i1 * ch.me
  let i3 := Slice.len own
  let i4 ← ch.me + 1#usize
  let i5 ← i3 * i4
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F) v1
      { start := i2, «end» := i5 }
  let s2 ←
    core.slice.Slice.copy_from_slice
      moulin_corefieldScalarInst.coremarkerCopyInst s1 own
  let t ← moulin_corefieldScalarInst.ZERO
  let v2 ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t count
  let points ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v2
  let v3 := index_mut_back s2
  let rows1 := deref_mut_back v3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows1
  let s3 := alloc.vec.Vec.deref v4
  let i6 := Slice.len own
  let s4 := alloc.vec.Vec.deref ch.group.old
  let v5 ← deal.vandermonde moulin_corefieldScalarInst s4 l.width
  let s5 := alloc.vec.Vec.deref v5
  let (v6, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) points
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v6)
  let s7 ←
    moulin_core.shamir.mix moulin_corefieldScalarInst s3 i6 s5 s6
      (Array.make 2#usize [ l.width, 1#usize ])
  let v7 := deref_mut_back2 s7
  ok (deref_mut_back1 v7)

/-- [moulin_majority::packed::dealing::covering]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.covering
  (ch : channel.Channel) (side : Slice Std.Usize) (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  packed.dealing.streams moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch
    suite.DEAL false side count true

/-- [moulin_majority::packed::dealing::covers]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.covers_loop.body
  (i : Std.Usize) (ties : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (told : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done told)
  | some n =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) told
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v n
    let i1 ← i - 1#usize
    let i2 ← n / i1
    let i3 ← i * i2
    let i4 ← i - 1#usize
    let i5 ← n % i4
    let i6 ← i3 + i5
    let i7 ← i6 + 1#usize
    let f1 ← Slice.index_usize ties i7
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) told
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 n
    let v2 := index_mut_back f2
    let told1 := deref_mut_back v2
    ok (cont (iter1, told1))

/-- [moulin_majority::packed::dealing::covers]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.covers_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (ties : Slice moulin_core.field.Fp)
  (told : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, told1) => packed.dealing.covers_loop.body i ties iter1 told1)
    (iter, told)

/-- [moulin_majority::packed::dealing::covers]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.covers
  (ch : channel.Channel) (l : packed.layout.Layout)
  (ties : Slice moulin_core.field.Fp)
  (entry : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let count ← packed.layout.Layout.coverings l
  let olds ← group.Group.olds ch.group
  let s := alloc.vec.Vec.deref ch.group.old
  let nodes ←
    moulin_core.shamir.numbers
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let s1 := alloc.vec.Vec.deref olds
  let rows ← packed.dealing.covering ch s1 count
  let s2 := alloc.vec.Vec.deref nodes
  let i := alloc.vec.Vec.len nodes
  let v ←
    packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      0#usize l.k
  let s3 := alloc.vec.Vec.deref v
  let weights ←
    packed.layout.weights moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      i s3
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) weights 0#usize
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 ch.me
  let «over» ← moulin_core.field.Fp.inv f
  let v2 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO count
  let others ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) rows
  let s4 := alloc.vec.Vec.deref v3
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (alloc.vec.Vec moulin_core.field.Fp)) weights { «end» := 1#usize }
  let (v4, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) others
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let s7 ←
    moulin_core.shamir.mix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s4
      count s5 s6 (Array.make 2#usize [ 1#usize, 0#usize ])
  let (v5, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) rows
  let i1 ← count * ch.me
  let i2 ← ch.me + 1#usize
  let i3 ← count * i2
  let (s8, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v5 { start := i1, «end» := i3 }
  let v6 := deref_mut_back1 s7
  let others1 := deref_mut_back v6
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) others1
  let s9 := alloc.vec.Vec.deref v7
  let s10 ← packed.dealing.own_row s8 l.k «over» ties s9
  let i4 ← l.k - 1#usize
  let i5 ← i4 * count
  let v8 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i5
  let told ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v8
  let v9 := index_mut_back s10
  let rows1 := deref_mut_back2 v9
  let v10 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) rows1
  let s11 := alloc.vec.Vec.deref v10
  let s12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (alloc.vec.Vec moulin_core.field.Fp)) weights { start := 1#usize }
  let (v11, deref_mut_back3) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) told
  let (s13, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut v11)
  let i6 ← l.k - 1#usize
  let s14 ←
    moulin_core.shamir.mix moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      s11 count s12 s13 (Array.make 2#usize [ i6, 1#usize ])
  let i7 := Slice.len ties
  let i8 ← i7 / l.k
  let i9 ← l.k - 1#usize
  let i10 ← i8 * i9
  let v12 := deref_mut_back4 s14
  let told1 := deref_mut_back3 v12
  let told2 ←
    packed.dealing.covers_loop { start := 0#usize, «end» := i10 } l.k ties
      told1
  let v13 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) told2
  let s15 := alloc.vec.Vec.deref v13
  let v14 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s15
  let s16 := alloc.vec.Vec.deref v14
  let entry1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      U8.Insts.ZeroizeDefaultIsZeroes entry s16
  let v15 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) rows1
  let i11 ← count * ch.me
  let i12 ← ch.me + 1#usize
  let i13 ← count * i12
  let s17 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v15 { start := i11, «end» := i13 }
  let i14 ← l.width * count
  let s18 ←
    packed.dealing.outputs moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch
      l suite.DEAL false s17 i14
  ok (s18, entry1)

/-- [moulin_majority::packed::dealing::ties]: loop body 1:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.ties_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (at_slots : Slice moulin_core.field.Fp)
  (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (unit : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unit)
  | some p =>
    let i2 ← i1 * u
    let i3 ← p % i1
    let i4 ← i2 + i3
    let i5 ← i * i4
    let i6 ← p / i1
    let i7 ← i5 + i6
    let f ← Slice.index_usize at_slots i7
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) unit
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v p
    let v1 := index_mut_back f
    let unit1 := deref_mut_back v1
    ok (cont (iter1, unit1))

/-- [moulin_majority::packed::dealing::ties]: loop 1:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.ties_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (at_slots : Slice moulin_core.field.Fp)
  (unit : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (u : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, unit1) => packed.dealing.ties_loop0_loop0.body i i1 at_slots u
      iter1 unit1)
    (iter, unit)

/-- [moulin_majority::packed::dealing::ties]: loop body 2:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.ties_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize)
  (unit : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («over» : moulin_core.field.Fp) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let f ←
      if p < moulin_core.ntt.N
      then
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) unit
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.field.Fp) v p
        moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul «over» f1
      else
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) unit
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v p
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let i2 ← i1 * u
    let i3 ← p % i1
    let i4 ← i2 + i3
    let i5 ← i * i4
    let i6 ← p / i1
    let i7 ← i5 + i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i7
    let v1 := index_mut_back f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::dealing::ties]: loop 2:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.ties_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (unit : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («over» : moulin_core.field.Fp) (u : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => packed.dealing.ties_loop0_loop1.body i i1 unit «over» u
      iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::dealing::ties]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.ties_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (at_slots : Slice moulin_core.field.Fp)
  («over» : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (unit : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) unit
    let i2 := alloc.vec.Vec.len v
    let unit1 ←
      packed.dealing.ties_loop0_loop0 { start := 0#usize, «end» := i2 } i i1
        at_slots unit u
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) unit1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ←
      packed.layout.sylvester moulin_core.field.Fp.Insts.CoreMarkerCopy
        moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp
        moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp s
    let v2 := deref_mut_back1 s1
    let unit2 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) unit2
    let i3 := alloc.vec.Vec.len v3
    let out1 ←
      packed.dealing.ties_loop0_loop1 { start := 0#usize, «end» := i3 } i i1
        out unit2 «over» u
    ok (cont (iter1, out1, unit2))

/-- [moulin_majority::packed::dealing::ties]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.ties_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (at_slots : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (unit : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («over» : moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1, unit1) => packed.dealing.ties_loop0.body i i1 at_slots
      «over» iter1 out1 unit1)
    (iter, out, unit)

/-- [moulin_majority::packed::dealing::ties]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.ties
  (l : packed.layout.Layout) (at_slots : Slice moulin_core.field.Fp)
  (at_zero : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len at_slots
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← l.c * l.k
  let v1 ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i1
  let unit ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let «over» ← packed.layout.over_256
  let i2 ← l.mixing / l.c
  let out1 ←
    packed.dealing.ties_loop0 { start := 0#usize, «end» := i2 } l.k l.c
      at_slots out unit «over»
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out1 at_zero

/-- [moulin_majority::packed::dealing::evaluate]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.evaluate_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : Slice F) (count : Std.Usize) (g : Std.Usize)
  (nodes : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        nodes a
    let i1 ← count * i
    let i2 ← i1 + g
    let t ← Slice.index_usize rows i2
    let column1 ←
      moulin_core.secret.SecretVec.push
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst column t
    ok (cont (iter1, column1))

/-- [moulin_majority::packed::dealing::evaluate]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.evaluate_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice F) (count : Std.Usize)
  (g : Std.Usize) (nodes : alloc.vec.Vec Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, column1) => packed.dealing.evaluate_loop0.body
      moulin_corefieldScalarInst rows count g nodes iter1 column1)
    (iter, column)

/-- [moulin_majority::packed::dealing::evaluate]: loop body 1:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.evaluate_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (count : Std.Usize) (g : Std.Usize) (weights : Slice (alloc.vec.Vec F))
  (targets : alloc.vec.Vec Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (rows : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some t =>
    let v ← Slice.index_usize weights t
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) column
    let s1 := alloc.vec.Vec.deref v1
    let t1 ← moulin_corefieldScalarInst.dot s s1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        targets t
    let i1 ← count * i
    let i2 ← i1 + g
    let t2 ← Slice.index_usize rows i2
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t1 t2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        targets t
    let i4 ← count * i3
    let i5 ← i4 + g
    let s2 ← Slice.update rows i5 t3
    ok (cont (iter1, s2))

/-- [moulin_majority::packed::dealing::evaluate]: loop 1:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.evaluate_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice F) (count : Std.Usize)
  (g : Std.Usize) (weights : Slice (alloc.vec.Vec F))
  (targets : alloc.vec.Vec Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, rows1) => packed.dealing.evaluate_loop1.body
      moulin_corefieldScalarInst count g weights targets column iter1 rows1)
    (iter, rows)

/-- [moulin_majority::packed::dealing::evaluate]: loop body 2:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.evaluate_loop2.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Slice (alloc.vec.Vec F)) (targets : alloc.vec.Vec Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (extra : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done extra)
  | some e =>
    let i := alloc.vec.Vec.len targets
    let i1 ← i + e
    let v ← Slice.index_usize weights i1
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) column
    let s1 := alloc.vec.Vec.deref v1
    let t ← moulin_corefieldScalarInst.dot s s1
    let s2 ← Slice.update extra e t
    ok (cont (iter1, s2))

/-- [moulin_majority::packed::dealing::evaluate]: loop 2:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.evaluate_loop2
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice (alloc.vec.Vec F))
  (extra : Slice F) (targets : alloc.vec.Vec Std.Usize)
  (column : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, extra1) => packed.dealing.evaluate_loop2.body
      moulin_corefieldScalarInst weights targets column iter1 extra1)
    (iter, extra)

/-- [moulin_majority::packed::dealing::evaluate]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.evaluate
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : Slice F) (count : Std.Usize) (g : Std.Usize)
  (roles : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize)))
  (weights : Slice (alloc.vec.Vec F)) (extra : Slice F) :
  Result ((Slice F) × (Slice F))
  := do
  let (nodes, targets) := roles
  let i := alloc.vec.Vec.len nodes
  let v := alloc.vec.Vec.with_capacity F i
  let column ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let i1 := alloc.vec.Vec.len nodes
  let column1 ←
    packed.dealing.evaluate_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i1 } rows count g nodes column
  let i2 := alloc.vec.Vec.len targets
  let rows1 ←
    packed.dealing.evaluate_loop1 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i2 } rows count g weights targets column1
  let i3 := Slice.len extra
  let extra1 ←
    packed.dealing.evaluate_loop2 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i3 } weights extra targets column1
  ok (rows1, extra1)

/-- [moulin_majority::packed::dealing::points]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.points_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (all : Slice Std.U8) (positions : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize positions j
    let i1 ← Slice.index_usize all i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let t ← moulin_corefieldScalarInst.small i2
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [moulin_majority::packed::dealing::points]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.points_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U8)
  (positions : Slice Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.dealing.points_loop.body
      moulin_corefieldScalarInst all positions iter1 out1)
    (iter, out)

/-- [moulin_majority::packed::dealing::points]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.points
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (all : Slice Std.U8) (positions : Slice Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len positions
  let out := alloc.vec.Vec.with_capacity F i
  let i1 := Slice.len positions
  packed.dealing.points_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } all positions out

/-- [moulin_majority::packed::dealing::deal_class]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.deal_class_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  («at» : Slice F) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  («class» : Std.Usize) (count : Std.Usize) (first : Std.Usize) (m : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (rows : Slice F) (extra : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F) × (Slice
    F)) ((Slice F) × (Slice F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, extra))
  | some n =>
    let i ← m * n
    let g ← «class» + i
    let a ←
      if g < first
      then
        do
        let i1 := Slice.len «at»
        let i2 ← i1 * g
        let i3 := Slice.len «at»
        let i4 ← g + 1#usize
        let i5 ← i3 * i4
        ok (Array.make 2#usize [ i2, i5 ] : Array Std.Usize 2#usize)
      else ok (Array.repeat 2#usize 0#usize)
    let a1 ← Array.index_usize a 0#usize
    let b ← Array.index_usize a 1#usize
    let s := alloc.vec.Vec.deref weights
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice F) extra
        { start := a1, «end» := b }
    let (rows1, s2) ←
      packed.dealing.evaluate moulin_corefieldScalarInst rows count g (v, v1) s
        s1
    let extra1 := index_mut_back s2
    ok (cont (iter1, rows1, extra1))

/-- [moulin_majority::packed::dealing::deal_class]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.deal_class_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice F) (extra : Slice F)
  («at» : Slice F) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  («class» : Std.Usize) (count : Std.Usize) (first : Std.Usize) (m : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result ((Slice F) × (Slice F))
  := do
  loop
    (fun (iter1, rows1, extra1) => packed.dealing.deal_class_loop.body
      moulin_corefieldScalarInst «at» v v1 «class» count first m weights iter1
      rows1 extra1)
    (iter, rows, extra)

/-- [moulin_majority::packed::dealing::deal_class]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.deal_class
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : Slice F) (extra : Slice F) (all : Slice Std.U8) («at» : Slice F)
  (roles : ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize)))
  (a : Array Std.Usize 3#usize) :
  Result ((Slice F) × (Slice F))
  := do
  let «class» ← Array.index_usize a 0#usize
  let count ← Array.index_usize a 1#usize
  let first ← Array.index_usize a 2#usize
  let m := Slice.len all
  let (v, v1) := roles
  let s := alloc.vec.Vec.deref v1
  let targets ← packed.dealing.points moulin_corefieldScalarInst all s
  let targets1 ←
    alloc.vec.Vec.extend_from_slice
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst targets «at»
  let s1 := alloc.vec.Vec.deref v
  let v2 ← packed.dealing.points moulin_corefieldScalarInst all s1
  let s2 := alloc.vec.Vec.deref v2
  let i := alloc.vec.Vec.len v
  let s3 := alloc.vec.Vec.deref targets1
  let weights ← packed.layout.weights moulin_corefieldScalarInst s2 i s3
  let i1 ← count + m
  let i2 ← i1 - 1#usize
  let i3 ← i2 - «class»
  let i4 ← i3 / m
  packed.dealing.deal_class_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i4 } rows extra «at» v v1 «class» count first
    m weights

/-- [moulin_majority::packed::dealing::roles]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.roles_loop.body
  (me : Std.Usize) («class» : Std.Usize) (m : Std.Usize) (open1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (nodes : alloc.vec.Vec Std.Usize)
  (targets : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (nodes, targets))
  | some j =>
    if j = me
    then
      let targets1 ← alloc.vec.Vec.push targets j
      ok (cont (iter1, nodes, targets1))
    else
      let b ← packed.layout.tells me j «class» m open1
      if b
      then
        let targets1 ← alloc.vec.Vec.push targets j
        ok (cont (iter1, nodes, targets1))
      else
        let nodes1 ← alloc.vec.Vec.push nodes j
        ok (cont (iter1, nodes1, targets))

/-- [moulin_majority::packed::dealing::roles]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.roles_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  («class» : Std.Usize) (m : Std.Usize) (open1 : Std.Usize)
  (nodes : alloc.vec.Vec Std.Usize) (targets : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, nodes1, targets1) => packed.dealing.roles_loop.body me «class»
      m open1 iter1 nodes1 targets1)
    (iter, nodes, targets)

/-- [moulin_majority::packed::dealing::roles]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[reducible]
def _root_.moulin_majority.packed.dealing.roles
  (me : Std.Usize) («class» : Std.Usize) (m : Std.Usize) (open1 : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  packed.dealing.roles_loop { start := 0#usize, «end» := m } me «class» m open1
    (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::packed::dealing::dealt]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.dealt
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (kept : Bool) (side : Slice Std.Usize)
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  packed.dealing.streams moulin_corefieldScalarInst ch suite.POINT kept side
    count true

/-- [moulin_majority::packed::dealing::deal]: loop body 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.deal_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  («at» : Slice F) (first : Std.Usize) (open1 : Std.Usize) (count : Std.Usize)
  (m : Std.Usize) (me : Std.Usize) (all : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F))
  (extra : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F)) × (moulin_core.secret.Secret
    (alloc.vec.Vec F))) ((moulin_core.secret.Secret (alloc.vec.Vec F)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, extra))
  | some «class» =>
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (v1, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) extra
    let (s1, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
    let s2 := alloc.vec.Vec.deref all
    let p ← packed.dealing.roles me «class» m open1
    let (s3, s4) ←
      packed.dealing.deal_class moulin_corefieldScalarInst s s1 s2 «at» p
        (Array.make 3#usize [ «class», count, first ])
    let v2 := deref_mut_back3 s4
    let extra1 := deref_mut_back2 v2
    let v3 := deref_mut_back1 s3
    let rows1 := deref_mut_back v3
    ok (cont (iter1, rows1, extra1))

/-- [moulin_majority::packed::dealing::deal]: loop 0:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.deal_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) («at» : Slice F) (first : Std.Usize)
  (open1 : Std.Usize) (count : Std.Usize) (m : Std.Usize) (me : Std.Usize)
  (all : alloc.vec.Vec Std.U8)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F))
  (extra : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec F)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F)))
  := do
  loop
    (fun (iter1, rows1, extra1) => packed.dealing.deal_loop0.body
      moulin_corefieldScalarInst «at» first open1 count m me all iter1 rows1
      extra1)
    (iter, rows, extra)

/-- [moulin_majority::packed::dealing::deal]: loop body 1:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.packed.dealing.deal_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (open1 : Std.Usize) (count : Std.Usize) (m : Std.Usize) (me : Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize)
  (told : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done told)
  | some n =>
    let i ← n / count
    let i1 ← n % count
    let b ← packed.layout.tells me i i1 m open1
    if b
    then
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
      let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v n
      let told1 ←
        moulin_core.secret.SecretVec.push
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst told t
      ok (cont (iter1, told1))
    else ok (cont (iter1, told))

/-- [moulin_majority::packed::dealing::deal]: loop 1:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
@[rust_loop]
def _root_.moulin_majority.packed.dealing.deal_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (open1 : Std.Usize)
  (count : Std.Usize) (m : Std.Usize) (me : Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F))
  (told : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, told1) => packed.dealing.deal_loop1.body
      moulin_corefieldScalarInst open1 count m me rows iter1 told1)
    (iter, told)

/-- [moulin_majority::packed::dealing::deal]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.deal
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (l : packed.layout.Layout) (v : Std.Usize)
  («at» : Slice F) (first : Std.Usize)
  (entry : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (((moulin_core.secret.Secret (alloc.vec.Vec F)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8)))
  := do
  let p ← packed.layout.Layout.side l ch.group v
  let i ← Array.index_usize l.counts v
  let count ← deal.per i l.width
  let (side, open1) := p
  let m := alloc.vec.Vec.len side
  let s := alloc.vec.Vec.deref side
  let me ← group.position s ch.me
  let s1 := alloc.vec.Vec.deref side
  let all ← group.Group.points ch.group s1
  let s2 := alloc.vec.Vec.deref side
  let rows ←
    packed.dealing.dealt moulin_corefieldScalarInst ch (v > 0#usize) s2 count
  let i1 := Slice.len «at»
  let i2 ← i1 * first
  let t ← moulin_corefieldScalarInst.ZERO
  let v1 ←
    alloc.vec.from_elem moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst
      t i2
  let extra ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
  let (rows1, extra1) ←
    packed.dealing.deal_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := m } «at» first open1 count m me all rows
      extra
  let told ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new
      F)
  let i3 ← m * count
  let told1 ←
    packed.dealing.deal_loop1 moulin_corefieldScalarInst
      { start := 0#usize, «end» := i3 } open1 count m me rows1 told
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) told1
  let s3 := alloc.vec.Vec.deref v2
  let v3 ← moulin_core.pack.write_values moulin_corefieldScalarInst s3
  let s4 := alloc.vec.Vec.deref v3
  let entry1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      U8.Insts.ZeroizeDefaultIsZeroes entry s4
  if me = m
  then
    let s5 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst)
        (alloc.vec.Vec.new F)
    ok ((s5, extra1), entry1)
  else
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows1
    let i4 ← count * me
    let i5 ← me + 1#usize
    let i6 ← count * i5
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice F) v4
        { start := i4, «end» := i6 }
    let i7 ← Array.index_usize l.counts v
    let s6 ←
      packed.dealing.outputs moulin_corefieldScalarInst ch l suite.POINT (v >
        0#usize) s5 i7
    ok ((s6, extra1), entry1)

/-- [moulin_majority::packed::dealing::send]:
    Source: 'moulin/majority/src/packed/dealing.rs' -/
def _root_.moulin_majority.packed.dealing.send
  (ch : channel.Channel) (l : packed.layout.Layout) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))))
  := do
  let entry ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let v ←
    packed.layout.slots moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
      0#usize l.k
  let s := alloc.vec.Vec.deref v
  let ((plain1, at_slots), entry1) ←
    packed.dealing.deal moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch l
      0#usize s l.mixing entry
  let s1 ←
    lift (Array.to_slice (Array.make 1#usize [ moulin_core.field.Fp.ZERO ]))
  let i ← l.k * l.tied
  let ((kept, at_zero), entry2) ←
    packed.dealing.deal moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ch l
      1#usize s1 i entry1
  let s2 ← lift (Array.to_slice (Std.Array.empty moulin_core.field.Fq))
  let ((kept_q, _), entry3) ←
    packed.dealing.deal moulin_core.field.Fq.Insts.Moulin_coreFieldScalar ch l
      2#usize s2 0#usize entry2
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) at_slots
  let s3 := alloc.vec.Vec.deref v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) at_zero
  let s4 := alloc.vec.Vec.deref v2
  let s5 ← packed.dealing.ties l s3 s4
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
  let s6 := alloc.vec.Vec.deref v3
  let (covers, entry4) ← packed.dealing.covers ch l s6 entry3
  ok (entry4, plain1, covers, (kept, kept_q))

end moulin_majority
