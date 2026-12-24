-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.PrepareLabel
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.Setting
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::lot::shuffle]: loop body 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.shuffle_loop.body
  (draws : Slice Std.U32) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some j =>
    let i ← Slice.index_usize draws j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← all - j
    let i3 ← i1 % i2
    let r ← j + i3
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut order)
    let s1 ← core.slice.Slice.swap s j r
    let order1 := deref_mut_back s1
    ok (cont (iter1, order1))

/-- [freshet::prepare::lot::shuffle]: loop 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.shuffle_loop
  (iter : core.ops.range.Range Std.Usize) (draws : Slice Std.U32)
  (all : Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, order1) => prepare.lot.shuffle_loop.body draws all iter1
      order1)
    (iter, order)

/-- [freshet::prepare::lot::shuffle]:
    Source: 'freshet/src/prepare/lot.rs' -/
def _root_.freshet.prepare.lot.shuffle
  (draws : Slice Std.U32) (all : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let order ← range_keys.share.every all
  prepare.lot.shuffle_loop { start := 0#usize, «end» := all } draws all order

/-- [freshet::prepare::lot::sort]: loop body 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.sort_loop0.body
  (each : Std.Usize) (draws : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some a =>
    let i ← a % each
    let i1 ← a / each
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) draws
        i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← i3 % each
    if i = i4
    then let v2 ← alloc.vec.Vec.push v a
         ok (cont (iter1, v2, v1))
    else let v2 ← alloc.vec.Vec.push v1 a
         ok (cont (iter1, v, v2))

/-- [freshet::prepare::lot::sort]: loop 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.sort_loop0
  (iter : core.ops.range.Range Std.Usize) (each : Std.Usize)
  (draws : alloc.vec.Vec Std.U32) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v2, v3) => prepare.lot.sort_loop0.body each draws iter1 v2 v3)
    (iter, v, v1)

/-- [freshet::prepare::lot::sort]: loop body 1:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.sort_loop1.body
  (v : alloc.vec.Vec Std.U8) (i : Std.U64) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8)
  (order : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some j =>
    if j < i3
    then
      let i6 ←
        prepare.shape.Shape.key_lots
          {
            note := v,
            first := i,
            views := i1,
            span := i2,
            spare_nonces := i3,
            spare_keys := i4,
            attempt := i5
          }
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          order j
      let i8 ← i6 + i7
      let v3 ← alloc.vec.Vec.push v1 i8
      ok (cont (iter1, v3, v2))
    else
      let i6 ←
        prepare.shape.Shape.key_lots
          {
            note := v,
            first := i,
            views := i1,
            span := i2,
            spare_nonces := i3,
            spare_keys := i4,
            attempt := i5
          }
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          order j
      let i8 ← i6 + i7
      let v3 ← alloc.vec.Vec.push v2 i8
      ok (cont (iter1, v1, v3))

/-- [freshet::prepare::lot::sort]: loop 1:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.sort_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.U64) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U8) (order : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, v3, v4) => prepare.lot.sort_loop1.body v i i1 i2 i3 i4 i5
      order iter1 v3 v4)
    (iter, v1, v2)

/-- [freshet::prepare::lot::sort]:
    Source: 'freshet/src/prepare/lot.rs' -/
def _root_.freshet.prepare.lot.sort
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (deal : Array Std.U8 64#usize) (dealer1 : Std.U8) :
  Result prepare.lot.Sorted
  := do
  let i ← prepare.shape.Shape.kept shape group
  let all ← i + shape.spare_nonces
  let each ← 1#usize + shape.spare_keys
  let i1 ← prepare.shape.Shape.keys shape
  let i2 ← i1 + all
  let draws ← prepare.label.spares deal dealer1 i2
  let i3 ← prepare.shape.Shape.keys shape
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) draws { start := i3 }
  let order ← prepare.lot.shuffle s all
  let i4 ← prepare.shape.Shape.key_lots shape
  let (v, v1) ←
    prepare.lot.sort_loop0 { start := 0#usize, «end» := i4 } each draws
      (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.Usize)
  let (v2, v3) ←
    prepare.lot.sort_loop1 { start := 0#usize, «end» := all } shape.note
      shape.first shape.views shape.span shape.spare_nonces shape.spare_keys
      shape.attempt order v1 (alloc.vec.Vec.new Std.Usize)
  ok { keys := v, spare := v2, kept := v3 }

/-- [freshet::prepare::lot::sort_all]: loop body 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.sort_all_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec prepare.lot.Sorted) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prepare.lot.Sorted)) (alloc.vec.Vec prepare.lot.Sorted))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ←
      alloc.vec.Vec.push out
        ({
           keys := (alloc.vec.Vec.new Std.Usize),
           spare := (alloc.vec.Vec.new Std.Usize),
           kept := (alloc.vec.Vec.new Std.Usize)
         } : prepare.lot.Sorted)
    ok (cont (iter1, out1))

/-- [freshet::prepare::lot::sort_all]: loop 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.sort_all_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec prepare.lot.Sorted) :
  Result (alloc.vec.Vec prepare.lot.Sorted)
  := do
  loop
    (fun (iter1, out1) => prepare.lot.sort_all_loop0.body iter1 out1)
    (iter, out)

/-- [freshet::prepare::lot::sort_all]: loop body 1:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.sort_all_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (shape : prepare.shape.Shape)
  (deal : Array Std.U8 64#usize) (dealers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec prepare.lot.Sorted) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    prepare.lot.Sorted)) (alloc.vec.Vec prepare.lot.Sorted))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i8 ← Slice.index_usize dealers j
    let s ←
      prepare.lot.sort
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        } shape deal i8
    let i9 ← Slice.index_usize dealers j
    let i10 ← lift (UScalar.cast .Usize i9)
    let i11 ← i10 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        prepare.lot.Sorted) out i11
    let out1 := index_mut_back s
    ok (cont (iter1, out1))

/-- [freshet::prepare::lot::sort_all]: loop 1:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.sort_all_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (shape : prepare.shape.Shape) (deal : Array Std.U8 64#usize)
  (dealers : Slice Std.U8) (out : alloc.vec.Vec prepare.lot.Sorted) :
  Result (alloc.vec.Vec prepare.lot.Sorted)
  := do
  loop
    (fun (iter1, out1) => prepare.lot.sort_all_loop1.body i i1 i2 i3 i4 i5 i6
      i7 a v m b shape deal dealers iter1 out1)
    (iter, out)

/-- [freshet::prepare::lot::sort_all]:
    Source: 'freshet/src/prepare/lot.rs' -/
def _root_.freshet.prepare.lot.sort_all
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (deal : Array Std.U8 64#usize) (dealers : Slice Std.U8) :
  Result (alloc.vec.Vec prepare.lot.Sorted)
  := do
  let out ←
    prepare.lot.sort_all_loop0 { start := 0#usize, «end» := group.setting.n }
      (alloc.vec.Vec.new prepare.lot.Sorted)
  let i := Slice.len dealers
  prepare.lot.sort_all_loop1 { start := 0#usize, «end» := i } group.setting.n
    group.setting.f group.setting.t group.setting.slots group.setting.degree
    group.setting.groups group.setting.bits group.setting.span
    group.setting.nonce_second group.setting.inverses group.members group.basis
    shape deal dealers out

/-- [freshet::prepare::lot::form]: loop body 1:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.form_loop0_loop0.body
  («at» : Std.Usize) (s : setting.Setting) (drawn : prepare.label.Drawn)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : Slice (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32))) ((Slice (alloc.vec.Vec Std.U32)) × setting.Setting ×
    prepare.label.Drawn))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slots, s, drawn))
  | some j =>
    let a ← Array.index_usize drawn.x1 r
    let i ← Array.index_usize a j
    let i1 ← mldsa.ring.from_signed i
    let i2 ← r % s.slots
    let (v, index_mut_back) ← Slice.index_mut_usize slots i2
    let i3 ← r / s.slots
    let i4 ← 256#usize * i3
    let i5 ← «at» + i4
    let i6 ← i5 + j
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i6
    let v1 := index_mut_back1 i1
    let s1 := index_mut_back v1
    ok (cont (iter1, s1))

/-- [freshet::prepare::lot::form]: loop 1:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.form_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (slots : Slice (alloc.vec.Vec Std.U32)) («at» : Std.Usize)
  (s : setting.Setting) (drawn : prepare.label.Drawn) (r : Std.Usize) :
  Result ((Slice (alloc.vec.Vec Std.U32)) × setting.Setting ×
    prepare.label.Drawn)
  := do
  loop
    (fun (iter1, slots1) => prepare.lot.form_loop0_loop0.body «at» s drawn r
      iter1 slots1)
    (iter, slots)

/-- [freshet::prepare::lot::form]: loop body 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.lot.form_loop0.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : Slice (alloc.vec.Vec Std.U32)) (s : setting.Setting)
  (drawn : prepare.label.Drawn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32)) × setting.Setting × prepare.label.Drawn) ((Slice (alloc.vec.Vec
    Std.U32)) × setting.Setting × prepare.label.Drawn))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slots, s, drawn))
  | some r =>
    let (slots1, s1, drawn1) ←
      prepare.lot.form_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        slots «at» s drawn r
    ok (cont (iter1, slots1, s1, drawn1))

/-- [freshet::prepare::lot::form]: loop 0:
    Source: 'freshet/src/prepare/lot.rs' -/
@[rust_loop]
def _root_.freshet.prepare.lot.form_loop0
  (iter : core.ops.range.Range Std.Usize)
  (slots : Slice (alloc.vec.Vec Std.U32)) («at» : Std.Usize)
  (s : setting.Setting) (drawn : prepare.label.Drawn) :
  Result ((Slice (alloc.vec.Vec Std.U32)) × setting.Setting ×
    prepare.label.Drawn)
  := do
  loop
    (fun (iter1, slots1, s1, drawn1) => prepare.lot.form_loop0.body «at» iter1
      slots1 s1 drawn1)
    (iter, slots, s, drawn)

/-- [freshet::prepare::lot::form]:
    Source: 'freshet/src/prepare/lot.rs' -/
def _root_.freshet.prepare.lot.form
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (a : Std.Usize)
  (seed : Slice Std.U8) (slots : Slice (alloc.vec.Vec Std.U32))
  («at» : Std.Usize) :
  Result (prepare.lot.Formed × (Slice (alloc.vec.Vec Std.U32)))
  := do
  let i ← prepare.shape.Shape.key_lots shape
  let (s, key, one, two) ←
    if a < i
    then ok (group.setting, true, setting.KEY_FIRST, setting.KEY_SECOND)
    else
      ok (group.setting, false, setting.NONCE_FIRST,
        group.setting.nonce_second)
  let drawn ← prepare.label.draw sid dealer1 a seed one two
  let (slots1, s1, drawn1) ←
    prepare.lot.form_loop0 { start := 0#usize, «end» := nilas.suite.L } slots
      «at» s drawn
  let w ← nilas.vector.image group.basis.a drawn1.x1 drawn1.x2
  let digest := Array.repeat 64#usize 0#u8
  let (w1, body, digest1) ←
    if key
    then
      do
      let s2 := alloc.vec.Vec.deref drawn1.values
      let opening ← range_keys.wire.seed_bytes s2 0#usize
      let s3 ← lift (Array.to_slice opening)
      let (commitment, sum) ← prepare.label.commit sid dealer1 a s3
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) opening
      let sum1 ← nilas.vector.add_rotated sum w 0#u16
      let s4 ← lift (Array.to_slice sum1)
      let body1 ←
        nilas.vector.put_polys (alloc.vec.Vec.new Std.U8) s4 nilas.suite.K
          nilas.vector.Q_BITS
      ok (w, body1, commitment)
    else
      do
      let s2 ← lift (Array.to_slice drawn1.bytes)
      let sum ← prepare.label.cover sid dealer1 a s2 s1.bits
      let w2 ← nilas.vector.enc_vector w s1.bits
      let sum1 ← nilas.vector.add_rotated_bits sum w2 0#u16 s1.bits
      let s3 ← lift (Array.to_slice sum1)
      let body1 ←
        nilas.vector.put_polys (alloc.vec.Vec.new Std.U8) s3 nilas.suite.K
          s1.bits
      ok (w2, body1, digest)
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w1
  ok ({ body, digest := digest1, drawn := drawn1 }, slots1)

/-- [freshet::prepare::lot::MINUS]
    Source: 'freshet/src/prepare/lot.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.lot.MINUS : Std.U16 := 256#u16

/-- [freshet::prepare::lot::open_key]:
    Source: 'freshet/src/prepare/lot.rs' -/
def _root_.freshet.prepare.lot.open_key
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (a : Std.Usize)
  (digests : Slice Std.U8) (opening : Slice Std.U8)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result ((core.result.Result Unit Abort) × (Array (Array Std.U32 256#usize)
    6#usize))
  := do
  let i ← prepare.shape.SEED_LEN
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) opening { «end» := i }
  let (digest, pad) ← prepare.label.commit sid dealer1 a s
  let sum1 ← nilas.vector.add_rotated sum pad prepare.lot.MINUS
  let i1 ← prepare.shape.SEED_LEN
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) opening { «end» := i1 }
  let b ← range_keys.wire.seeds_fit s1
  if b
  then
    let i2 ← 64#usize * a
    let b1 ← nilas.commit.digest_at digests i2 digest
    if b1
    then ok (core.result.Result.Ok (), sum1)
    else ok (core.result.Result.Err Abort.Opening, sum1)
  else ok (core.result.Result.Err Abort.Opening, sum1)

/-- [freshet::prepare::lot::place]:
    Source: 'freshet/src/prepare/lot.rs' -/
def _root_.freshet.prepare.lot.place
  (group : prepare.shape.Group) (sorted : Slice prepare.lot.Sorted)
  (passing : Slice Std.U8) (v : Std.Usize) (j : Std.Usize) :
  Result (Std.U8 × Std.Usize)
  := do
  let i ← group.setting.f + 1#usize
  let i1 ← v * i
  let x ← i1 + j
  let i2 := Slice.len passing
  let i3 ← x % i2
  let dealer1 ← Slice.index_usize passing i3
  let i4 ← lift (UScalar.cast .Usize dealer1)
  let i5 ← i4 - 1#usize
  let s ← Slice.index_usize sorted i5
  let i6 := Slice.len passing
  let i7 ← x / i6
  let i8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      s.kept i7
  ok (dealer1, i8)

end freshet
