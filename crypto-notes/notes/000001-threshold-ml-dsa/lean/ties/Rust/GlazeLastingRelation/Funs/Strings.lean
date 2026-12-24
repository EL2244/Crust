-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingRelation.Types
import Rust.GlazeLastingRelation.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::strings::SHORT]
    Source: 'glaze/lasting/src/strings.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.strings.SHORT : Std.Usize := 48#usize

/-- [glaze_lasting::strings::SECRET]
    Source: 'glaze/lasting/src/strings.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.strings.SECRET : Std.Usize := 32#usize

/-- [glaze_lasting::strings::fixed]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.fixed
  (context : Slice Std.U8) (seed : Array Std.U8 32#usize) (k : Std.Usize) :
  Result glaze.latent.Fixed
  := do
  let s ← lift (Array.to_slice seed)
  let i ← lift (UScalar.cast .U64 k)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ context, s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/fix") s2
  let (f, _) ← glaze.latent.fix d
  ok f

/-- [glaze_lasting::strings::pre]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.pre_loop.body
  (f : glaze.latent.Fixed) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I32 257#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    257#usize)) (glaze.latent.Fixed × (Array Std.I32 257#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, a))
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) f.a t
    let i1 ← lift (IScalar.cast .I32 i)
    let a1 ← Array.update a t i1
    ok (cont (iter1, a1))

/-- [glaze_lasting::strings::pre]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.pre_loop
  (iter : core.ops.range.Range Std.Usize) (f : glaze.latent.Fixed)
  (a : Array Std.I32 257#usize) :
  Result (glaze.latent.Fixed × (Array Std.I32 257#usize))
  := do
  loop
    (fun (iter1, a1) => strings.pre_loop.body f iter1 a1)
    (iter, a)

/-- [glaze_lasting::strings::pre]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.pre
  (f : glaze.latent.Fixed) (e : glaze_proof.field.Fp)
  (mu : Array glaze_proof.field.Fp 4#usize) :
  Result relation.Pre
  := do
  let a := Array.repeat 257#usize 0#i32
  let (f1, a1) ← strings.pre_loop { start := 0#usize, «end» := 257#usize } f a
  let i ← lift (UScalar.cast .U8 f1.j)
  let i1 ← lift (UScalar.cast .U8 f1.j2)
  ok { a := a1, j := (Array.make 2#usize [ i, i1 ]), e, mu }

/-- [glaze_lasting::strings::pair]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.pair
  (label : Slice Std.U8) (context : Slice Std.U8)
  (left : Array Std.U8 64#usize) (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let out := Array.repeat 64#usize 0#u8
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) left
      { «end» := strings.SHORT }
  let x2 ← mldsa.keccak.Xof.absorb x1 s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) right
      { «end» := strings.SHORT }
  let x3 ← mldsa.keccak.Xof.absorb x2 s1
  let s2 ← mldsa.keccak.Xof.finish x3
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := strings.SHORT }
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (index_mut_back s4)

/-- [glaze_lasting::strings::parent]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.parent
  (context : Slice Std.U8) (left : Array Std.U8 64#usize)
  (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8, 45#u8,
        116#u8, 114#u8, 101#u8, 101#u8
        ]))
  strings.pair s context left right

/-- [glaze_lasting::strings::shorts]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.shorts_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := strings.SHORT }
    let i1 ← i * strings.SHORT
    let i2 ← i + 1#usize
    let i3 ← i2 * strings.SHORT
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := index_mut_back1 s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [glaze_lasting::strings::shorts]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.shorts_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => strings.shorts_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_lasting::strings::shorts]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.shorts
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.U8 64#usize)) := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len b
  let i1 ← i / strings.SHORT
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      i1
  let i2 := alloc.vec.Vec.len out
  strings.shorts_loop { start := 0#usize, «end» := i2 } b out

/-- [glaze_lasting::strings::packed]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.packed_loop.body
  (digests : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize digests i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := strings.SHORT }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_lasting::strings::packed]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.packed_loop
  (iter : core.ops.range.Range Std.Usize)
  (digests : Slice (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => strings.packed_loop.body digests iter1 out1)
    (iter, out)

/-- [glaze_lasting::strings::packed]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.packed
  (digests : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len digests
  let i1 ← strings.SHORT * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len digests
  strings.packed_loop { start := 0#usize, «end» := i2 } digests out

/-- [glaze_lasting::strings::depth]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.depth (n : Std.Usize) : Result Std.Usize := do
  glaze.tree.depth n

/-- [glaze_lasting::strings::root_and_path]: loop body 1:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.root_and_path_loop0_loop0.body
  (context : Slice Std.U8) (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some j =>
    let i ← 2#usize * j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) level i
    let i1 ← 2#usize * j
    let i2 ← i1 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) level i2
    let a2 ← strings.parent context a a1
    let next1 ← alloc.vec.Vec.push next a2
    ok (cont (iter1, next1))

/-- [glaze_lasting::strings::root_and_path]: loop 1:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.root_and_path_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (context : Slice Std.U8)
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, next1) => strings.root_and_path_loop0_loop0.body context level
      iter1 next1)
    (iter, next)

/-- [glaze_lasting::strings::root_and_path]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.root_and_path_loop0.body
  (context : Slice Std.U8) (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (path : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (Array Std.U8 64#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let i := alloc.vec.Vec.len level
  if i > 1#usize
  then
    let i1 ← lift («at» ^^^ 1#usize)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) level i1
    let path1 ← alloc.vec.Vec.push path a
    let i2 := alloc.vec.Vec.len level
    let i3 ← i2 / 2#usize
    let next := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i3
    let i4 := alloc.vec.Vec.len level
    let i5 ← i4 / 2#usize
    let next1 ←
      strings.root_and_path_loop0_loop0 { start := 0#usize, «end» := i5 }
        context level next
    let at1 ← «at» / 2#usize
    ok (cont (next1, path1, at1))
  else ok (done (level, path))

/-- [glaze_lasting::strings::root_and_path]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.root_and_path_loop0
  (context : Slice Std.U8) (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (path : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec (Array
    Std.U8 64#usize)))
  := do
  loop
    (fun (level1, path1, at1) => strings.root_and_path_loop0.body context
      level1 path1 at1)
    (level, path, «at»)

/-- [glaze_lasting::strings::root_and_path]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.root_and_path
  (context : Slice Std.U8) (leaves : Slice (Array Std.U8 64#usize))
  (i : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let level ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
      core.clone.CloneU8) leaves
  let i1 := Slice.len leaves
  let i2 ← strings.depth i1
  let i3 ← 1#usize <<< i2
  let a := Array.repeat 64#usize 0#u8
  let level1 ←
    alloc.vec.Vec.resize (core.clone.CloneArray 64#usize core.clone.CloneU8)
      level i3 a
  let (level2, path) ←
    strings.root_and_path_loop0 context level1 (alloc.vec.Vec.new (Array Std.U8
      64#usize)) i
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) level2 0#usize
  ok (a1, path)

/-- [glaze_lasting::strings::climb]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.climb_loop.body
  (context : Slice Std.U8) (path : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × Std.Usize) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some j =>
    let i ← «at» % 2#usize
    let h1 ←
      if i = 0#usize
      then do
           let a ← Slice.index_usize path j
           strings.parent context h a
      else do
           let a ← Slice.index_usize path j
           strings.parent context a h
    let at1 ← «at» / 2#usize
    ok (cont (iter1, h1, at1))

/-- [glaze_lasting::strings::climb]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.climb_loop
  (iter : core.ops.range.Range Std.Usize) (context : Slice Std.U8)
  (path : Slice (Array Std.U8 64#usize)) (h : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, h1, at1) => strings.climb_loop.body context path iter1 h1 at1)
    (iter, h, «at»)

/-- [glaze_lasting::strings::climb]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.climb
  (context : Slice Std.U8) (leaf : Array Std.U8 64#usize) (i : Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let i1 := Slice.len path
  strings.climb_loop { start := 0#usize, «end» := i1 } context path leaf i

/-- [glaze_lasting::strings::node]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.node
  (context : Slice Std.U8) (block : Array Std.U8 64#usize)
  (root : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8
        ]))
  strings.pair s context block root

/-- [glaze_lasting::strings::verified]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.verified_loop.body
  (place : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some step =>
    let i ← place + size
    let i1 ← i - step
    let i2 ← i1 % size
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [glaze_lasting::strings::verified]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.verified_loop
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize)
  (size : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => strings.verified_loop.body place size iter1 out1)
    (iter, out)

/-- [glaze_lasting::strings::verified]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.verified
  (place : Std.Usize) (size : Std.Usize) (t : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← t - 1#usize
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  strings.verified_loop { start := 1#usize, «end» := t } place size out

/-- [glaze_lasting::strings::toss_commit]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.toss_commit
  (sid : Array Std.U8 64#usize) (party : Std.Usize) (secret : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, secret ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-joined/toss-commit") s2

/-- [glaze_lasting::strings::toss_seed]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.toss_seed
  (key : Array Std.U8 64#usize) («name» : Slice Std.U8)
  (after : Array Std.U8 64#usize) (secrets : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice key)
  let s1 ← lift (Array.to_slice after)
  let s2 ←
    lift (Array.to_slice (Array.make 4#usize [ s, «name», s1, secrets ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-joined/toss") s2

/-- [glaze_lasting::strings::lambda]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.lambda_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← glaze.params.P
    let (i1, d1) ← glaze.draw.Draw.below d i
    let f ← glaze_proof.field.Fp.new i1
    let a ← Array.update out j f
    ok (cont (iter1, d1, a))

/-- [glaze_lasting::strings::lambda]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.lambda_loop
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, d1, out1) => strings.lambda_loop.body iter1 d1 out1)
    (iter, d, out)

/-- [glaze_lasting::strings::lambda]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.lambda
  (toss : Array Std.U8 64#usize) (attempt : Std.Usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  let s ← lift (Array.to_slice toss)
  let i ← lift (UScalar.cast .U32 attempt)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/link") s2
  let out := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
  strings.lambda_loop { start := 0#usize, «end» := 4#usize } d out

/-- [glaze_lasting::strings::content]: loop body 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.strings.content_loop.body
  (set : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some i =>
    let i1 ← Slice.index_usize set i
    let i2 ← lift (UScalar.cast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let numbers1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 numbers s
    ok (cont (iter1, numbers1))

/-- [glaze_lasting::strings::content]: loop 0:
    Source: 'glaze/lasting/src/strings.rs' -/
@[rust_loop]
def _root_.glaze_lasting.strings.content_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (numbers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, numbers1) => strings.content_loop.body set iter1 numbers1)
    (iter, numbers)

/-- [glaze_lasting::strings::content]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.content
  (sid : Array Std.U8 64#usize) (toss : Array Std.U8 64#usize) (b : Std.Usize)
  (set : Slice Std.Usize) (mu : Array Std.U8 64#usize)
  (bound : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len set
  let i1 ← 2#usize * i
  let numbers := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len set
  let numbers1 ←
    strings.content_loop { start := 0#usize, «end» := i2 } set numbers
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice toss)
  let i3 ← lift (UScalar.cast .U32 b)
  let a ← lift (core.num.U32.to_le_bytes i3)
  let s2 ← lift (Array.to_slice a)
  let s3 := alloc.vec.Vec.deref numbers1
  let s4 ← lift (Array.to_slice mu)
  let s5 ← lift (Array.to_slice bound)
  let s6 ← lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, s3, s4, s5 ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-lasting/content") s6

/-- [glaze_lasting::strings::first_view]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.first_view
  (content : Array Std.U8 64#usize) (last : Array Std.U8 64#usize)
  (k : Std.Usize) (group : Std.Usize) (scores : Slice glaze_proof.field.Fp) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U16 k)
  let k1 ← lift (core.num.U16.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U16 group)
  let group1 ← lift (core.num.U16.to_le_bytes i1)
  let s ← lift (Array.to_slice content)
  let s1 ← lift (Array.to_slice last)
  let s2 ← lift (Array.to_slice k1)
  let s3 ← lift (Array.to_slice group1)
  let v ← glaze_joined.wire.put_fps scores
  let s4 := alloc.vec.Vec.deref v
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-lasting/first-view") s5

/-- [glaze_lasting::strings::second_view]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.second_view
  (first : Array Std.U8 64#usize) (links : Slice Std.U8)
  (strings1 : Slice Std.U8) (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice first)
  let s1 ←
    lift (Array.to_slice (Array.make 4#usize [ s, links, strings1, sums ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-lasting/second-view") s1

/-- [glaze_lasting::strings::tossed_lanes]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.tossed_lanes
  (sid : Array Std.U8 64#usize) (b : Std.Usize) (view : Array Std.U8 64#usize)
  (secrets : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U32 b)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice view)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, secrets ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-lasting/tossed-lanes") s3

/-- [glaze_lasting::strings::label]:
    Source: 'glaze/lasting/src/strings.rs' -/
def _root_.glaze_lasting.strings.label
  (view : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice view)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-lasting/label") s1

end glaze_lasting
