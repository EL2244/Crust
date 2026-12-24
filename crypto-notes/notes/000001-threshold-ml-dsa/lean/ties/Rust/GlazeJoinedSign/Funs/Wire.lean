-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
import Rust.GlazeJoinedSign.Funs.Blocks
import Rust.GlazeJoinedSign.Funs.GlazeProofSrcPack
import Rust.GlazeJoinedSign.Funs.Late
import Rust.GlazeJoinedSign.Funs.Toss
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::wire::head]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.head
  (sid : Array Std.U8 64#usize) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) sid
      { «end» := 8#usize }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .U32 block)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [glaze_joined::wire::unpack_bits]: loop body 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.unpack_bits_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.U32 × Std.Usize) (Std.U64 × Std.U32 ×
    Std.Usize))
  := do
  if n < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< n
    let acc1 ← lift (acc ||| i2)
    let at1 ← «at» + 1#usize
    let n1 ← n + 8#u32
    ok (cont (acc1, n1, at1))
  else ok (done (acc, n, «at»))

/-- [glaze_joined::wire::unpack_bits]: loop 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.unpack_bits_loop0_loop0
  (b : Slice Std.U8) (bits : Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (Std.U64 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (acc1, n1, at1) => wire.unpack_bits_loop0_loop0.body b bits acc1 n1
      at1)
    (acc, n, «at»)

/-- [glaze_joined::wire::unpack_bits]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.unpack_bits_loop0.body
  (b : Slice Std.U8) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.U32 × Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (acc1, n1, at1) ← wire.unpack_bits_loop0_loop0 b bits acc n «at»
    let i ← 1#u64 <<< bits
    let i1 ← i - 1#u64
    let i2 ← lift (acc1 &&& i1)
    let i3 ← lift (UScalar.cast .U32 i2)
    let out1 ← alloc.vec.Vec.push out i3
    let acc2 ← acc1 >>> bits
    let n2 ← n1 - bits
    ok (cont (iter1, out1, acc2, n2, at1))

/-- [glaze_joined::wire::unpack_bits]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.unpack_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.U32)
  (out : alloc.vec.Vec Std.U32) (acc : Std.U64) (n : Std.U32)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, n1, at1) => wire.unpack_bits_loop0.body b bits
      iter1 out1 acc1 n1 at1)
    (iter, out, acc, n, «at»)

/-- [glaze_joined::wire::unpack_bits]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.unpack_bits
  (b : Slice Std.U8) (bits : Std.U32) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len b
  let i1 ← 8#usize * i
  let i2 ← lift (UScalar.cast .Usize bits)
  let i3 ← count * i2
  if i1 != i3
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity Std.U32 count
    let out1 ←
      wire.unpack_bits_loop0 { start := 0#usize, «end» := count } b bits out
        0#u64 0#u32 0#usize
    ok (some out1)

/-- [glaze_joined::wire::arrays]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.arrays_loop.body
  {K : Std.Usize} (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 K))) (alloc.vec.Vec (Array Std.U8 K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a := Array.repeat K 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← i * K
    let i2 ← i + 1#usize
    let i3 ← i2 * K
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [glaze_joined::wire::arrays]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.arrays_loop
  {K : Std.Usize} (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 K)) :
  Result (alloc.vec.Vec (Array Std.U8 K))
  := do
  loop
    (fun (iter1, out1) => wire.arrays_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_joined::wire::arrays]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.arrays
  (K : Std.Usize) (b : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 K))
  := do
  let i := Slice.len b
  let i1 ← i / K
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 K) i1
  let i2 := Slice.len b
  let i3 ← i2 / K
  wire.arrays_loop { start := 0#usize, «end» := i3 } b out

/-- [glaze_joined::wire::digest]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.digest
  (label : Str) (parts : Slice (Slice Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let d ← glaze.draw.Draw.new label parts
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← glaze.draw.Draw.fill d s
  ok (to_slice_mut_back s1)

/-- [glaze_joined::wire::sum_leaf]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.sum_leaf
  (sid : Array Std.U8 64#usize) (block : Std.Usize) (k : Std.Usize)
  (sum : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U32 block)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let i1 ← lift (UScalar.cast .U16 k)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, sum ]))
  wire.digest (Rust.toStr "glaze-joined/sum-leaf") s3

/-- [glaze_joined::wire::pack_bits]: loop body 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.pack_bits_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (acc : Std.U64) (n : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  if n >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 acc)
    let out1 ← alloc.vec.Vec.push out i
    let acc1 ← acc >>> 8#i32
    let n1 ← n - 8#u32
    ok (cont (out1, acc1, n1))
  else ok (done (out, acc, n))

/-- [glaze_joined::wire::pack_bits]: loop 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.pack_bits_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (acc : Std.U64) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (out1, acc1, n1) => wire.pack_bits_loop0_loop0.body out1 acc1 n1)
    (out, acc, n)

/-- [glaze_joined::wire::pack_bits]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.pack_bits_loop0.body
  (vals : Slice Std.U32) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (acc : Std.U64) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc, n))
  | some i =>
    let i1 ← Slice.index_usize vals i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< n
    let acc1 ← lift (acc ||| i3)
    let n1 ← n + bits
    let (out1, acc2, n2) ← wire.pack_bits_loop0_loop0 out acc1 n1
    ok (cont (iter1, out1, acc2, n2))

/-- [glaze_joined::wire::pack_bits]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.pack_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (vals : Slice Std.U32)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U8) (acc : Std.U64) (n : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, n1) => wire.pack_bits_loop0.body vals bits iter1
      out1 acc1 n1)
    (iter, out, acc, n)

/-- [glaze_joined::wire::pack_bits]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.pack_bits
  (vals : Slice Std.U32) (bits : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len vals
  let (out1, acc, n) ←
    wire.pack_bits_loop0 { start := 0#usize, «end» := i } vals bits out 0#u64
      0#u32
  if n > 0#u32
  then let i1 ← lift (UScalar.cast .U8 acc)
       alloc.vec.Vec.push out1 i1
  else ok out1

/-- [glaze_joined::wire::in_window]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.in_window_loop.body
  (scores : Slice glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let f ← Slice.index_usize scores i
    let v1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign v f
    ok (cont (iter1, v1))

/-- [glaze_joined::wire::in_window]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.in_window_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice glaze_proof.field.Fp)
  (v : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, v1) => wire.in_window_loop.body scores iter1 v1)
    (iter, v)

/-- [glaze_joined::wire::in_window]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.in_window
  (g : keys.Group) (scores : Slice glaze_proof.field.Fp) : Result Bool := do
  let i := Slice.len scores
  let v ←
    wire.in_window_loop { start := 0#usize, «end» := i } scores
      glaze_proof.field.Fp.ZERO
  let i1 ← glaze_proof.field.Fp.to_u64 v
  let x ← lift (UScalar.hcast .I64 i1)
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  if x >= gp.follows.score.level
  then let i2 ← gp.follows.score.level + gp.follows.score.window
       ok (x < i2)
  else ok false

/-- [glaze_joined::wire::LINK]
    Source: 'glaze/joined/src/wire.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.wire.LINK : Std.Usize := 22#usize

/-- [glaze_joined::wire::RESPONSE_BITS]
    Source: 'glaze/joined/src/wire.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.wire.RESPONSE_BITS : Std.U32 := 20#u32

/-- [glaze_joined::wire::hash_bytes]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.hash_bytes (g : keys.Group) : Result Std.Usize := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let s ← glaze.params.Format.set gp.row.core.format
  let p ← mldsa.params.Set.params s
  ok p.hash

/-- [glaze_joined::wire::sum_node]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.sum_node
  (left : Array Std.U8 64#usize) (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 115#u8, 117#u8, 109#u8, 45#u8, 116#u8,
        114#u8, 101#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice left)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice right)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  mldsa.keccak.Xof.digest64 x2

/-- [glaze_joined::wire::sum_tree]: loop body 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.sum_tree_loop0_loop0.body
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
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
    let a2 ← wire.sum_node a a1
    let next1 ← alloc.vec.Vec.push next a2
    ok (cont (iter1, next1))

/-- [glaze_joined::wire::sum_tree]: loop 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.sum_tree_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (next : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, next1) => wire.sum_tree_loop0_loop0.body level iter1 next1)
    (iter, next)

/-- [glaze_joined::wire::sum_tree]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.sum_tree_loop0.body
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 64#usize)))) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))))
  := do
  let i := alloc.vec.Vec.len level
  if i > 1#usize
  then
    let i1 := alloc.vec.Vec.len level
    let i2 ← i1 / 2#usize
    let next := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i2
    let i3 := alloc.vec.Vec.len level
    let i4 ← i3 / 2#usize
    let next1 ←
      wire.sum_tree_loop0_loop0 { start := 0#usize, «end» := i4 } level next
    let levels1 ← alloc.vec.Vec.push levels level
    ok (cont (next1, levels1))
  else ok (done (level, levels))

/-- [glaze_joined::wire::sum_tree]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.sum_tree_loop0
  (level : alloc.vec.Vec (Array Std.U8 64#usize))
  (levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  loop
    (fun (level1, levels1) => wire.sum_tree_loop0.body level1 levels1)
    (level, levels)

/-- [glaze_joined::wire::sum_tree]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.sum_tree
  (leaves : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let level ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
      core.clone.CloneU8) leaves
  let i := Slice.len leaves
  let i1 ← blocks.depth i
  let i2 ← 1#usize <<< i1
  let a := Array.repeat 64#usize 0#u8
  let level1 ←
    alloc.vec.Vec.resize (core.clone.CloneArray 64#usize core.clone.CloneU8)
      level i2 a
  let (level2, levels) ←
    wire.sum_tree_loop0 level1 (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U8
      64#usize)))
  alloc.vec.Vec.push levels level2

/-- [glaze_joined::wire::cells_bytes]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.cells_bytes (g : keys.Group) : Result Std.Usize := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← glaze.params.Format.k gp.row.core.format
  let i1 ← i * 32#usize
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i2 ← lift (UScalar.cast .Usize gp1.row.core.cell_bits)
  i1 * i2

/-- [glaze_joined::wire::bound]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.bound_loop.body
  (cms : Slice (Array Std.U8 64#usize)) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let a ← Slice.index_usize cms i
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb_string x s
    ok (cont (iter1, x1))

/-- [glaze_joined::wire::bound]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.bound_loop
  (iter : core.ops.range.Range Std.Usize) (cms : Slice (Array Std.U8 64#usize))
  (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => wire.bound_loop.body cms iter1 x1)
    (iter, x)

/-- [glaze_joined::wire::bound]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.bound
  (cms : Slice (Array Std.U8 64#usize)) (root : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 24#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 106#u8, 111#u8, 105#u8,
        110#u8, 101#u8, 100#u8, 47#u8, 112#u8, 97#u8, 100#u8, 115#u8, 45#u8,
        108#u8, 105#u8, 115#u8, 116#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let i := Slice.len cms
  let x1 ← wire.bound_loop { start := 0#usize, «end» := i } cms x
  let a ← mldsa.keccak.Xof.digest64 x1
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice root)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  wire.digest (Rust.toStr "glaze-joined/bound") s3

/-- [glaze_joined::wire::pad_commit]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.pad_commit
  (context : Slice Std.U8) (seed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ context, seed ]))
  wire.digest (Rust.toStr "glaze-joined/pad-commit") s

/-- [glaze_joined::wire::seed_bytes]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.seed_bytes (g : keys.Group) : Result Std.Usize := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← form.Form.secret gp.row.form
  let i1 ← late.root_bytes g
  i + i1

/-- [glaze_joined::wire::cell_pad]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.cell_pad_loop.body
  (bits : Std.U32) (b : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let i1 ← 2#usize * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i4
    let i6 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i5 ]))
    let i7 ← 1#u16 <<< bits
    let i8 ← i7 - 1#u16
    let i9 ← lift (i6 &&& i8)
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [glaze_joined::wire::cell_pad]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.cell_pad_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (b : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U16)
  :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => wire.cell_pad_loop.body bits b iter1 out1)
    (iter, out)

/-- [glaze_joined::wire::cell_pad]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.cell_pad
  (context : Slice Std.U8) (seed : Slice Std.U8) (k : Std.Usize)
  (count : Std.Usize) (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← lift (UScalar.cast .U16 k)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ context, seed, s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/cell-pad") s1
  let i1 ← 2#usize * count
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s3) ← glaze.draw.Draw.fill d s2
  let out := alloc.vec.Vec.with_capacity Std.U16 count
  let v2 := deref_mut_back1 s3
  let b1 := deref_mut_back v2
  wire.cell_pad_loop { start := 0#usize, «end» := count } bits b1 out

/-- [glaze_joined::wire::open_sum]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.open_sum_loop0.body
  (vals : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) vals
        x
    let i1 ← x / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) cells i1
    let i2 ← x % 256#usize
    let i3 ← lift (UScalar.cast .U16 i)
    let a1 ← Array.update a i2 i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze_joined::wire::open_sum]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.open_sum_loop0
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, cells1) => wire.open_sum_loop0.body vals iter1 cells1)
    (iter, cells)

/-- [glaze_joined::wire::open_sum]: loop body 2:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.open_sum_loop1_loop0.body
  (bits : Std.U32) (pad : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some x =>
    let i ← x / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        256#usize)) cells i
    let i1 ← x % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) pad x
    let i4 ← lift (core.num.U16.wrapping_sub i2 i3)
    let i5 ← 1#u16 <<< bits
    let i6 ← i5 - 1#u16
    let i7 ← x / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) cells i7
    let i8 ← x % 256#usize
    let i9 ← lift (i4 &&& i6)
    let a2 ← Array.update a1 i8 i9
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [glaze_joined::wire::open_sum]: loop 2:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.open_sum_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize))
  (pad : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, cells1) => wire.open_sum_loop1_loop0.body bits pad iter1
      cells1)
    (iter, cells)

/-- [glaze_joined::wire::open_sum]: loop body 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.open_sum_loop1.body
  (sid : Array Std.U8 64#usize) (set : Slice Std.Usize) (block : Std.Usize)
  (k : Std.Usize) (seeds : Slice Std.U8) (rows1 : Std.Usize) (bits : Std.U32)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some l =>
    let i ← Slice.index_usize set l
    let i1 ← lift (UScalar.cast .U32 block)
    let context ← toss.context sid i i1
    let s ← lift (Array.to_slice context)
    let i2 ← size * l
    let i3 ← l + 1#usize
    let i4 ← size * i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i2, «end» := i4 }
    let i5 ← rows1 * 256#usize
    let pad ← wire.cell_pad s s1 k i5 bits
    let i6 ← rows1 * 256#usize
    let cells1 ←
      wire.open_sum_loop1_loop0 { start := 0#usize, «end» := i6 } bits cells
        pad
    ok (cont (iter1, cells1))

/-- [glaze_joined::wire::open_sum]: loop 1:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.open_sum_loop1
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (set : Slice Std.Usize) (block : Std.Usize) (k : Std.Usize)
  (seeds : Slice Std.U8) (rows1 : Std.Usize) (bits : Std.U32)
  (size : Std.Usize) (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, cells1) => wire.open_sum_loop1.body sid set block k seeds
      rows1 bits size iter1 cells1)
    (iter, cells)

/-- [glaze_joined::wire::open_sum]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.open_sum
  (g : keys.Group) (sid : Array Std.U8 64#usize) (set : Slice Std.Usize)
  (block : Std.Usize) (k : Std.Usize) (sum : Slice Std.U8)
  (seeds : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let rows1 ← glaze.params.Format.k gp.row.core.format
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let size ← wire.seed_bytes g
  let i ← rows1 * 256#usize
  let o ← wire.unpack_bits sum gp1.row.core.cell_bits i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len seeds
    let i2 := Slice.len set
    let i3 ← size * i2
    if i1 != i3
    then ok none
    else
      let a := Array.repeat 256#usize 0#u16
      let cells ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU16) a rows1
      let i4 ← rows1 * 256#usize
      let cells1 ←
        wire.open_sum_loop0 { start := 0#usize, «end» := i4 } val cells
      let i5 := Slice.len set
      let cells2 ←
        wire.open_sum_loop1 { start := 0#usize, «end» := i5 } sid set block k
          seeds rows1 gp1.row.core.cell_bits size cells1
      ok (some cells2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec (Array Std.U16 256#usize)) residual

/-- [glaze_joined::wire::get_fps]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.get_fps
  (b : Slice Std.U8) (n : Std.Usize) :
  Result (Option (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let r ← glaze_proof.pack.Reader.new b
  let (x, r1) ← glaze_proof.pack.Reader.fps r n
  let (b1, _) ← glaze_proof.pack.Reader.end r1
  if b1
  then ok (some x)
  else ok none

/-- [glaze_joined::wire::put_fps]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.put_fps
  (x : Slice glaze_proof.field.Fp) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len x
  let i1 ← glaze_proof.pack.fp_bytes i
  let w ← argument.Writer.new i1
  let w1 ← argument.Writer.fps w x
  argument.Writer.finish w1

/-- [glaze_joined::wire::HEAD]
    Source: 'glaze/joined/src/wire.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.wire.HEAD : Std.Usize := 12#usize

/-- [glaze_joined::wire::challenge]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.challenge_loop.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← mldsa.ring.centre i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [glaze_joined::wire::challenge]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.challenge_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => wire.challenge_loop.body c iter1 out1)
    (iter, out)

/-- [glaze_joined::wire::challenge]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.challenge
  (g : keys.Group) (c_tilde : Slice Std.U8) :
  Result (Array Std.I64 256#usize)
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let s ← glaze.params.Format.set gp.row.core.format
  let c ← mldsa.sample.challenge s c_tilde
  let out := Array.repeat 256#usize 0#i64
  wire.challenge_loop { start := 0#usize, «end» := 256#usize } c out

/-- [glaze_joined::wire::sum_root]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.sum_root_loop.body
  (path : Slice (Array Std.U8 64#usize))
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
           wire.sum_node h a
      else do
           let a ← Slice.index_usize path j
           wire.sum_node a h
    let at1 ← «at» / 2#usize
    ok (cont (iter1, h1, at1))

/-- [glaze_joined::wire::sum_root]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.sum_root_loop
  (iter : core.ops.range.Range Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) (h : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, h1, at1) => wire.sum_root_loop.body path iter1 h1 at1)
    (iter, h, «at»)

/-- [glaze_joined::wire::sum_root]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.sum_root
  (leaf : Array Std.U8 64#usize) (k : Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len path
  wire.sum_root_loop { start := 0#usize, «end» := i } path leaf k

/-- [glaze_joined::wire::response_bytes]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.response_bytes (g : keys.Group) : Result Std.Usize := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← glaze.params.Format.l gp.row.core.format
  let i1 ← i * 32#usize
  let i2 ← lift (UScalar.cast .Usize wire.RESPONSE_BITS)
  i1 * i2

end glaze_joined
