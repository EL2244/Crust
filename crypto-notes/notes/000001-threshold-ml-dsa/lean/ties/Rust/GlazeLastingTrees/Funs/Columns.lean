-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingTrees.Types
import Rust.GlazeLastingTrees.Funs.Trees
import Rust.GlazeLastingTrees.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::columns::session_label]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.session_label
  (store1 : Array Std.U8 64#usize) (sid : Array Std.U8 64#usize)
  (prover : Std.Usize) (verifier : Std.Usize) :
  Result lanes.Prefix
  := do
  let s ← lift (Array.to_slice store1)
  let s1 ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U8 prover)
  let i1 ← lift (UScalar.cast .U8 verifier)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  lanes.Prefix.new (Rust.toStr "glaze-lasting/session-leaf") s3

/-- [glaze_lasting::columns::setup_label]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.setup_label
  (sid : Array Std.U8 64#usize) (prover : Std.Usize) (verifier : Std.Usize) :
  Result lanes.Prefix
  := do
  let s ← lift (Array.to_slice sid)
  let i ← lift (UScalar.cast .U8 prover)
  let i1 ← lift (UScalar.cast .U8 verifier)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  lanes.Prefix.new (Rust.toStr "glaze-lasting/setup-leaf") s2

/-- [glaze_lasting::columns::{glaze_lasting::columns::Prover}::draw]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.Prover.draw_loop.body
  (self : columns.Prover) (iter : core.ops.range.Range Std.Usize)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (columns.Prover ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, roots))
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        roots
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.roots
    let i ← 32#usize * c
    let i1 ← c + 1#usize
    let i2 ← 32#usize * i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v2 := index_mut_back a1
    let roots1 := deref_mut_back v2
    ok (cont (iter1, roots1))

/-- [glaze_lasting::columns::{glaze_lasting::columns::Prover}::draw]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.Prover.draw_loop
  (iter : core.ops.range.Range Std.Usize) (self : columns.Prover)
  (roots : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (columns.Prover × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    32#usize))))
  := do
  loop
    (fun (iter1, roots1) => columns.Prover.draw_loop.body self iter1 roots1)
    (iter, roots)

/-- [glaze_lasting::columns::{glaze_lasting::columns::Prover}::draw]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Prover.draw
  (self : columns.Prover) (label : lanes.Prefix) (count : Std.Usize) :
  Result columns.Fresh
  := do
  let a := Array.repeat 32#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      params.COLUMNS
  let roots ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let (self1, roots1) ←
    columns.Prover.draw_loop { start := 0#usize, «end» := params.COLUMNS } self
      roots
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) roots1
  let s := alloc.vec.Vec.deref v1
  let sums ← trees.grower_sums self1.names label self1.depth s count
  let (s1, index_mut_back) ← Array.index_mut_usize sums 0#usize
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
  let (values, s3) := core.mem.replace s1 s2
  let sums1 := index_mut_back s3
  let (s4, _) ← Array.index_mut_usize sums1 1#usize
  let s5 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
  let (tags, _) := core.mem.replace s4 s5
  ok
    {
      values := { rows := count, data := values },
      tags := { rows := count, data := tags }
    }

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.Fresh.put_loop.body
  (place : Std.Usize) (values : Array zq.Zq 31#usize)
  (iter : core.ops.range.Range Std.Usize) (self : columns.Fresh)
  (out : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × columns.Fresh ×
    (alloc.vec.Vec zq.Zq)) (columns.Fresh × (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some c =>
    let i ← c * self.values.rows
    let «at» ← i + place
    let z ← Array.index_usize values c
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.values.data
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) v «at»
    let z2 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let out1 ← alloc.vec.Vec.push out z2
    let z3 ← Array.index_usize values c
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.values.data
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v1
        «at»
    let v2 := index_mut_back z3
    let s := deref_mut_back v2
    ok (cont (iter1, { self with values := { self.values with data := s } },
      out1))

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.Fresh.put_loop
  (iter : core.ops.range.Range Std.Usize) (self : columns.Fresh)
  (place : Std.Usize) (values : Array zq.Zq 31#usize)
  (out : alloc.vec.Vec zq.Zq) :
  Result (columns.Fresh × (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, self1, out1) => columns.Fresh.put_loop.body place values iter1
      self1 out1)
    (iter, self, out)

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put]:
    Source: 'glaze/lasting/src/columns.rs' -/
@[reducible]
def _root_.glaze_lasting.columns.Fresh.put
  (self : columns.Fresh) (place : Std.Usize) (values : Array zq.Zq 31#usize)
  (first : Std.Usize) (out : alloc.vec.Vec zq.Zq) :
  Result (columns.Fresh × (alloc.vec.Vec zq.Zq))
  := do
  columns.Fresh.put_loop { start := first, «end» := params.COLUMNS } self place
    values out

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put_rows]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.Fresh.put_rows_loop.body
  (first : Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (iter : core.ops.range.Range Std.Usize) (self : columns.Fresh)
  (out : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × columns.Fresh ×
    (alloc.vec.Vec zq.Zq)) (columns.Fresh × (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some r =>
    let i1 ← first + r
    let a ← code.Table.row { rows := i, data := s } r
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 31#usize
        (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a
    let a1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) s1
    let (self1, out1) ← columns.Fresh.put self i1 a1 0#usize out
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put_rows]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.Fresh.put_rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : columns.Fresh)
  (first : Std.Usize) (i : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  (out : alloc.vec.Vec zq.Zq) :
  Result (columns.Fresh × (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, self1, out1) => columns.Fresh.put_rows_loop.body first i s
      iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put_rows]:
    Source: 'glaze/lasting/src/columns.rs' -/
@[reducible]
def _root_.glaze_lasting.columns.Fresh.put_rows
  (self : columns.Fresh) (first : Std.Usize) (rows : code.Table)
  (out : alloc.vec.Vec zq.Zq) :
  Result (columns.Fresh × (alloc.vec.Vec zq.Zq))
  := do
  columns.Fresh.put_rows_loop { start := 0#usize, «end» := rows.rows } self
    first rows.rows rows.data out

/-- [glaze_lasting::columns::{glaze_lasting::columns::Fresh}::put_cover]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Fresh.put_cover
  (self : columns.Fresh) (place : Std.Usize) (total : zq.Zq)
  (out : alloc.vec.Vec zq.Zq) :
  Result (columns.Fresh × (alloc.vec.Vec zq.Zq))
  := do
  let a ← code.Table.row self.values place
  let drawn ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 31#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 31#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) drawn
  let i ← params.FREE
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) a1 { «end» := i }
  let a2 ← code.complete s total
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 31#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a2
  let a3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 31#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) s1
  let i1 ← params.FREE
  columns.Fresh.put self place a3 i1 out

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::draw]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Verifier.draw
  (self : columns.Verifier) (label : lanes.Prefix) (count : Std.Usize) :
  Result columns.Keys
  := do
  let data ← trees.holder_sums self.names label self.depth self.held count
  ok { keys := { rows := count, data } }

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::digit]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Verifier.digit
  (self : columns.Verifier) (c : Std.Usize) : Result zq.Zq := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) self.held.digits
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v c
  let i1 ← lift (UScalar.cast .U64 i)
  zq.Zq.from_u64 i1

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.Verifier.take_loop.body
  (self : columns.Verifier) (place : Std.Usize) (first : Std.Usize)
  (differences : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (keys : columns.Keys) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × columns.Keys)
    columns.Keys)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some c =>
    let i ← c * keys.keys.rows
    let «at» ← i + place
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) keys.keys.data
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice zq.Zq) v
        «at»
    let z1 ← columns.Verifier.digit self c
    let i1 ← c - first
    let z2 ← Slice.index_usize differences i1
    let z3 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z1 z2
    let z4 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z3
    let v1 := index_mut_back z4
    let s := deref_mut_back v1
    ok (cont (iter1, { keys := { keys.keys with data := s } }))

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.Verifier.take_loop
  (iter : core.ops.range.Range Std.Usize) (self : columns.Verifier)
  (keys : columns.Keys) (place : Std.Usize) (first : Std.Usize)
  (differences : Slice zq.Zq) :
  Result columns.Keys
  := do
  loop
    (fun (iter1, keys1) => columns.Verifier.take_loop.body self place first
      differences iter1 keys1)
    (iter, keys)

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take]:
    Source: 'glaze/lasting/src/columns.rs' -/
@[reducible]
def _root_.glaze_lasting.columns.Verifier.take
  (self : columns.Verifier) (keys : columns.Keys) (place : Std.Usize)
  (first : Std.Usize) (differences : Slice zq.Zq) :
  Result columns.Keys
  := do
  columns.Verifier.take_loop { start := first, «end» := params.COLUMNS } self
    keys place first differences

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take_rows]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.Verifier.take_rows_loop.body
  (self : columns.Verifier) (first : Std.Usize) (differences : Slice zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (keys : columns.Keys) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × columns.Keys)
    columns.Keys)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some r =>
    let i ← first + r
    let i1 ← params.COLUMNS * r
    let i2 ← r + 1#usize
    let i3 ← params.COLUMNS * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        zq.Zq) differences { start := i1, «end» := i3 }
    let keys1 ← columns.Verifier.take self keys i 0#usize s
    ok (cont (iter1, keys1))

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take_rows]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.Verifier.take_rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : columns.Verifier)
  (keys : columns.Keys) (first : Std.Usize) (differences : Slice zq.Zq) :
  Result columns.Keys
  := do
  loop
    (fun (iter1, keys1) => columns.Verifier.take_rows_loop.body self first
      differences iter1 keys1)
    (iter, keys)

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take_rows]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Verifier.take_rows
  (self : columns.Verifier) (keys : columns.Keys) (first : Std.Usize)
  (differences : Slice zq.Zq) :
  Result columns.Keys
  := do
  let i := Slice.len differences
  let i1 ← i / params.COLUMNS
  columns.Verifier.take_rows_loop { start := 0#usize, «end» := i1 } self keys
    first differences

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::take_cover]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Verifier.take_cover
  (self : columns.Verifier) (keys : columns.Keys) (place : Std.Usize)
  (differences : Slice zq.Zq) :
  Result columns.Keys
  := do
  let i ← params.FREE
  columns.Verifier.take self keys place i differences

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::expected]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.Verifier.expected_loop.body
  (self : columns.Verifier) (r : Array zq.Zq 31#usize)
  (keys : Array zq.Zq 31#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let z ← columns.Verifier.digit self c
    let z1 ← Array.index_usize r c
    let z2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let z3 ← Array.index_usize keys c
    let z4 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z2 z3
    let a ← Array.update out c z4
    ok (cont (iter1, a))

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::expected]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.Verifier.expected_loop
  (iter : core.ops.range.Range Std.Usize) (self : columns.Verifier)
  (r : Array zq.Zq 31#usize) (keys : Array zq.Zq 31#usize)
  (out : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => columns.Verifier.expected_loop.body self r keys iter1
      out1)
    (iter, out)

/-- [glaze_lasting::columns::{glaze_lasting::columns::Verifier}::expected]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.Verifier.expected
  (self : columns.Verifier) (r : Array zq.Zq 31#usize)
  (keys : Array zq.Zq 31#usize) :
  Result (Array zq.Zq 31#usize)
  := do
  let out := Array.repeat 31#usize zq.Zq.ZERO
  columns.Verifier.expected_loop { start := 0#usize, «end» := params.COLUMNS }
    self r keys out

/-- [glaze_lasting::columns::hash]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.hash_loop.body
  (sums : Slice (Array zq.Zq 31#usize)) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← zq.bytes params.COLUMNS
    let v := alloc.vec.Vec.with_capacity Std.U8 i1
    let bytes ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let a ← Slice.index_usize sums i
    let s ← lift (Array.to_slice a)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let v2 ← zq.pack s v1
    let bytes1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
    let s1 := alloc.vec.Vec.deref v3
    let x1 ← mldsa.keccak.Xof.absorb_string x s1
    ok (cont (iter1, x1))

/-- [glaze_lasting::columns::hash]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.hash_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice (Array zq.Zq 31#usize))
  (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => columns.hash_loop.body sums iter1 x1)
    (iter, x)

/-- [glaze_lasting::columns::hash]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.hash
  (context : Slice Std.U8) (prover : Std.Usize) (verifier : Std.Usize)
  (sums : Slice (Array zq.Zq 31#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 115#u8, 117#u8, 109#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let i ← lift (UScalar.cast .U8 prover)
  let i1 ← lift (UScalar.cast .U8 verifier)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let i2 := Slice.len sums
  let x3 ← columns.hash_loop { start := 0#usize, «end» := i2 } sums x2
  mldsa.keccak.Xof.digest64 x3

/-- [glaze_lasting::columns::differ]: loop body 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.columns.differ_loop.body
  (a : Array Std.U8 64#usize) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let off1 ← lift (off ||| i3)
    ok (cont (iter1, off1))

/-- [glaze_lasting::columns::differ]: loop 0:
    Source: 'glaze/lasting/src/columns.rs' -/
@[rust_loop]
def _root_.glaze_lasting.columns.differ_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (b : Slice Std.U8) (off : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, off1) => columns.differ_loop.body a b iter1 off1)
    (iter, off)

/-- [glaze_lasting::columns::differ]:
    Source: 'glaze/lasting/src/columns.rs' -/
def _root_.glaze_lasting.columns.differ
  (a : Array Std.U8 64#usize) (b : Slice Std.U8) : Result Std.U64 := do
  let i := Slice.len b
  if i != 64#usize
  then ok 1#u64
  else
    let off ←
      columns.differ_loop { start := 0#usize, «end» := 64#usize } a b 0#u8
    let i1 ← lift (UScalar.cast .U64 off)
    core.hint.black_box i1

end glaze_lasting
