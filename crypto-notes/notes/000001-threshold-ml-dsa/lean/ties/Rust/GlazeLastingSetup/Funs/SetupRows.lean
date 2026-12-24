-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSetup.Types
import Rust.GlazeLastingSetup.Funs.SetupShape
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::rows::partner]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.partner
  (own : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast_fromBool .Usize (k >= own))
  k + i

/-- [glaze_lasting::setup::rows::HALF]
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.rows.HALF : Result Std.U64 := do
  let i ← params.TIE_BITS - 1#u32
  1#u64 <<< i

/-- [glaze_lasting::setup::rows::empty]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.empty : Result code.Table := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
  ok { rows := 0#usize, data := s }

/-- [glaze_lasting::setup::rows::head]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.head_loop.body
  (table : code.Table) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) table.data
    let i ← c * table.rows
    let i1 ← c * table.rows
    let i2 ← i1 + rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v
        { start := i, «end» := i2 }
    let data1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        zq.Zq.Insts.ZeroizeDefaultIsZeroes data s
    ok (cont (iter1, data1))

/-- [glaze_lasting::setup::rows::head]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.head_loop
  (iter : core.ops.range.Range Std.Usize) (table : code.Table)
  (rows : Std.Usize) (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, data1) => setup.rows.head_loop.body table rows iter1 data1)
    (iter, data)

/-- [glaze_lasting::setup::rows::head]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.head
  (table : code.Table) (rows : Std.Usize) : Result code.Table := do
  let i ← params.COLUMNS * rows
  let v := alloc.vec.Vec.with_capacity zq.Zq i
  let data ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let data1 ←
    setup.rows.head_loop { start := 0#usize, «end» := params.COLUMNS } table
      rows data
  ok { rows, data := data1 }

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::new]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Own.new_loop0.body
  (row : moulin_mpc.mac.Rows)
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (y : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) g
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v l
    let i1 ← n + l
    let f ← moulin_mpc.mac.Rows.mask row 0#usize i1
    let i2 ← draws.near i f
    let z ← zq.Zq.from_big i2
    let y1 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes y z
    ok (cont (iter1, y1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::new]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Own.new_loop0
  (iter : core.ops.range.Range Std.Usize) (row : moulin_mpc.mac.Rows)
  (g : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (n : Std.Usize) (y : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, y1) => setup.rows.Own.new_loop0.body row g n iter1 y1)
    (iter, y)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::new]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Own.new_loop1.body
  (m : zeroize.Zeroizing (Array zq.Zq 31#usize)) (low : code.Table)
  (iter : core.ops.range.Range Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) low.data
    let i ← c * low.rows
    let i1 ← c + 1#usize
    let i2 ← i1 * low.rows
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v
        { start := i, «end» := i2 }
    let data1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        zq.Zq.Insts.ZeroizeDefaultIsZeroes data s
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) m
    let z ← Array.index_usize a c
    let data2 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes
        data1 z
    ok (cont (iter1, data2))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::new]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Own.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (m : zeroize.Zeroizing (Array zq.Zq 31#usize)) (low : code.Table)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, data1) => setup.rows.Own.new_loop1.body m low iter1 data1)
    (iter, data)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::new]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.Own.new
  (shape : setup.shape.Shape) (pairs1 : pairs.Pairs) (draws1 : draws.Draws)
  (digest : Array Std.U8 64#usize) (tied : Slice zq.Zq)
  (row : moulin_mpc.mac.Rows) :
  Result setup.rows.Own
  := do
  let g ←
    draws.Draws.chain draws1 (Rust.toStr "g") 0#usize params.TIE params.TIE_LANES
  let n ← params.Form.keyed shape.form
  let v := alloc.vec.Vec.with_capacity zq.Zq params.TIE_LANES
  let y ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let y1 ←
    setup.rows.Own.new_loop0 { start := 0#usize, «end» := params.TIE_LANES }
      row g n y
  let i ← params.Form.rows shape.form
  let i1 ← i + 2#usize
  let i2 ← params.WIDTH * i1
  let v1 ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i2
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v1
  let i3 ← params.Form.rows shape.form
  let «at» ← params.WIDTH * i3
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) values
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      zq.Zq) v2 { «end» := n }
  let s1 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s tied
  let v3 := index_mut_back s1
  let values1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) values1
  let i4 ← «at» + params.WIDTH
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq)
      v4 { start := «at», «end» := i4 }
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) y1
  let s3 := alloc.vec.Vec.deref v5
  let s4 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s2 s3
  let v6 := index_mut_back1 s4
  let values2 := deref_mut_back1 v6
  let (v7, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) values2
  let i5 ← «at» + params.WIDTH
  let (s5, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      zq.Zq) v7 { start := i5 }
  let s6 ← draws.Draws.uniform_q draws1 (Rust.toStr "M0") 0#usize params.WIDTH
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) s6
  let s7 := alloc.vec.Vec.deref v8
  let s8 ← core.slice.Slice.copy_from_slice zq.Zq.Insts.CoreMarkerCopy s5 s7
  let total ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 1#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 1#usize [ zq.Zq.ZERO ])
  let s9 ← lift (Array.to_slice digest)
  let s10 ← lift (Array.to_slice (Array.make 1#usize [ s9 ]))
  let (a, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 1#usize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) total
  let (s11, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice zq.Zq)) a ()
  let s12 ←
    pairs.Pairs.add_zero_q pairs1 (Rust.toStr "glaze-lasting/mask-pad") s10 s11
  let i6 ← params.FREE
  let s13 ← draws.Draws.uniform_q draws1 (Rust.toStr "M") 0#usize i6
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) s13
  let s14 := alloc.vec.Vec.deref v9
  let a1 := index_mut_back3 s12
  let total1 := deref_mut_back3 a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      1#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes))
      total1
  let z ← Array.index_usize a2 0#usize
  let a3 ← code.complete s14 z
  let m ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 31#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a3
  let v10 := index_mut_back2 s8
  let values3 := deref_mut_back2 v10
  let v11 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) values3
  let s15 := alloc.vec.Vec.deref v11
  let low ← code.encode s15
  let count ← setup.shape.Shape.places shape
  let i7 ← params.COLUMNS * count
  let v12 := alloc.vec.Vec.with_capacity zq.Zq i7
  let data ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v12
  let data1 ←
    setup.rows.Own.new_loop1 { start := 0#usize, «end» := params.COLUMNS } m
      low data
  ok { y := y1, rows := { rows := count, data := data1 } }

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::commit]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Own.commit_loop.body
  (roots : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (nodes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some c =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        nodes
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) roots
    let i ← 32#usize * c
    let i1 ← c + 1#usize
    let i2 ← 32#usize * i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v2 := index_mut_back a1
    let nodes1 := deref_mut_back v2
    ok (cont (iter1, nodes1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::commit]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Own.commit_loop
  (iter : core.ops.range.Range Std.Usize)
  (roots : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (nodes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, nodes1) => setup.rows.Own.commit_loop.body roots iter1 nodes1)
    (iter, nodes)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Own}::commit]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.Own.commit
  (self : setup.rows.Own) (shape : setup.shape.Shape)
  (sid : Array Std.U8 64#usize) (draws1 : draws.Draws)
  (a : Array Std.Usize 2#usize) (strings1 : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (columns.Prover × (alloc.vec.Vec Std.U8))
  := do
  let own ← Array.index_usize a 0#usize
  let h ← Array.index_usize a 1#usize
  let names ← trees.Names.new sid own h 0#u8
  let depth ← params.Form.impl.digit shape.form
  let i ← 32#usize * params.COLUMNS
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let roots ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) roots
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← draws.Draws.bytes draws1 (Rust.toStr "root") h s
  let a1 := Array.repeat 32#usize 0#u8
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a1
      params.COLUMNS
  let nodes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v2
  let v3 := deref_mut_back1 s1
  let roots1 := deref_mut_back v3
  let nodes1 ←
    setup.rows.Own.commit_loop { start := 0#usize, «end» := params.COLUMNS }
      roots1 nodes
  let i1 ← setup.shape.Shape.transfers shape
  let both ← setup.transfers.twins strings1 i1
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) nodes1
  let s2 := alloc.vec.Vec.deref v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)))) both
  let s3 := alloc.vec.Vec.deref v5
  let z ← trees.grow names depth s2 s3
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v6
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
  let t ← setup.rows.empty
  let p ← columns.setup_label sid own h
  let i2 ← setup.shape.Shape.places shape
  let fresh ←
    columns.Prover.draw { names, depth, roots := roots1, tags := t } p i2
  let i3 ← setup.shape.Shape.places shape
  let i4 ← params.COLUMNS * i3
  let v7 := alloc.vec.Vec.with_capacity zq.Zq i4
  let differences ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) v7
  let (v8, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) differences
  let (fresh1, v9) ← columns.Fresh.put_rows fresh 0#usize self.rows v8
  let differences1 := deref_mut_back2 v9
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      zq.Zq.Insts.ZeroizeDefaultIsZeroes)) differences1
  let s5 := alloc.vec.Vec.deref v10
  let out2 ← zq.pack s5 out1
  ok ({ names, depth, roots := roots1, tags := fresh1.tags }, out2)

/-- [glaze_lasting::setup::rows::hold]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.hold_loop.body
  (strings1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (nodes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nodes)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        nodes
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v x
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← 32#usize * x
    let i1 ← x + 1#usize
    let i2 ← 32#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) strings1 { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v1 := index_mut_back a1
    let nodes1 := deref_mut_back v1
    ok (cont (iter1, nodes1))

/-- [glaze_lasting::setup::rows::hold]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.hold_loop
  (iter : core.ops.range.Range Std.Usize) (strings1 : Slice Std.U8)
  (nodes : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, nodes1) => setup.rows.hold_loop.body strings1 iter1 nodes1)
    (iter, nodes)

/-- [glaze_lasting::setup::rows::hold]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.hold
  (shape : setup.shape.Shape) (sid : Array Std.U8 64#usize)
  (a : Array Std.Usize 2#usize) (choices : Slice Std.U8)
  (strings1 : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result columns.Verifier error.Abort)
  := do
  let j ← Array.index_usize a 0#usize
  let own ← Array.index_usize a 1#usize
  let names ← trees.Names.new sid j own 0#u8
  let depth ← params.Form.impl.digit shape.form
  let cut ← setup.shape.Shape.trees shape
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
      { start := cut }
  let i ← setup.shape.Shape.places shape
  let i1 ← params.COLUMNS * i
  let (differences, off) ← zq.unpack_masked s i1
  let differences1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) differences
  let r ← error.check error.Abort.Form (off = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a1 := Array.repeat 32#usize 0#u8
    let i2 ← setup.shape.Shape.transfers shape
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
        a1 i2
    let nodes ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes))) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        nodes
    let i3 := alloc.vec.Vec.len v1
    let nodes1 ←
      setup.rows.hold_loop { start := 0#usize, «end» := i3 } strings1 nodes
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := cut }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        nodes1
    let s2 := alloc.vec.Vec.deref v2
    let (held, off1) ← trees.puncture names depth s1 choices s2
    let r1 ← error.check error.Abort.Transfer (off1 = 0#u64)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let t ← setup.rows.empty
      let p ← columns.setup_label sid j own
      let i4 ← setup.shape.Shape.places shape
      let keys ← columns.Verifier.draw { names, depth, held, keys := t } p i4
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          zq.Zq.Insts.ZeroizeDefaultIsZeroes)) differences1
      let s3 := alloc.vec.Vec.deref v3
      let keys1 ←
        columns.Verifier.take_rows { names, depth, held, keys := t } keys
          0#usize s3
      ok (core.result.Result.Ok { names, depth, held, keys := keys1.keys })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        columns.Verifier (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      columns.Verifier (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::setup::rows::lasting]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.lasting_loop.body
  (shape : setup.shape.Shape) (iter : core.ops.range.Range Std.Usize)
  (provers : Slice columns.Prover) (verifiers : Slice columns.Verifier) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    columns.Prover) × (Slice columns.Verifier)) ((Slice columns.Prover) ×
    (Slice columns.Verifier)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (provers, verifiers))
  | some x =>
    let p ← Slice.index_usize provers x
    let i ← params.Form.rows shape.form
    let t ← setup.rows.head p.tags i
    let (p1, index_mut_back) ← Slice.index_mut_usize provers x
    let provers1 := index_mut_back p1
    let (p2, index_mut_back1) ← Slice.index_mut_usize provers1 x
    let v ← Slice.index_usize verifiers x
    let i1 ← params.Form.rows shape.form
    let t1 ← setup.rows.head v.keys i1
    let (v1, index_mut_back2) ← Slice.index_mut_usize verifiers x
    let verifiers1 := index_mut_back2 v1
    let (v2, index_mut_back3) ← Slice.index_mut_usize verifiers1 x
    let s := index_mut_back3 { v2 with keys := t1 }
    let s1 := index_mut_back1 { p2 with tags := t }
    ok (cont (iter1, s1, s))

/-- [glaze_lasting::setup::rows::lasting]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.lasting_loop
  (iter : core.ops.range.Range Std.Usize) (shape : setup.shape.Shape)
  (provers : Slice columns.Prover) (verifiers : Slice columns.Verifier) :
  Result ((Slice columns.Prover) × (Slice columns.Verifier))
  := do
  loop
    (fun (iter1, provers1, verifiers1) => setup.rows.lasting_loop.body shape
      iter1 provers1 verifiers1)
    (iter, provers, verifiers)

/-- [glaze_lasting::setup::rows::lasting]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.lasting
  (shape : setup.shape.Shape) (provers : Slice columns.Prover)
  (verifiers : Slice columns.Verifier) :
  Result ((Slice columns.Prover) × (Slice columns.Verifier))
  := do
  let i := Slice.len provers
  setup.rows.lasting_loop { start := 0#usize, «end» := i } shape provers
    verifiers

/-- [glaze_lasting::setup::rows::tossed]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.tossed
  (label : Slice Std.U8) (digest : Array Std.U8 64#usize)
  (total : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice digest)
  let x1 ← mldsa.keccak.Xof.absorb_string x s
  let s1 ← lift (Array.to_slice total)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  mldsa.keccak.Xof.finish x2

/-- [glaze_lasting::setup::rows::residues]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.residues
  (s : mldsa.keccak.Stream) (count : Std.Usize) :
  Result ((alloc.vec.Vec zq.Zq) × mldsa.keccak.Stream)
  := do
  let out ← alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO count
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (s2, s3) ← zq.Zq.fill s s1
  let out1 := deref_mut_back s3
  ok (out1, s2)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::new]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.First.new_loop0.body
  (beta : alloc.vec.Vec zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some _ =>
    let s := alloc.vec.Vec.deref beta
    let data1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        zq.Zq.Insts.ZeroizeDefaultIsZeroes data s
    ok (cont (iter1, data1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::new]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.First.new_loop0
  (iter : core.ops.range.Range Std.Usize) (beta : alloc.vec.Vec zq.Zq)
  (data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, data1) => setup.rows.First.new_loop0.body beta iter1 data1)
    (iter, data)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::new]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.First.new_loop1.body
  (count : Std.Usize) (range : Std.U32) (s : mldsa.keccak.Stream)
  (omega : alloc.vec.Vec Std.U32) (b : Array Std.U8 4#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.U32) × (Array
    Std.U8 4#usize)) (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len omega
  if i < count
  then
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let b1 := to_slice_mut_back s3
    let i1 ← lift (core.num.U32.from_le_bytes b1)
    let i2 ← 255#u32 * range
    if i1 < i2
    then
      let i3 ← lift (core.num.U32.from_le_bytes b1)
      let i4 ← i3 % range
      let omega1 ← alloc.vec.Vec.push omega i4
      ok (cont (s2, omega1, b1))
    else ok (cont (s2, omega, b1))
  else ok (done omega)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::new]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.First.new_loop1
  (s : mldsa.keccak.Stream) (count : Std.Usize) (range : Std.U32)
  (omega : alloc.vec.Vec Std.U32) (b : Array Std.U8 4#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (s1, omega1, b1) => setup.rows.First.new_loop1.body count range s1
      omega1 b1)
    (s, omega, b)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::new]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.First.new
  (shape : setup.shape.Shape) (digest : Array Std.U8 64#usize)
  (total : Array Std.U8 64#usize) :
  Result setup.rows.First
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 116#u8, 111#u8, 115#u8, 115#u8,
        45#u8, 97#u8
        ]))
  let s1 ← setup.rows.tossed s digest total
  let i ← params.Form.rows shape.form
  let rows ← i + 2#usize
  let i1 ← rows - 1#usize
  let (beta, s2) ← setup.rows.residues s1 i1
  let i2 ← params.COLUMNS * rows
  let v := alloc.vec.Vec.with_capacity zq.Zq i2
  let data ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let beta1 ← alloc.vec.Vec.push beta zq.Zq.ONE
  let data1 ←
    setup.rows.First.new_loop0 { start := 0#usize, «end» := params.COLUMNS }
      beta1 data
  let i3 ← params.Form.keyed shape.form
  let count ← params.TIE_LANES * i3
  let i4 ← setup.rows.HALF
  let i5 ← lift (UScalar.cast .U32 i4)
  let i6 ← 2#u32 * i5
  let range ← i6 + 1#u32
  let omega := alloc.vec.Vec.with_capacity Std.U32 count
  let b := Array.repeat 4#usize 0#u8
  let omega1 ← setup.rows.First.new_loop1 s2 count range omega b
  ok { beta := { rows, data := data1 }, omega := omega1 }

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::sum]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.First.sum
  (self : setup.rows.First) (table : code.Table) :
  Result (Array zq.Zq 31#usize)
  := do
  code.dot self.beta table 0#usize

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.First.claims_loop0.body
  (tied : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    zq.Sum)) (zeroize.Zeroizing zq.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some x =>
    let (s, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (zeroize.Zeroize.Blanket zq.Sum.Insts.ZeroizeDefaultIsZeroes) all
    let z ← Slice.index_usize tied x
    let i ← setup.rows.HALF
    let s1 ← zq.Sum.add_small s z i
    let all1 := deref_mut_back s1
    ok (cont (iter1, all1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.First.claims_loop0
  (iter : core.ops.range.Range Std.Usize) (tied : Slice zq.Zq)
  (all : zeroize.Zeroizing zq.Sum) :
  Result (zeroize.Zeroizing zq.Sum)
  := do
  loop
    (fun (iter1, all1) => setup.rows.First.claims_loop0.body tied iter1 all1)
    (iter, all)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]: loop body 2:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.First.claims_loop1_loop0.body
  (self : setup.rows.First) (tied : Slice zq.Zq) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : zeroize.Zeroizing zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    zq.Sum)) (setup.rows.First × (zeroize.Zeroizing zq.Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some x =>
    let (s, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (zeroize.Zeroize.Blanket zq.Sum.Insts.ZeroizeDefaultIsZeroes) sum
    let z ← Slice.index_usize tied x
    let i := Slice.len tied
    let i1 ← l * i
    let i2 ← i1 + x
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.omega i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let s1 ← zq.Sum.add_small s z i4
    let sum1 := deref_mut_back s1
    ok (cont (iter1, sum1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]: loop 2:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.First.claims_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.rows.First)
  (tied : Slice zq.Zq) (l : Std.Usize) (sum : zeroize.Zeroizing zq.Sum) :
  Result (setup.rows.First × (zeroize.Zeroizing zq.Sum))
  := do
  loop
    (fun (iter1, sum1) => setup.rows.First.claims_loop1_loop0.body self tied l
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.First.claims_loop1.body
  (tied : Slice zq.Zq) (y : Slice zq.Zq) (lambda : zq.Zq)
  (all : zeroize.Zeroizing zq.Sum) (iter : core.ops.range.Range Std.Usize)
  (self : setup.rows.First)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.rows.First ×
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let sum ←
      zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
        zq.Sum.Insts.ZeroizeDefaultIsZeroes) zq.Sum.ZERO
    let i := Slice.len tied
    let (self1, sum1) ←
      setup.rows.First.claims_loop1_loop0 { start := 0#usize, «end» := i } self
        tied l sum
    let s ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        zq.Sum.Insts.ZeroizeDefaultIsZeroes) sum1
    let z ← zq.Sum.reduce s
    let s1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        zq.Sum.Insts.ZeroizeDefaultIsZeroes) all
    let z1 ← zq.Sum.reduce s1
    let z2 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let z3 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul lambda z2
    let z4 ← Slice.index_usize y l
    let z5 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z3 z4
    let out1 ←
      moulin_core.secret.SecretVec.push zq.Zq.Insts.ZeroizeDefaultIsZeroes out
        z5
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.First.claims_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.rows.First)
  (tied : Slice zq.Zq) (y : Slice zq.Zq) (lambda : zq.Zq)
  (all : zeroize.Zeroizing zq.Sum)
  (out : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  loop
    (fun (iter1, self1, out1) => setup.rows.First.claims_loop1.body tied y
      lambda all iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::First}::claims]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.First.claims
  (self : setup.rows.First) (pairs1 : pairs.Pairs)
  (digest : Array Std.U8 64#usize) (tied : Slice zq.Zq) (y : Slice zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec zq.Zq))
  := do
  let s := alloc.vec.Vec.deref pairs1.set
  let lambda ← zq.lagrange s pairs1.place 0#i64
  let all ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      zq.Sum.Insts.ZeroizeDefaultIsZeroes) zq.Sum.ZERO
  let i := Slice.len tied
  let all1 ←
    setup.rows.First.claims_loop0 { start := 0#usize, «end» := i } tied all
  let v := alloc.vec.Vec.with_capacity zq.Zq params.TIE_LANES
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let out1 ←
    setup.rows.First.claims_loop1
      { start := 0#usize, «end» := params.TIE_LANES } self tied y lambda all1
      out
  let s1 ← lift (Array.to_slice digest)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) out1
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 ←
    pairs.Pairs.add_zero_q pairs1 (Rust.toStr "glaze-lasting/claim-pad") s2 s3
  let v2 := deref_mut_back1 s4
  ok (deref_mut_back v2)

/-- [glaze_lasting::setup::rows::lanes]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.lanes_loop.body
  (shape : setup.shape.Shape) (limbs : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Std.U64) ((alloc.vec.Vec Std.I64) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, off))
  | some l =>
    let i ← 3#usize * l
    let i1 ← i + 1#usize
    let i2 ← Slice.index_usize limbs i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← 3#usize * l
    let i5 ← i4 + 2#usize
    let i6 ← Slice.index_usize limbs i5
    let i7 ← lift (UScalar.cast .U128 i6)
    let i8 ← i7 <<< 44#i32
    let i9 ← i3 + i8
    let high ← zq.Zq.from_words i9 0#u64
    let i10 ← 3#usize * l
    let i11 ← Slice.index_usize limbs i10
    let z ← zq.Zq.from_u64 i11
    let i12 ← 1#u64 <<< 44#i32
    let z1 ← zq.Zq.from_u64 i12
    let z2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul high z1
    let z3 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z z2
    let w ← zq.Zq.centred z3
    let i13 ← setup.shape.Shape.bound shape
    let i14 ← moulin_mpc.ring.int192.I192.from_i128 i13
    let i15 ← moulin_mpc.ring.int192.I192.above w i14
    let off1 ← lift (off ||| i15)
    let i16 ← moulin_mpc.ring.int192.I192.low_i64 w
    let out1 ← alloc.vec.Vec.push out i16
    ok (cont (iter1, out1, off1))

/-- [glaze_lasting::setup::rows::lanes]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (shape : setup.shape.Shape)
  (limbs : Slice Std.U64) (out : alloc.vec.Vec Std.I64) (off : Std.U64) :
  Result ((alloc.vec.Vec Std.I64) × Std.U64)
  := do
  loop
    (fun (iter1, out1, off1) => setup.rows.lanes_loop.body shape limbs iter1
      out1 off1)
    (iter, out, off)

/-- [glaze_lasting::setup::rows::lanes]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.lanes
  (shape : setup.shape.Shape) (limbs : Slice Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.I64) error.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I64 params.TIE_LANES
  let (out1, off) ←
    setup.rows.lanes_loop { start := 0#usize, «end» := params.TIE_LANES } shape
      limbs out 0#u64
  let r ← error.check error.Abort.LaneBound (off = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.I64) (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (mac : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mac)
  | some _ =>
    let (f, s1) ← pairs.draw_p s
    let (f1, s2) ← pairs.draw_p s1
    let (f2, s3) ← pairs.draw_p s2
    let mac1 ←
      alloc.vec.Vec.push mac (Array.make 3#usize [ f, f1, f2 ] : Array
        moulin_core.field.Fp 3#usize)
    ok (cont (iter1, s3, mac1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.new_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (mac : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, s1, mac1) => setup.rows.Second.new_loop0.body iter1 s1 mac1)
    (iter, s, mac)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.new_loop1.body
  (chi : alloc.vec.Vec zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (all : zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Sum) zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) chi l
    let i ← setup.rows.HALF
    let all1 ← zq.Sum.add_small all z i
    ok (cont (iter1, all1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.new_loop1
  (iter : core.ops.range.Range Std.Usize) (chi : alloc.vec.Vec zq.Zq)
  (all : zq.Sum) :
  Result zq.Sum
  := do
  loop
    (fun (iter1, all1) => setup.rows.Second.new_loop1.body chi iter1 all1)
    (iter, all)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop body 3:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.new_loop2_loop0.body
  (first : setup.rows.First) (n : Std.Usize) (chi : alloc.vec.Vec zq.Zq)
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Sum)
    (setup.rows.First × zq.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, sum))
  | some l =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) chi l
    let i ← l * n
    let i1 ← i + x
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        first.omega i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let sum1 ← zq.Sum.add_small sum z i3
    ok (cont (iter1, sum1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop 3:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.new_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (first : setup.rows.First)
  (n : Std.Usize) (chi : alloc.vec.Vec zq.Zq) (x : Std.Usize) (sum : zq.Sum) :
  Result (setup.rows.First × zq.Sum)
  := do
  loop
    (fun (iter1, sum1) => setup.rows.Second.new_loop2_loop0.body first n chi x
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop body 2:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.new_loop2.body
  (n : Std.Usize) (chi : alloc.vec.Vec zq.Zq) (all : zq.Sum)
  (iter : core.ops.range.Range Std.Usize) (first : setup.rows.First)
  (joined : alloc.vec.Vec zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.rows.First ×
    (alloc.vec.Vec zq.Zq)) (alloc.vec.Vec zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done joined)
  | some x =>
    let (first1, sum) ←
      setup.rows.Second.new_loop2_loop0
        { start := 0#usize, «end» := params.TIE_LANES } first n chi x
        zq.Sum.ZERO
    let z ← zq.Sum.reduce sum
    let z1 ← zq.Sum.reduce all
    let z2 ← zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let joined1 ← alloc.vec.Vec.push joined z2
    ok (cont (iter1, first1, joined1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop 2:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.new_loop2
  (iter : core.ops.range.Range Std.Usize) (first : setup.rows.First)
  (n : Std.Usize) (chi : alloc.vec.Vec zq.Zq) (all : zq.Sum)
  (joined : alloc.vec.Vec zq.Zq) :
  Result (alloc.vec.Vec zq.Zq)
  := do
  loop
    (fun (iter1, first1, joined1) => setup.rows.Second.new_loop2.body n chi all
      iter1 first1 joined1)
    (iter, first, joined)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop body 5:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.new_loop3_loop0.body
  (gamma : alloc.vec.Vec zq.Zq) (point : zq.Zq)
  (iter : core.ops.range.Range Std.Usize) («at» : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq) zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some e =>
    let z ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul «at» point
    let i := alloc.vec.Vec.len gamma
    let i1 ← i - 1#usize
    let i2 ← i1 - e
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) gamma
        i2
    let at1 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    ok (cont (iter1, at1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop 5:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.new_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (gamma : alloc.vec.Vec zq.Zq)
  (point : zq.Zq) («at» : zq.Zq) :
  Result zq.Zq
  := do
  loop
    (fun (iter1, at1) => setup.rows.Second.new_loop3_loop0.body gamma point
      iter1 at1)
    (iter, «at»)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop body 4:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.new_loop3.body
  (set : Slice Std.Usize) (gamma : alloc.vec.Vec zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array zq.Zq 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    zq.Zq 2#usize))) (alloc.vec.Vec (Array zq.Zq 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let lambda ← zq.lagrange set j 0#i64
    let i ← lift (UScalar.cast .U64 j)
    let i1 ← i + 1#u64
    let point ← zq.Zq.from_u64 i1
    let i2 := alloc.vec.Vec.len gamma
    let «at» ←
      setup.rows.Second.new_loop3_loop0 { start := 0#usize, «end» := i2 } gamma
        point zq.Zq.ZERO
    let z ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul lambda point
    let z1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z «at»
    let factors1 ←
      alloc.vec.Vec.push factors (Array.make 2#usize [ lambda, z1 ] : Array
        zq.Zq 2#usize)
    ok (cont (iter1, factors1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]: loop 4:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.new_loop3
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (gamma : alloc.vec.Vec zq.Zq) (factors : alloc.vec.Vec (Array zq.Zq 2#usize))
  :
  Result (alloc.vec.Vec (Array zq.Zq 2#usize))
  := do
  loop
    (fun (iter1, factors1) => setup.rows.Second.new_loop3.body set gamma iter1
      factors1)
    (iter, factors)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::new]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.Second.new
  (shape : setup.shape.Shape) (first : setup.rows.First)
  (set : Slice Std.Usize) (digest : Array Std.U8 64#usize)
  (total : Array Std.U8 64#usize) :
  Result setup.rows.Second
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 116#u8, 111#u8, 115#u8, 115#u8,
        45#u8, 98#u8
        ]))
  let s1 ← setup.rows.tossed s digest total
  let n ← params.Form.keyed shape.form
  let (chi, s2) ← setup.rows.residues s1 params.TIE_LANES
  let (zero, s3) ← setup.rows.residues s2 n
  let i ← shape.parties - shape.threshold
  let (gamma, s4) ← setup.rows.residues s3 i
  let mac ←
    setup.rows.Second.new_loop0 { start := 0#usize, «end» := params.TIE_LANES }
      s4 (alloc.vec.Vec.new moulin_core.field.F3)
  let joined := alloc.vec.Vec.with_capacity zq.Zq n
  let all ←
    setup.rows.Second.new_loop1 { start := 0#usize, «end» := params.TIE_LANES }
      chi zq.Sum.ZERO
  let joined1 ←
    setup.rows.Second.new_loop2 { start := 0#usize, «end» := n } first n chi
      all joined
  let i1 := Slice.len set
  let factors := alloc.vec.Vec.with_capacity (Array zq.Zq 2#usize) i1
  let i2 := Slice.len set
  let factors1 ←
    setup.rows.Second.new_loop3 { start := 0#usize, «end» := i2 } set gamma
      factors
  let s5 := alloc.vec.Vec.deref joined1
  let lanes1 ← code.encode s5
  let s6 := alloc.vec.Vec.deref zero
  let zero1 ← code.encode s6
  let s7 := alloc.vec.Vec.deref chi
  let masks ← code.encode s7
  ok { chi, lanes := lanes1, zero := zero1, masks, factors := factors1, mac }

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::sum]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.sum_loop.body
  (v : alloc.vec.Vec (Array zq.Zq 2#usize)) (j : Std.Usize)
  (a : zeroize.Zeroizing (Array zq.Zq 31#usize))
  (b : zeroize.Zeroizing (Array zq.Zq 31#usize))
  (m : zeroize.Zeroizing (Array zq.Zq 31#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Array zq.Zq 31#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array zq.Zq
    31#usize)) (Array zq.Zq 31#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let (z, index_mut_back) ← Array.index_mut_usize out c
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        2#usize)) v j
    let z1 ← Array.index_usize a1 0#usize
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a
    let z2 ← Array.index_usize a2 c
    let z3 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z1 z2
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array zq.Zq
        2#usize)) v j
    let z4 ← Array.index_usize a3 1#usize
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) b
    let z5 ← Array.index_usize a4 c
    let z6 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z4 z5
    let z7 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z3 z6
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes)) m
    let z8 ← Array.index_usize a5 c
    let z9 ← zq.Zq.Insts.CoreOpsArithAddZqZq.add z7 z8
    let z10 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign z z9
    let a6 := index_mut_back z10
    ok (cont (iter1, a6))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::sum]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array zq.Zq 2#usize)) (j : Std.Usize)
  (a : zeroize.Zeroizing (Array zq.Zq 31#usize))
  (b : zeroize.Zeroizing (Array zq.Zq 31#usize)) (out : Array zq.Zq 31#usize)
  (m : zeroize.Zeroizing (Array zq.Zq 31#usize)) :
  Result (Array zq.Zq 31#usize)
  := do
  loop
    (fun (iter1, out1) => setup.rows.Second.sum_loop.body v j a b m iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::sum]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.Second.sum
  (self : setup.rows.Second) (j : Std.Usize) (table : code.Table) :
  Result (Array zq.Zq 31#usize)
  := do
  let a ← code.dot self.lanes table 0#usize
  let a1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 31#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a
  let a2 ← code.dot self.zero table 0#usize
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 31#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a2
  let out ← code.dot self.masks table self.lanes.rows
  let i ← table.rows - 1#usize
  let a3 ← code.Table.row table i
  let m ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 31#usize
      (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)) a3
  setup.rows.Second.sum_loop { start := 0#usize, «end» := params.COLUMNS }
    self.factors j a1 b out m

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::ties]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.ties_loop0.body
  (polynomials : Slice (alloc.vec.Vec zq.Zq))
  (iter : core.ops.range.Range Std.Usize) (sum : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq) zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let v ← Slice.index_usize polynomials j
    let s := alloc.vec.Vec.deref v
    let z ← code.total s
    let sum1 ← zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign sum z
    ok (cont (iter1, sum1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::ties]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.ties_loop0
  (iter : core.ops.range.Range Std.Usize)
  (polynomials : Slice (alloc.vec.Vec zq.Zq)) (sum : zq.Zq) :
  Result zq.Zq
  := do
  loop
    (fun (iter1, sum1) => setup.rows.Second.ties_loop0.body polynomials iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::ties]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.ties_loop1.body
  (self : setup.rows.Second) (w : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq) zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq)
        self.chi l
    let i ← Slice.index_usize w l
    let z1 ← zq.Zq.from_i64 i
    let z2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let sum1 ← zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign sum z2
    ok (cont (iter1, sum1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::ties]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.ties_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.rows.Second)
  (w : Slice Std.I64) (sum : zq.Zq) :
  Result zq.Zq
  := do
  loop
    (fun (iter1, sum1) => setup.rows.Second.ties_loop1.body self w iter1 sum1)
    (iter, sum)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::ties]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.Second.ties
  (self : setup.rows.Second) (polynomials : Slice (alloc.vec.Vec zq.Zq))
  (w : Slice Std.I64) :
  Result (core.result.Result Unit error.Abort)
  := do
  let i := Slice.len polynomials
  let sum ←
    setup.rows.Second.ties_loop0 { start := 0#usize, «end» := i } polynomials
      zq.Zq.ZERO
  let sum1 ←
    setup.rows.Second.ties_loop1
      { start := 0#usize, «end» := params.TIE_LANES } self w sum
  let i1 ← zq.Zq.any sum1
  error.check error.Abort.Tie (i1 = 0#u64)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::element]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.element_loop0_loop0.body
  (self : setup.rows.Second) (v : alloc.vec.Vec Std.U32) (n : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (setup.rows.Second × (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, factors))
  | some x =>
    let i ← l * n
    let i1 ← i + x
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← setup.rows.HALF
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← i3 - i5
    let omega ← moulin_core.field.Fp.from_i64 i6
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) self.mac l
    let f2 ← moulin_core.field.F3.scale f1 omega
    let f3 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors x
    let factors1 := index_mut_back f3
    ok (cont (iter1, factors1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::element]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.element_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.rows.Second)
  (v : alloc.vec.Vec Std.U32) (n : Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) (l : Std.Usize) :
  Result (setup.rows.Second × (alloc.vec.Vec moulin_core.field.F3))
  := do
  loop
    (fun (iter1, factors1) => setup.rows.Second.element_loop0_loop0.body self v
      n l iter1 factors1)
    (iter, factors)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::element]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.Second.element_loop0.body
  (v : alloc.vec.Vec Std.U32) (w : Slice Std.I64) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : setup.rows.Second)
  (constant : moulin_core.field.F3)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.rows.Second ×
    moulin_core.field.F3 × (alloc.vec.Vec moulin_core.field.F3))
    (setup.rows.Second × moulin_core.field.F3 × (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, constant, factors))
  | some l =>
    let (self1, factors1) ←
      setup.rows.Second.element_loop0_loop0 { start := 0#usize, «end» := n }
        self v n factors l
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) self1.mac l
    let i ← Slice.index_usize w l
    let f1 ← moulin_core.field.Fp.from_i64 i
    let f2 ← moulin_core.field.F3.scale f f1
    let constant1 ←
      moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub constant f2
    ok (cont (iter1, self1, constant1, factors1))

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::element]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.Second.element_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.rows.Second)
  (v : alloc.vec.Vec Std.U32) (w : Slice Std.I64) (n : Std.Usize)
  (constant : moulin_core.field.F3)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (setup.rows.Second × moulin_core.field.F3 × (alloc.vec.Vec
    moulin_core.field.F3))
  := do
  loop
    (fun (iter1, self1, constant1, factors1) =>
      setup.rows.Second.element_loop0.body v w n iter1 self1 constant1
      factors1)
    (iter, self, constant, factors)

/-- [glaze_lasting::setup::rows::{glaze_lasting::setup::rows::Second}::element]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.Second.element
  (self : setup.rows.Second) (first : setup.rows.First)
  (row : moulin_mpc.mac.Rows) (w : Slice Std.I64) :
  Result moulin_mpc.mac.Opening
  := do
  let i := alloc.vec.Vec.len first.omega
  let n ← i / params.TIE_LANES
  let factors ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO n
  let (self1, constant, factors1) ←
    setup.rows.Second.element_loop0
      { start := 0#usize, «end» := params.TIE_LANES } self first.omega w n
      moulin_core.field.F3.ZERO factors
  let s := alloc.vec.Vec.deref self1.mac
  let factors2 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.F3.Insts.CoreCloneClone
      factors1 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ constant ]))
  moulin_mpc.mac.Rows.combine row factors2 s1

/-- [glaze_lasting::setup::rows::hashes]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.hashes_loop.body
  (pairs1 : pairs.Pairs) (step : Std.U8) (digest : Array Std.U8 64#usize)
  (sums : Slice (Array zq.Zq 31#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h ← setup.rows.partner pairs1.place k
    let s ← lift (Array.to_slice digest)
    let s1 ← lift (Array.to_slice digest)
    let i ← k + 1#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array zq.Zq 31#usize)) sums { start := k, «end» := i }
    let a ← columns.hash s1 pairs1.place h s2
    let s3 ← lift (Array.to_slice a)
    let out1 ← pairs.Pairs.hand pairs1 h step s s3 out
    ok (cont (iter1, out1))

/-- [glaze_lasting::setup::rows::hashes]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.hashes_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : pairs.Pairs)
  (step : Std.U8) (digest : Array Std.U8 64#usize)
  (sums : Slice (Array zq.Zq 31#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.rows.hashes_loop.body pairs1 step digest sums
      iter1 out1)
    (iter, out)

/-- [glaze_lasting::setup::rows::hashes]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.hashes
  (pairs1 : pairs.Pairs) (step : Std.U8) (digest : Array Std.U8 64#usize)
  (sums : Slice (Array zq.Zq 31#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len sums
  let i1 ← setup.shape.HASHED
  let i2 ← i1 * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len sums
  setup.rows.hashes_loop { start := 0#usize, «end» := i3 } pairs1 step digest
    sums out

/-- [glaze_lasting::setup::rows::listed]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.listed_loop.body
  (bytes : Slice Std.U8) (count : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec zq.Zq)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec zq.Zq)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fits))
  | some j =>
    let i ← size * j
    let i1 ← j + 1#usize
    let i2 ← size * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i, «end» := i2 }
    let o1 ← zq.unpack s count
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some values =>
      let out1 ← alloc.vec.Vec.push out values
      ok (cont (iter1, out1, fits))

/-- [glaze_lasting::setup::rows::listed]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.listed_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (count : Std.Usize) (size : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (fits : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec zq.Zq)) × Bool)
  := do
  loop
    (fun (iter1, out1, fits1) => setup.rows.listed_loop.body bytes count size
      iter1 out1 fits1)
    (iter, out, fits)

/-- [glaze_lasting::setup::rows::listed]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.listed
  (bytes : Slice Std.U8) (parties : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec zq.Zq)) error.Abort)
  := do
  let size ← zq.bytes count
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec zq.Zq) parties
  let (out1, fits) ←
    setup.rows.listed_loop { start := 0#usize, «end» := parties } bytes count
      size out true
  let r ← error.check error.Abort.Form fits
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec zq.Zq)) (core.convert.FromSame error.Abort)
      residual

/-- [glaze_lasting::setup::rows::test]: loop body 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.test_loop0.body
  (pairs1 : pairs.Pairs) (step : Std.U8) (digest : Array Std.U8 64#usize)
  (handed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (tagged : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (pairs.Pairs ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs1, tagged))
  | some k =>
    let i ← setup.shape.HASHED
    let i1 ← i * k
    let i2 ← k + 1#usize
    let i3 ← setup.shape.HASHED
    let i4 ← i3 * i2
    let bytes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) handed { start := i1, «end» := i4 }
    let i5 ← setup.rows.partner pairs1.place k
    let s ← lift (Array.to_slice digest)
    let o1 ← pairs.Pairs.handed pairs1 i5 step s bytes
    let b := core.option.Option.is_some o1
    ok (cont (iter1, tagged && b))

/-- [glaze_lasting::setup::rows::test]: loop 0:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.test_loop0
  (iter : core.ops.range.Range Std.Usize) (pairs1 : pairs.Pairs)
  (step : Std.U8) (digest : Array Std.U8 64#usize) (handed : Slice Std.U8)
  (tagged : Bool) :
  Result (pairs.Pairs × Bool)
  := do
  loop
    (fun (iter1, tagged1) => setup.rows.test_loop0.body pairs1 step digest
      handed iter1 tagged1)
    (iter, tagged)

/-- [glaze_lasting::setup::rows::test]: loop body 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.rows.test_loop1.body
  (pairs1 : pairs.Pairs) (digest : Array Std.U8 64#usize)
  (handed : Slice Std.U8) (verifiers : Slice columns.Verifier)
  (polynomials : Slice (alloc.vec.Vec zq.Zq))
  (keys : Slice (Array zq.Zq 31#usize)) (iter : core.ops.range.Range Std.Usize)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some k =>
    let j ← setup.rows.partner pairs1.place k
    let p ← Slice.index_usize polynomials j
    let i := alloc.vec.Vec.len p
    let i1 ← params.OPENED
    let «at» ←
      if i = i1
      then let s := alloc.vec.Vec.deref p
           code.extend s
      else let s := alloc.vec.Vec.deref p
           code.extend_row s
    let v ← Slice.index_usize verifiers k
    let a ← Slice.index_usize keys k
    let a1 ← columns.Verifier.expected v «at» a
    let due ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 1#usize
        (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
        zq.Zq.Insts.ZeroizeDefaultIsZeroes))) (Array.make 1#usize [ a1 ])
    let s ← lift (Array.to_slice digest)
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 1#usize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        due
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice (Array zq.Zq 31#usize))) a2
        ()
    let a3 ← columns.hash s j pairs1.place s1
    let i2 ← setup.shape.HASHED
    let i3 ← i2 * k
    let i4 ← setup.shape.HASHED
    let i5 ← i4 * k
    let i6 ← i5 + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) handed { start := i3, «end» := i6 }
    let i7 ← columns.differ a3 s2
    let off1 ← lift (off ||| i7)
    ok (cont (iter1, off1))

/-- [glaze_lasting::setup::rows::test]: loop 1:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.rows.test_loop1
  (iter : core.ops.range.Range Std.Usize) (pairs1 : pairs.Pairs)
  (digest : Array Std.U8 64#usize) (handed : Slice Std.U8)
  (verifiers : Slice columns.Verifier)
  (polynomials : Slice (alloc.vec.Vec zq.Zq))
  (keys : Slice (Array zq.Zq 31#usize)) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => setup.rows.test_loop1.body pairs1 digest handed
      verifiers polynomials keys iter1 off1)
    (iter, off)

/-- [glaze_lasting::setup::rows::test]:
    Source: 'glaze/lasting/src/setup/rows.rs' -/
def _root_.glaze_lasting.setup.rows.test
  (pairs1 : pairs.Pairs) (step : Std.U8) (digest : Array Std.U8 64#usize)
  (handed : Slice Std.U8) (verifiers : Slice columns.Verifier)
  (polynomials : Slice (alloc.vec.Vec zq.Zq))
  (keys : Slice (Array zq.Zq 31#usize)) :
  Result (core.result.Result Unit error.Abort)
  := do
  let i := Slice.len verifiers
  let (pairs2, tagged) ←
    setup.rows.test_loop0 { start := 0#usize, «end» := i } pairs1 step digest
      handed true
  let r ← error.check error.Abort.Tag tagged
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len verifiers
    let off ←
      setup.rows.test_loop1 { start := 0#usize, «end» := i1 } pairs2 digest
        handed verifiers polynomials keys 0#u64
    error.check error.Abort.Column (off = 0#u64)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Abort) residual

end glaze_lasting
