-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.CoreSrcArrayEquality
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.KeygenCompare
import Rust.Serac.Funs.KeygenProgram
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.SeedEngineSrcRoots
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::keygen::stand_in]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.stand_in
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← profile.Profile.encode profile1
  let s ← lift (Array.to_slice a)
  let v ← seed_engine.keys.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "serac/profile") s2

/-- [serac::keygen::seed_of]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.seed_of_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize words i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [serac::keygen::seed_of]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.seed_of_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.seed_of_loop.body words iter1 out1)
    (iter, out)

/-- [serac::keygen::seed_of]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.seed_of
  (words : Slice Std.U64) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  keygen.seed_of_loop { start := 0#usize, «end» := 4#usize } words out

/-- [serac::keygen::group]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.group
  (profile1 : profile.Profile) (names : Array (Array Std.U8 64#usize) 3#usize)
  (rho : Slice Std.U64) (t : Slice Std.U32) :
  Result (Option key.Group)
  := do
  let a ← Array.index_usize names 2#usize
  let kid ← seed_engine.name.key_name a
  let a1 := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 6#usize a1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut polys)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 t
  let a2 ← Array.index_usize names 0#usize
  let a3 ← Array.index_usize names 1#usize
  let a4 ← keygen.seed_of rho
  let s3 := as_flattened_mut_back s2
  let polys1 := to_slice_mut_back s3
  key.Group.new profile1 (Array.make 3#usize [ a2, a3, kid ]) a4 polys1

/-- [serac::keygen::unwrapped]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.unwrapped (e : Std.U64) : Result Std.I64 := do
  let i ← seed_engine.prime.P
  let i1 ← i - 4#u64
  if e < i1
  then ok (UScalar.hcast .I64 e)
  else
    let i2 ← lift (UScalar.hcast .I64 e)
    let i3 ← seed_engine.prime.P
    let i4 ← lift (UScalar.hcast .I64 i3)
    i2 - i4

/-- [serac::keygen::lifted]: loop body 1:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.lifted_loop0_loop0.body
  (e : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize e i
    let i2 ← keygen.unwrapped i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [serac::keygen::lifted]: loop 1:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.lifted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (e : Slice Std.U64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => keygen.lifted_loop0_loop0.body e iter1 out1)
    (iter, out)

/-- [serac::keygen::lifted]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.lifted_loop0.body
  (run : seed_engine.run.Run)
  (places : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (_, p) ← Slice.index_usize places k
    let e ← seed_engine.run.Run.public_wide run p
    let i := Slice.len e
    let out1 ← keygen.lifted_loop0_loop0 { start := 0#usize, «end» := i } out e
    ok (cont (iter1, out1))

/-- [serac::keygen::lifted]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.lifted_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (places : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => keygen.lifted_loop0.body run places iter1 out1)
    (iter, out)

/-- [serac::keygen::lifted]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.lifted
  (run : seed_engine.run.Run)
  (places : Slice (seed_engine.program.Wire × seed_engine.program.Public)) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I64 profile.NONCE
  let i := Slice.len places
  keygen.lifted_loop0 { start := 0#usize, «end» := i } run places out

/-- [serac::keygen::digit]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.digit
  (i : Std.Usize) (candidate : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  let low ← keygen.program.DIGITS - keygen.program.TOP_DIGITS
  if «at» < low
  then
    let i1 ← keygen.program.TOP_DIGITS * keygen.program.CANDIDATES
    let i2 ← low * i
    let i3 ← i1 + i2
    i3 + «at»
  else
    let i1 ← keygen.program.TOP_DIGITS * candidate
    let i2 ← i1 + «at»
    i2 - low

/-- [serac::keygen::ends]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.ends
  (d : Std.U64) (y : Std.I64) : Result (Array Std.U64 3#usize) := do
  let i ← d + 1#u64
  let i1 ← lift (IScalar.hcast .U64 y)
  let i2 ← seed_engine.prime.sub d i1
  let i3 ← lift (IScalar.hcast .U64 y)
  let i4 ← lift (UScalar.cast_fromBool .U64 (d < i3))
  ok (Array.make 3#usize [ i, i2, i4 ])

/-- [serac::keygen::runs_p]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.runs_p_loop.body
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) (iter : core.ops.range.Range Std.Usize)
  (a : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (squares : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (cubes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec Std.U64)) ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, squares, cubes))
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) a
    let (w, _, _) ← Slice.index_usize runs k
    let s ← seed_engine.run.Run.wide run w
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) squares
    let (_, w1, _) ← Slice.index_usize runs k
    let s1 ← seed_engine.run.Run.wide run w1
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v2 s1
    let (_, _, p) ← Slice.index_usize runs k
    let s2 ← seed_engine.run.Run.public_wide run p
    let cubes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 cubes s2
    let squares1 := deref_mut_back1 v3
    let a1 := deref_mut_back v1
    ok (cont (iter1, a1, squares1, cubes1))

/-- [serac::keygen::runs_p]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.runs_p_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) (a : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (squares : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (cubes : alloc.vec.Vec Std.U64) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, a1, squares1, cubes1) => keygen.runs_p_loop.body run runs
      iter1 a1 squares1 cubes1)
    (iter, a, squares, cubes)

/-- [serac::keygen::runs_p]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.runs_p
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64))
  := do
  let i ← 2#usize * profile.NONCE
  let room ← i + seed_engine.roots.SPARES
  let v := alloc.vec.Vec.with_capacity Std.U64 room
  let a ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := alloc.vec.Vec.with_capacity Std.U64 room
  let squares ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let i1 := Slice.len runs
  keygen.runs_p_loop { start := 0#usize, «end» := i1 } run runs a squares
    (alloc.vec.Vec.new Std.U64)

/-- [serac::keygen::runs_q]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.runs_q_loop.body
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) (iter : core.ops.range.Range Std.Usize)
  (a : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (squares : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (cubes : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32)) ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, squares, cubes))
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) a
    let (w, _, _) ← Slice.index_usize runs k
    let s ← seed_engine.run.Run.residues run w
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) squares
    let (_, w1, _) ← Slice.index_usize runs k
    let s1 ← seed_engine.run.Run.residues run w1
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s1
    let (_, _, p) ← Slice.index_usize runs k
    let s2 ← seed_engine.run.Run.public_residues run p
    let cubes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 cubes s2
    let squares1 := deref_mut_back1 v3
    let a1 := deref_mut_back v1
    ok (cont (iter1, a1, squares1, cubes1))

/-- [serac::keygen::runs_q]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.runs_q_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) (a : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (squares : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (cubes : alloc.vec.Vec Std.U32) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, a1, squares1, cubes1) => keygen.runs_q_loop.body run runs
      iter1 a1 squares1 cubes1)
    (iter, a, squares, cubes)

/-- [serac::keygen::runs_q]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.runs_q
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32))
  := do
  let i ← 2#usize * profile.CORE
  let room ← i + seed_engine.roots.SPARES
  let v := alloc.vec.Vec.with_capacity Std.U32 room
  let a ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := alloc.vec.Vec.with_capacity Std.U32 room
  let squares ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let i1 := Slice.len runs
  keygen.runs_q_loop { start := 0#usize, «end» := i1 } run runs a squares
    (alloc.vec.Vec.new Std.U32)

/-- [serac::keygen::added]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.added_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize a i1
    let i3 ← «at» + i
    let i4 ← Slice.index_usize b i3
    let i5 ← seed_engine.prime.add i2 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [serac::keygen::added]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.added_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) («at» : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => keygen.added_loop.body a b «at» iter1 out1)
    (iter, out)

/-- [serac::keygen::added]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.added
  (a : Slice Std.U64) (b : Slice Std.U64) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  keygen.added_loop { start := 0#usize, «end» := count } a b «at» out

/-- [serac::keygen::factor]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.factor_loop.body
  (s2 : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a := Array.repeat 256#usize 0#u32
    let a1 := Array.repeat 5#usize a
    let s ← lift (Array.to_slice a1)
    let f ← nunatak_cores.key.slot s s2 i
    let i1 ← mldsa.ring.Q - 16#u32
    let f1 ← seed_engine.fq.F.scale f i1
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [serac::keygen::factor]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.factor_loop
  (iter : core.ops.range.Range Std.Usize)
  (s2 : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec seed_engine.fq.F)
  :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => keygen.factor_loop.body s2 iter1 out1)
    (iter, out)

/-- [serac::keygen::factor]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.factor
  (s2 : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let out :=
    alloc.vec.Vec.with_capacity seed_engine.fq.F nunatak_cores.key.SLOTS
  keygen.factor_loop { start := 0#usize, «end» := nunatak_cores.key.SLOTS } s2
    out

/-- [serac::keygen::picked]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.picked_loop.body
  (under : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize under i
    if i1 = 1#u64
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [serac::keygen::picked]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.picked_loop
  (iter : core.ops.range.Range Std.Usize) (under : Slice Std.U64)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => keygen.picked_loop.body under iter1 out1)
    (iter, out)

/-- [serac::keygen::picked]:
    Source: 'serac/src/keygen.rs' -/
@[reducible]
def _root_.serac.keygen.picked
  (under : Slice Std.U64) : Result (alloc.vec.Vec Std.Usize) := do
  keygen.picked_loop { start := 0#usize, «end» := keygen.program.CANDIDATES }
    under (alloc.vec.Vec.new Std.Usize)

/-- [serac::keygen::masked]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.masked_loop.body
  (bits : Slice Std.U64) (i : Std.Usize) (candidate : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (digits : Slice Std.U64)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.U64) (Std.U64 × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, digits))
  | some «at» =>
    let i1 ← keygen.digit i candidate «at»
    let bit ← Slice.index_usize bits i1
    let i2 ← 2#usize * i
    let i3 ← i2 * keygen.program.DIGITS
    let i4 ← i3 + «at»
    let digits1 ← Slice.update digits i4 bit
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let i7 ← i6 * keygen.program.DIGITS
    let i8 ← i7 + «at»
    let s ← Slice.update digits1 i8 bit
    let i9 ← 1#u64 <<< «at»
    let i10 ← seed_engine.prime.mul bit i9
    let sum1 ← seed_engine.prime.add sum i10
    ok (cont (iter1, s, sum1))

/-- [serac::keygen::masked]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.masked_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U64)
  (i : Std.Usize) (candidate : Std.Usize) (digits : Slice Std.U64)
  (sum : Std.U64) :
  Result (Std.U64 × (Slice Std.U64))
  := do
  loop
    (fun (iter1, digits1, sum1) => keygen.masked_loop.body bits i candidate
      iter1 digits1 sum1)
    (iter, digits, sum)

/-- [serac::keygen::masked]:
    Source: 'serac/src/keygen.rs' -/
@[reducible]
def _root_.serac.keygen.masked
  (bits : Slice Std.U64) (i : Std.Usize) (candidate : Std.Usize)
  (digits : Slice Std.U64) (sum : Std.U64) :
  Result (Std.U64 × (Slice Std.U64))
  := do
  keygen.masked_loop { start := 0#usize, «end» := keygen.program.DIGITS } bits
    i candidate digits sum

/-- [serac::keygen::inside]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.inside_loop.body
  (l : keygen.program.Layout) (below : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i =>
    let (_, p) := l.sums
    let s ← seed_engine.run.Run.public_wide run p
    let i1 ← Slice.index_usize s i
    let i2 ← Array.index_usize key.CAPS i
    let a ← keygen.ends i1 i2
    let wraps ← Array.index_usize a 2#usize
    let w ← Array.index_usize l.inside i
    let i3 ← 2#usize * i
    let i4 ← Slice.index_usize below i3
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let i7 ← Slice.index_usize below i6
    let i8 ← seed_engine.prime.sub i4 i7
    let i9 ← seed_engine.prime.add i8 wraps
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i9 ] : Array Std.U64
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let run1 ← seed_engine.run.Run.give_primes run w ret
    ok (cont (iter1, run1))

/-- [serac::keygen::inside]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.inside_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (l : keygen.program.Layout) (below : Slice Std.U64) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => keygen.inside_loop.body l below iter1 run1)
    (iter, run)

/-- [serac::keygen::inside]:
    Source: 'serac/src/keygen.rs' -/
@[reducible]
def _root_.serac.keygen.inside
  (run : seed_engine.run.Run) (l : keygen.program.Layout)
  (below : Slice Std.U64) :
  Result seed_engine.run.Run
  := do
  keygen.inside_loop { start := 0#usize, «end» := 2#usize } run l below

/-- [serac::keygen::in_runs]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.in_runs_loop.body
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (run : seed_engine.run.Run) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    Std.Usize) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some k =>
    let p ← seed_engine.run.Run.impl.plan run
    let (w, _) ← Slice.index_usize runs k
    let count ← seed_engine.program.Plan.count p w
    let (w1, _) ← Slice.index_usize runs k
    let i ← «at» + count
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := «at», «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let run1 ← seed_engine.run.Run.give_residues run w1 v
    let at1 ← «at» + count
    ok (cont (iter1, run1, at1))

/-- [serac::keygen::in_runs]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.in_runs_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (values : Slice Std.U32) («at» : Std.Usize) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, at1) => keygen.in_runs_loop.body runs values iter1 run1
      at1)
    (iter, run, «at»)

/-- [serac::keygen::in_runs]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.in_runs
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (values : Slice Std.U32) :
  Result seed_engine.run.Run
  := do
  let i := Slice.len runs
  keygen.in_runs_loop { start := 0#usize, «end» := i } run runs values 0#usize

/-- [serac::keygen::replies]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.replies_loop.body
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (_, p) ← Slice.index_usize runs k
    let s ← seed_engine.run.Run.public_residues run p
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [serac::keygen::replies]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.replies_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.replies_loop.body run runs iter1 out1)
    (iter, out)

/-- [serac::keygen::replies]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.replies
  (run : seed_engine.run.Run)
  (runs : Slice (seed_engine.program.Wire × seed_engine.program.Public)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 profile.CORE
  let i := Slice.len runs
  keygen.replies_loop { start := 0#usize, «end» := i } run runs out

/-- [serac::keygen::moved]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.moved_loop.body
  (e : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let value ←
      if i < profile.NONCE
      then do
           let i1 ← Slice.index_usize e i
           ok (IScalar.hcast .U64 i1)
      else ok 0#u64
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← lift (core.num.U64.wrapping_sub value i1)
    let i3 ← seed_engine.gr.mask 17#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let i4 ← lift (i2 &&& i3)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [serac::keygen::moved]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.moved_loop
  (iter : core.ops.range.Range Std.Usize) (e : Slice Std.I64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => keygen.moved_loop.body e iter1 out1)
    (iter, out)

/-- [serac::keygen::moved]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.moved
  (e : Slice Std.I64) (r : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 r
  let i := alloc.vec.Vec.len out
  keygen.moved_loop { start := 0#usize, «end» := i } e out

/-- [serac::keygen::rings]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.rings_loop.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec seed_engine.program.Wire)
  (e : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 := alloc.vec.Vec.deref e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v s
    let s2 ← seed_engine.run.Run.wide run w
    let v1 ← keygen.moved s1 s2
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [serac::keygen::rings]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.rings_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Wire) (e : alloc.vec.Vec Std.I64)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => keygen.rings_loop.body run v e iter1 out1)
    (iter, out)

/-- [serac::keygen::rings]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.rings
  (run : seed_engine.run.Run) (l : keygen.program.Layout) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let s := alloc.vec.Vec.deref l.moves
  let e ← keygen.lifted run s
  let (_, _, v) := l.mask
  let i := alloc.vec.Vec.len v
  keygen.rings_loop { start := 0#usize, «end» := i } run v e (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U64))

/-- [serac::keygen::own_tag]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.own_tag
  (run : seed_engine.run.Run) (l : keygen.program.Layout) (me : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K))
  := do
  let i := alloc.vec.Vec.len l.tags
  if me < i
  then
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) l.tags me
    let s ← seed_engine.run.Run.known_f run w
    let v ← alloc.slice.Slice.to_vec seed_engine.fq.F.Insts.CoreCloneClone s
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) l.tags me
    let s1 ← seed_engine.run.Run.known_k run w1
    let v1 ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s1
    ok (v, v1)
  else
    ok (alloc.vec.Vec.new seed_engine.fq.F, alloc.vec.Vec.new seed_engine.k.K)

/-- [serac::keygen::all_tags]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.all_tags_loop.body
  (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (over_f : alloc.vec.Vec seed_engine.fq.F)
  (over_k : alloc.vec.Vec seed_engine.k.K)
  (sigmas : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K) × (alloc.vec.Vec
    seed_engine.fq.F)) ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (over_f, over_k, sigmas))
  | some v2 =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) v v2
    let s ← seed_engine.run.Run.f run w
    let over_f1 ←
      alloc.vec.Vec.extend_from_slice seed_engine.fq.F.Insts.CoreCloneClone
        over_f s
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) v v2
    let s1 ← seed_engine.run.Run.k run w1
    let over_k1 ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
        over_k s1
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v1 v2
    let s2 ← seed_engine.run.Run.f run w2
    let sigmas1 ←
      alloc.vec.Vec.extend_from_slice seed_engine.fq.F.Insts.CoreCloneClone
        sigmas s2
    ok (cont (iter1, over_f1, over_k1, sigmas1))

/-- [serac::keygen::all_tags]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.all_tags_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (over_f : alloc.vec.Vec seed_engine.fq.F)
  (over_k : alloc.vec.Vec seed_engine.k.K)
  (sigmas : alloc.vec.Vec seed_engine.fq.F) :
  Result ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K) ×
    (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, over_f1, over_k1, sigmas1) => keygen.all_tags_loop.body run v
      v1 iter1 over_f1 over_k1 sigmas1)
    (iter, over_f, over_k, sigmas)

/-- [serac::keygen::all_tags]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.all_tags
  (run : seed_engine.run.Run) (l : keygen.program.Layout) :
  Result (((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K))
    × (alloc.vec.Vec seed_engine.fq.F))
  := do
  let n := alloc.vec.Vec.len l.tags
  let i ← n * nunatak_cores.key.SLOTS
  let over_f := alloc.vec.Vec.with_capacity seed_engine.fq.F i
  let i1 ← n * key.WORDS
  let over_k := alloc.vec.Vec.with_capacity seed_engine.k.K i1
  let i2 ← n * nunatak_cores.key.SLOTS
  let sigmas := alloc.vec.Vec.with_capacity seed_engine.fq.F i2
  let (over_f1, over_k1, sigmas1) ←
    keygen.all_tags_loop { start := 0#usize, «end» := n } run l.tags 
      l.sigmas over_f over_k sigmas
  ok ((over_f1, over_k1), sigmas1)

/-- [serac::keygen::{impl core::ops::drop::Drop for serac::keygen::Keygen}::drop]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.Insts.CoreOpsDropDrop.drop
  (self : keygen.Keygen) : Result keygen.Keygen := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.fresh
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s2
  ok { self with keys := a, fresh := a1, s1 := v, s2 := v1 }

/-- Trait implementation: [serac::keygen::{impl core::ops::drop::Drop for serac::keygen::Keygen}]
    Source: 'serac/src/keygen.rs' -/
@[reducible]
def _root_.serac.keygen.Keygen.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Keygen := {
  drop := keygen.Keygen.Insts.CoreOpsDropDrop.drop
}

/-- [serac::keygen::{serac::keygen::Keygen}::new]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.new
  (profile1 : profile.Profile)
  (t : (seed_engine.keys.Keys × (Option (Slice Std.U8)) × (Slice (alloc.vec.Vec
  Std.U8)))) (salt : Array Std.U8 64#usize) (own : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (keys, dealer1, kems) := t
  let b ← nunatak_cores.key.recorded keys dealer1 kems
  let b1 ← seed_engine.sealed.Keys.sealed keys
  let s ← seed_engine.keys.Keys.family keys
  let b2 ← core.slice.Slice.is_empty s
  if ((¬ b) || b1) || (¬ b2)
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let r ← keygen.program.Layout.new profile1 keys.terms
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (layout, plan) := val
      let a ← keygen.stand_in profile1 keys.terms
      let salt1 ← seed_engine.name.Salt.draw keys a salt
      let a1 ← seed_engine.name.Salt.impl.bytes salt1
      let s1 ← lift (Array.to_slice a1)
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      if profile1.sealed
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let z ← seed_engine.keys.Keys.digest keys
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let z1 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U64)
        let n ← keygen.compare.Nodes.Insts.CoreDefaultDefault.default
        let a3 := Array.repeat 256#usize 0#u32
        let v ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a3 5#usize
        let a4 := Array.repeat 256#usize 0#u32
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a4 6#usize
        ok (core.result.Result.Ok
          ({
             profile := profile1,
             me := keys.me,
             setup := keys.name,
             keys := a2,
             layout,
             waiting := (some (salt1, plan)),
             run := none,
             fresh := own,
             bits := z1,
             nodes := n,
             s1 := v,
             s2 := v1,
             without := 0#u64,
             shut := false
           }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual

/-- [serac::keygen::{serac::keygen::Keygen}::sealed]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.sealed
  (profile1 : profile.Profile)
  (p : (seed_engine.keys.Keys × (Slice (alloc.vec.Vec Std.U8))))
  (bytes : Array Std.U8 64#usize) :
  Result ((core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × seed_engine.keys.Keys)
  := do
  let (keys, kems) := p
  let b ← nunatak_cores.key.recorded keys none kems
  let s ← seed_engine.keys.Keys.family keys
  let b1 ← core.slice.Slice.is_empty s
  if ((¬ b) || (¬ profile1.sealed)) || (¬ b1)
  then ok (core.result.Result.Err seed_engine.Abort.Order, keys)
  else
    let r ← keygen.program.Layout.new profile1 keys.terms
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let kid ← keygen.stand_in profile1 keys.terms
      let (layout, plan) := val
      let (r1, keys1) ← seed_engine.name.Salt.sealed keys kid kid bytes
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← seed_engine.name.Salt.impl.bytes val1
        let s1 ← lift (Array.to_slice a)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let z ← seed_engine.keys.Keys.digest keys1
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let a2 := Array.repeat 32#usize 0#u8
        let z1 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U64)
        let n ← keygen.compare.Nodes.Insts.CoreDefaultDefault.default
        let a3 := Array.repeat 256#usize 0#u32
        let v ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a3 5#usize
        let a4 := Array.repeat 256#usize 0#u32
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a4 6#usize
        ok (core.result.Result.Ok
          ({
             profile := profile1,
             me := keys1.me,
             setup := keys1.name,
             keys := a1,
             layout,
             waiting := (some (val1, plan)),
             run := none,
             fresh := a2,
             bits := z1,
             nodes := n,
             s1 := v,
             s2 := v1,
             without := 0#u64,
             shut := true
           }, out), keys1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r2, keys1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, keys)

/-- [serac::keygen::{serac::keygen::Keygen}::public_key]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Keygen.public_key_loop.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize t i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let a2 ← mldsa.ring.add_assign a a1
    let t1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize t1 i
    let a4 ← mldsa.ring.intt a3
    let a5 := index_mut_back1 a4
    ok (cont (iter1, a5))

/-- [serac::keygen::{serac::keygen::Keygen}::public_key]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Keygen.public_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => keygen.Keygen.public_key_loop.body v iter1 t1)
    (iter, t)

/-- [serac::keygen::{serac::keygen::Keygen}::public_key]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.public_key
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let s ← seed_engine.run.Run.public_bits run self.layout.rho
  let a ← keygen.seed_of s
  let (a1, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 a
  if whole
  then
    let a2 := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a2
    let s1 := alloc.vec.Vec.deref self.s1
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut t)
    let s3 ← mldsa.ring.Matrix.times_ntt a1 s1 s2
    let t1 := to_slice_mut_back s3
    let t2 ←
      keygen.Keygen.public_key_loop { start := 0#usize, «end» := 6#usize }
        self.s2 t1
    let s4 := alloc.vec.Vec.deref self.layout.t
    let s5 ← lift (Array.to_slice t2)
    let s6 ← core.slice.SliceArray.as_flattened s5
    let run1 ← keygen.in_runs run s4 s6
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) t2
    ok (core.result.Result.Ok (), run1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, run)

/-- [serac::keygen::{serac::keygen::Keygen}::key_test]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.key_test
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let s ← seed_engine.run.Run.public_wide run self.layout.passes
  let i ← Slice.index_usize s 0#usize
  if i = 1#u64
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [serac::keygen::{serac::keygen::Keygen}::compare_masks]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Keygen.compare_masks_loop.body
  (d : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (bounds : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bounds)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← 2#usize * i
    let i3 ← i2 + 2#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) bounds
        { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize d i
    let i5 ← Array.index_usize key.CAPS i
    let a ← keygen.ends i4 i5
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) a
        { «end» := 2#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let bounds1 := index_mut_back s2
    ok (cont (iter1, bounds1))

/-- [serac::keygen::{serac::keygen::Keygen}::compare_masks]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Keygen.compare_masks_loop
  (iter : core.ops.range.Range Std.Usize) (d : Slice Std.U64)
  (bounds : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, bounds1) => keygen.Keygen.compare_masks_loop.body d iter1
      bounds1)
    (iter, bounds)

/-- [serac::keygen::{serac::keygen::Keygen}::compare_masks]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.compare_masks
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result keygen.Keygen
  := do
  let (_, p) := self.layout.sums
  let d ← seed_engine.run.Run.public_wide run p
  let bounds := Array.repeat 4#usize 0#u64
  let bounds1 ←
    keygen.Keygen.compare_masks_loop { start := 0#usize, «end» := 2#usize } d
      bounds
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.bits
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice bounds1)
  let n ← keygen.compare.Nodes.leaves s s1
  let z ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.bits
  ok { self with bits := z, nodes := n }

/-- [serac::keygen::{serac::keygen::Keygen}::masks]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.masks
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let (_, p) := self.layout.under
  let s ← seed_engine.run.Run.public_wide run p
  let tops ← keygen.picked s
  let i := alloc.vec.Vec.len tops
  if i < 2#usize
  then ok (core.result.Result.Err seed_engine.Abort.Test, self, run)
  else
    let i1 ← 4#usize * keygen.program.DIGITS
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    let digits ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.bits
    let s1 := alloc.vec.Vec.deref v1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        tops 0#usize
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) digits
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 ← seed_engine.run.Run.wide run self.layout.gamma
    let i3 ← Slice.index_usize s3 0#usize
    let (first, s4) ← keygen.masked s1 0#usize i2 s2 i3
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.bits
    let s5 := alloc.vec.Vec.deref v3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        tops 1#usize
    let v4 := deref_mut_back1 s4
    let digits1 := deref_mut_back v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) digits1
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let (_, w) := self.layout.squares
    let s7 ← seed_engine.run.Run.wide run w
    let i5 ← Slice.index_usize s7 0#usize
    let (second, s8) ← keygen.masked s5 1#usize i4 s6 i5
    let (w1, _) := self.layout.sums
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ first, second ] : Array
        Std.U64 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let run1 ← seed_engine.run.Run.give_primes run w1 ret
    let v6 := deref_mut_back3 s8
    let digits2 := deref_mut_back2 v6
    ok (core.result.Result.Ok (), { self with bits := digits2 }, run1)

/-- [serac::keygen::{serac::keygen::Keygen}::other_forms]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Keygen.other_forms_loop.body
  (t : (seed_engine.program.Wire × seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (run : seed_engine.run.Run)
  (e : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) ((seed_engine.program.Wire × seed_engine.program.Wire
    × (alloc.vec.Vec seed_engine.program.Wire)) × (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, v))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) e i
    let i2 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
    let i3 ← core.num.I64.rem_euclid i1 i2
    let i4 ← lift (IScalar.hcast .U32 i3)
    let (_, w, _) := t
    let s ← seed_engine.run.Run.residues run w
    let i5 ← Slice.index_usize s i
    let i6 ← mldsa.ring.sub i4 i5
    let i7 ← i / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v i7
    let i8 ← i % 256#usize
    let a1 ← Array.update a i8 i6
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [serac::keygen::{serac::keygen::Keygen}::other_forms]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Keygen.other_forms_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : (seed_engine.program.Wire × seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (run : seed_engine.run.Run) (e : alloc.vec.Vec Std.I64) :
  Result ((seed_engine.program.Wire × seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire)) × (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, v1) => keygen.Keygen.other_forms_loop.body t run e iter1 v1)
    (iter, v)

/-- [serac::keygen::{serac::keygen::Keygen}::other_forms]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.other_forms
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result (keygen.Keygen × seed_engine.run.Run)
  := do
  let rest ← alloc.vec.from_elem core.clone.CloneU64 0#u64 256#usize
  let s := alloc.vec.Vec.deref self.layout.moves
  let e ← keygen.lifted run s
  let (t, v) ←
    keygen.Keygen.other_forms_loop { start := 0#usize, «end» := profile.NONCE }
      self.layout.mask self.s1 run e
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ← mldsa.ring.vector_ntt s1 5#usize
  let i ← deposits.GAMMA - 1#usize
  let (s3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) rest { «end» := i }
  let s4 ← seed_engine.run.Run.wide run self.layout.gamma
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s4
      { start := 1#usize }
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s5
  let (w, _) := self.layout.squares
  let rest1 := index_mut_back s6
  let run1 ← seed_engine.run.Run.give_primes run w rest1
  let v1 := deref_mut_back s2
  ok ({ self with layout := { self.layout with mask := t }, s1 := v1 }, run1)

/-- [serac::keygen::{serac::keygen::Keygen}::second_part]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Keygen.second_part_loop.body
  (trits : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) trits
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) trits
    let i2 ← profile.CORE + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i2
    let i4 ← mldsa.ring.mul 3#u32 i3
    let i5 ← mldsa.ring.add i1 i4
    let i6 ← i / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v i6
    let i7 ← i % 256#usize
    let a1 ← Array.update a i7 i5
    let v3 := index_mut_back a1
    ok (cont (iter1, v3))

/-- [serac::keygen::{serac::keygen::Keygen}::second_part]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Keygen.second_part_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (trits : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => keygen.Keygen.second_part_loop.body trits iter1 v1)
    (iter, v)

/-- [serac::keygen::{serac::keygen::Keygen}::second_part]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.second_part
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let s := alloc.vec.Vec.deref self.layout.trits_q
  let (a, squares, cubes) ← keygen.runs_q run s
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) a
  let s1 := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) squares
  let s2 := alloc.vec.Vec.deref v1
  let s3 := alloc.vec.Vec.deref cubes
  let i ← 2#usize * profile.CORE
  let r ← seed_engine.roots.trits s1 s2 s3 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v2 ←
      keygen.Keygen.second_part_loop
        { start := 0#usize, «end» := profile.CORE } self.s2 val
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let s5 ← mldsa.ring.vector_ntt s4 6#usize
    match self.layout.factor with
    | none =>
      let v3 := deref_mut_back s5
      ok (core.result.Result.Ok (), { self with s2 := v3 }, run)
    | some wire =>
      let v3 := deref_mut_back s5
      let s6 := alloc.vec.Vec.deref v3
      let v4 ← keygen.factor s6
      let run1 ← seed_engine.run.Run.give_f run wire v4
      ok (core.result.Result.Ok (), { self with s2 := v3 }, run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, run)

/-- [serac::keygen::{serac::keygen::Keygen}::first_part]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Keygen.first_part_loop0.body
  (trits : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) trits
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) trits
    let i2 ← profile.NONCE + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i2
    let i4 ← seed_engine.prime.mul 3#u64 i3
    let i5 ← seed_engine.prime.add i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) s
        i
    let s1 := index_mut_back i5
    ok (cont (iter1, s1))

/-- [serac::keygen::{serac::keygen::Keygen}::first_part]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Keygen.first_part_loop0
  (iter : core.ops.range.Range Std.Usize)
  (trits : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (s : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, s1) => keygen.Keygen.first_part_loop0.body trits iter1 s1)
    (iter, s)

/-- [serac::keygen::{serac::keygen::Keygen}::first_part]: loop body 1:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Keygen.first_part_loop1.body
  (t : (seed_engine.program.Wire × seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire)))
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (w : seed_engine.program.Wire) (iter : core.ops.range.Range Std.Usize)
  (run : seed_engine.run.Run) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    Std.Usize) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some k =>
    let s ← seed_engine.run.Run.wide run w
    let (w1, _, _) := t
    let s1 ← seed_engine.run.Run.wide run w1
    let p ← seed_engine.run.Run.impl.plan run
    let (w2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let i ← seed_engine.program.Plan.count p w2
    let sum ← keygen.added s s1 «at» i
    let i1 := alloc.vec.Vec.len sum
    let at1 ← «at» + i1
    let (w3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let run1 ← seed_engine.run.Run.give_primes run w3 sum
    ok (cont (iter1, run1, at1))

/-- [serac::keygen::{serac::keygen::Keygen}::first_part]: loop 1:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Keygen.first_part_loop1
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (t : (seed_engine.program.Wire × seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire)))
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (w : seed_engine.program.Wire) («at» : Std.Usize) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, at1) => keygen.Keygen.first_part_loop1.body t v w iter1
      run1 at1)
    (iter, run, «at»)

/-- [serac::keygen::{serac::keygen::Keygen}::first_part]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.first_part
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let s := alloc.vec.Vec.deref self.layout.trits_p
  let (a, squares, cubes) ← keygen.runs_p run s
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) a
  let s1 := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) squares
  let s2 := alloc.vec.Vec.deref v1
  let s3 := alloc.vec.Vec.deref cubes
  let i ← 2#usize * profile.NONCE
  let r ← seed_engine.roots.wide.trits s1 s2 s3 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s4 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.NONCE
    let s5 ←
      keygen.Keygen.first_part_loop0
        { start := 0#usize, «end» := profile.NONCE } val s4
    let run1 ← seed_engine.run.Run.give_primes run self.layout.s1 s5
    let i1 := alloc.vec.Vec.len self.layout.moves
    let run2 ←
      keygen.Keygen.first_part_loop1 { start := 0#usize, «end» := i1 } run1
        self.layout.mask self.layout.moves self.layout.s1 0#usize
    ok (core.result.Result.Ok (), run2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, run)

/-- [serac::keygen::{serac::keygen::Keygen}::candidates]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.candidates
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen)
  := do
  let (a, squares) := self.layout.bits
  let s ← seed_engine.run.Run.wide run a
  let s1 ← seed_engine.run.Run.public_wide run squares
  let i ← keygen.program.BITS
  let r ← seed_engine.roots.wide.bits s s1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) val
    let i1 ← keygen.program.TOP_DIGITS * keygen.program.CANDIDATES
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) v { «end» := i1 }
    let a1 := Array.repeat 12#usize keygen.program.TOP
    let s3 ← lift (Array.to_slice a1)
    let n ← keygen.compare.Nodes.leaves s2 s3
    ok (core.result.Result.Ok (), { self with bits := val, nodes := n })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [serac::keygen::{serac::keygen::Keygen}::climb]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.climb
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result (keygen.Keygen × seed_engine.run.Run)
  := do
  let i ← seed_engine.run.Run.impl.done run
  let i1 ← keygen.program.after.SUMS
  if i < i1
  then
    let t ← Array.index_usize self.layout.trees 0#usize
    let (b, n, run1) ← keygen.compare.Nodes.step self.nodes t run
    if b
    then
      let (w, _) := self.layout.under
      let s ← keygen.compare.Nodes.roots n
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
      let run2 ← seed_engine.run.Run.give_primes run1 w v
      ok ({ self with nodes := n }, run2)
    else ok ({ self with nodes := n }, run1)
  else
    let t ← Array.index_usize self.layout.trees 1#usize
    let (b, n, run1) ← keygen.compare.Nodes.step self.nodes t run
    if b
    then
      let s ← keygen.compare.Nodes.roots n
      let run2 ← keygen.inside run1 self.layout s
      ok ({ self with nodes := n }, run2)
    else ok ({ self with nodes := n }, run1)

/-- [serac::keygen::{serac::keygen::Keygen}::work]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.work
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let i ← seed_engine.run.Run.impl.done run
  match i.val with
  | 0 =>
    let w ← Array.index_usize self.layout.zeros 0#usize
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 deposits.GAMMA
    let run1 ← seed_engine.run.Run.give_primes run w v
    let w1 ← Array.index_usize self.layout.zeros 1#usize
    let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 1#usize
    let run2 ← seed_engine.run.Run.give_primes run1 w1 v1
    let (self1, run3) ← keygen.Keygen.climb self run2
    ok (core.result.Result.Ok (), self1, run3)
  | 1 =>
    let (r, self1) ← keygen.Keygen.candidates self run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (self2, run1) ← keygen.Keygen.climb self1 run
      ok (core.result.Result.Ok (), self2, run1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self1, run)
  | 2 =>
    let (r, run1) ← keygen.Keygen.first_part self run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, self1, run2) ← keygen.Keygen.second_part self run1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (self2, run3) ← keygen.Keygen.climb self1 run2
        ok (core.result.Result.Ok (), self2, run3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, self1, run2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self, run1)
  | 3 =>
    let (self1, run1) ← keygen.Keygen.other_forms self run
    let (self2, run2) ← keygen.Keygen.climb self1 run1
    ok (core.result.Result.Ok (), self2, run2)
  | 6 =>
    let (r, self1, run1) ← keygen.Keygen.masks self run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (self2, run2) ← keygen.Keygen.climb self1 run1
      ok (core.result.Result.Ok (), self2, run2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self1, run1)
  | 7 =>
    let self1 ← keygen.Keygen.compare_masks self run
    let (self2, run1) ← keygen.Keygen.climb self1 run
    ok (core.result.Result.Ok (), self2, run1)
  | 14 =>
    let r ← keygen.Keygen.key_test self run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (self1, run1) ← keygen.Keygen.climb self run
      ok (core.result.Result.Ok (), self1, run1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self, run)
  | 15 =>
    let (r, run1) ← keygen.Keygen.public_key self run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (self1, run2) ← keygen.Keygen.climb self run1
      ok (core.result.Result.Ok (), self1, run2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self, run1)
  | _ =>
    let (self1, run1) ← keygen.Keygen.climb self run
    ok (core.result.Result.Ok (), self1, run1)

/-- [serac::keygen::{serac::keygen::Keygen}::round]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.round
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys) (reply : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (o, o1) := core.option.Option.take self.run
  let r ← core.option.Option.ok_or o seed_engine.Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1) ← seed_engine.run.Run.take val keys reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, self1, val2) ← keygen.Keygen.work { self with run := o1 } val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r3, val3) ← seed_engine.run.Run.send val2 keys
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          ok (core.result.Result.Ok val4, { self1 with run := (some val3) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, { self with run := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, { self with run := o1 })

/-- [serac::keygen::{serac::keygen::Keygen}::join]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.join
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (plan : seed_engine.program.Plan)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let r ← seed_engine.name.Request.decode incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val.body
    if b
    then
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let r1 ← seed_engine.run.Run.start keys salt val s plan
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (run, out) := val1
        ok (core.result.Result.Ok out, { self with run := (some run) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [serac::keygen::{serac::keygen::Keygen}::step]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.step
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (incoming : Slice Std.U8) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let z ← seed_engine.keys.Keys.digest keys
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
  let b ← seed_engine.hash.same s s1
  if b
  then
    let (o, o1) := core.option.Option.take self.waiting
    match o with
    | none =>
      let (r, self1) ←
        keygen.Keygen.round { self with waiting := o1 } keys incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (self1, val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
    | some p =>
      let (salt, plan) := p
      let (r, self1) ←
        keygen.Keygen.join { self with waiting := o1 } keys salt plan incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (self1, val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::keygen::{serac::keygen::Keygen}::waits_for_verdict]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.waits_for_verdict (self : keygen.Keygen) : Result Bool := do
  match self.run with
  | none => ok false
  | some run => seed_engine.run.Run.waits_for_verdict run

/-- [serac::keygen::{serac::keygen::Keygen}::finish]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.finish
  (self : keygen.Keygen) (reply : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  if self.shut
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let (o, _) := core.option.Option.take self.run
    let r ← core.option.Option.ok_or o seed_engine.Abort.Order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, val1) ← seed_engine.run.Run.finish val reply
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let p ← seed_engine.run.Run.impl.plan val1
        let t ← seed_engine.program.Plan.impl.terms p
        let s ← seed_engine.run.Run.public_bits val1 self.layout.rho
        let s1 := alloc.vec.Vec.deref self.layout.t
        let v ← keygen.replies val1 s1
        let s2 := alloc.vec.Vec.deref v
        let made ←
          keygen.group self.profile
            (Array.make 3#usize [ t.holders, self.setup, val2 ]) s s2
        let r2 ← core.option.Option.ok_or made seed_engine.Abort.Test
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (tags, sigmas) ← keygen.all_tags val1 self.layout
          let a := Array.repeat 32#usize 0#u8
          let s3 := alloc.vec.Vec.deref self.s1
          let v1 ←
            alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
              core.clone.CloneU32) s3
          let s4 := alloc.vec.Vec.deref self.s2
          let v2 ←
            alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
              core.clone.CloneU32) s4
          let v3 ← keygen.rings val1 self.layout
          let s5 ← seed_engine.run.Run.wide val1 self.layout.gamma
          let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s5
          let p1 ← keygen.own_tag val1 self.layout self.me
          let a1 := Array.repeat 64#usize 0#u8
          let share ←
            key.Share.draw_own
              {
                group := val3,
                me := self.me,
                own := a,
                s1 := v1,
                s2 := v2,
                ring := v3,
                gamma := v4,
                tag := p1,
                tags,
                sigmas,
                origin := seed_engine.keys.Origin.Run,
                keys := a1
              } self.fresh
          let s6 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
          let share1 ← key.Share.bind share seed_engine.keys.Origin.Run s6
          ok (core.result.Result.Ok share1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::keygen::{serac::keygen::Keygen}::finish_sealed]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Keygen.finish_sealed
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (held : Slice (Array Std.U8 64#usize)) (reply : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let stored ← seed_engine.keys.Keys.digest keys
  if self.shut
  then
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) stored
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
    let b ← seed_engine.hash.same s s1
    if b
    then
      let r ← keygen.Keygen.finish { self with shut := false } reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b1 ←
          core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
            core.cmp.PartialEqU8) held val.group.kid
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Used)
        else
          let share ← sealed.Share.derive_own val keys
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) stored
          let s2 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
          let share1 ← key.Share.bind share seed_engine.keys.Origin.Run s2
          ok (core.result.Result.Ok share1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::keygen::{serac::keygen::Host}::new]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Host.new
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Host seed_engine.Abort)
  := do
  let r ← keygen.program.Layout.new profile1 terms
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, p) := val
    ok (core.result.Result.Ok
      { profile := profile1, terms, setup, plan := (some p), relay := none })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Host (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::keygen::{serac::keygen::Host}::round]: loop body 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.Host.round_loop.body
  (p : profile.Profile) (n : Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i1 : Std.Usize)
  (setup : Array Std.U8 64#usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (plan : seed_engine.program.Plan) (iter : core.ops.range.Range Std.Usize)
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) seed_engine.Abort) × (Option seed_engine.relay.Relay)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let kid ←
      keygen.stand_in p { n, f := i, holders := a, long := l, slots := i1 }
    let i2 ← 1#u32 <<< n
    let i3 ← i2 - 1#u32
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a1 ←
      seed_engine.name.Request.name
        {
          kid,
          setup,
          preparers := i3,
          outsiders := 0#u32,
          body := (alloc.vec.Vec.new Std.U8),
          salts
        } s
    let r ← seed_engine.relay.Relay.new plan a1
    let v ←
      seed_engine.name.Request.encode
        {
          kid,
          setup,
          preparers := i3,
          outsiders := 0#u32,
          body := (alloc.vec.Vec.new Std.U8),
          salts
        }
    let v1 ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v n
    ok (done (core.result.Result.Ok v1, some r))
  | some j =>
    let v ← Slice.index_usize messages j
    let i2 := alloc.vec.Vec.len v
    if i2 != 64#usize
    then ok (done (core.result.Result.Err seed_engine.Abort.Malformed, none))
    else
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) salts j
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let v1 ← Slice.index_usize messages j
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a2 := to_slice_mut_back s2
      let salts1 := index_mut_back a2
      ok (cont (iter1, salts1))

/-- [serac::keygen::{serac::keygen::Host}::round]: loop 0:
    Source: 'serac/src/keygen.rs' -/
@[rust_loop]
def _root_.serac.keygen.Host.round_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (n : Std.Usize)
  (i : Std.Usize) (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long)
  (i1 : Std.Usize) (setup : Array Std.U8 64#usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (plan : seed_engine.program.Plan)
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × (Option seed_engine.relay.Relay))
  := do
  loop
    (fun (iter1, salts1) => keygen.Host.round_loop.body p n i a l i1 setup
      messages plan iter1 salts1)
    (iter, salts)

/-- [serac::keygen::{serac::keygen::Host}::round]:
    Source: 'serac/src/keygen.rs' -/
def _root_.serac.keygen.Host.round
  (self : keygen.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  match self.relay with
  | none =>
    let (o, o1) := core.option.Option.take self.plan
    let r ← core.option.Option.ok_or o seed_engine.Abort.Order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a := Array.repeat 64#usize 0#u8
      let salts ←
        alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8)
          a self.terms.n
      let i := Slice.len messages
      if i != self.terms.n
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with plan := o1 })
      else
        let (r1, o2) ←
          keygen.Host.round_loop { start := 0#usize, «end» := self.terms.n }
            self.profile self.terms.n self.terms.f self.terms.holders
            self.terms.long self.terms.slots self.setup messages val salts
        ok (r1, { self with plan := o1, relay := o2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, { self with plan := o1 })
  | some relay =>
    let (r, relay1) ← seed_engine.relay.Relay.round relay messages
    ok (r, { self with relay := (some relay1) })

end serac
