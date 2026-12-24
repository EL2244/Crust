-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.SeedEngineSrcRoots
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::keygen::{impl core::ops::drop::Drop for nunatak_cores::keygen::Keygen}::drop]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.Insts.CoreOpsDropDrop.drop
  (self : keygen.Keygen) : Result keygen.Keygen := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.fresh
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.setup
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s2
  ok { self with setup := a1, fresh := a, s1 := v, s2 := v1 }

/-- [nunatak_cores::keygen::stand_in]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.stand_in
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← profile.Profile.encode profile1
  let s ← lift (Array.to_slice a)
  let v ← seed_engine.keys.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "nunatak-cores/profile") s2

/-- [nunatak_cores::keygen::PLACES]
    Source: 'nunatak-cores/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.keygen.PLACES : Std.Usize := 2816#usize

/-- [nunatak_cores::keygen::program]: loop body 1:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.program_loop0_loop0.body
  (words : alloc.vec.Vec Std.Usize) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (parts : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Wire))
    (seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, parts))
  | some s =>
    let p1 ← seed_engine.program.Program.turn_to p s
    let i ← s + 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        words i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        words s
    let i3 ← i1 - i2
    let (w, p2) ←
      seed_engine.program.Program.source p1 (seed_engine.program.Family.Known v
        0#u32) seed_engine.program.Ring.K i3
    let parts1 ← alloc.vec.Vec.push parts w
    ok (cont (iter1, p2, parts1))

/-- [nunatak_cores::keygen::program]: loop 1:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.program_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.Usize)
  (p : seed_engine.program.Program) (v : Std.Usize)
  (parts : alloc.vec.Vec seed_engine.program.Wire) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, p1, parts1) => keygen.program_loop0_loop0.body words v iter1
      p1 parts1)
    (iter, p, parts)

/-- [nunatak_cores::keygen::program]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.program_loop0.body
  (i : Std.Usize) (words : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (tags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec (seed_engine.program.Wire ×
    (alloc.vec.Vec seed_engine.program.Wire)))) (seed_engine.program.Program ×
    (alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, tags))
  | some v =>
    let (tag, p1) ←
      seed_engine.program.Program.source p (seed_engine.program.Family.Known v
        0#u32) seed_engine.program.Ring.F key.SLOTS
    let (p2, parts) ←
      keygen.program_loop0_loop0 { start := 0#usize, «end» := i } words p1 v
        (alloc.vec.Vec.new seed_engine.program.Wire)
    let tags1 ← alloc.vec.Vec.push tags (tag, parts)
    ok (cont (iter1, p2, tags1))

/-- [nunatak_cores::keygen::program]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.program_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (words : alloc.vec.Vec Std.Usize) (p : seed_engine.program.Program)
  (tags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  loop
    (fun (iter1, p1, tags1) => keygen.program_loop0.body i words iter1 p1
      tags1)
    (iter, p, tags)

/-- [nunatak_cores::keygen::program]: loop body 2:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.program_loop1.body
  (all : Std.U32)
  (tags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (scaled : seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (sigmas : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Wire))
    (seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, sigmas))
  | some v =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire)))
        tags v
    let f ← seed_engine.program.Form.product w scaled none
    let (w1, p1) ← seed_engine.program.Program.keep p f all 0#usize
    let sigmas1 ← alloc.vec.Vec.push sigmas w1
    ok (cont (iter1, p1, sigmas1))

/-- [nunatak_cores::keygen::program]: loop 2:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.program_loop1
  (iter : core.ops.range.Range Std.Usize) (all : Std.U32)
  (p : seed_engine.program.Program)
  (tags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (sigmas : alloc.vec.Vec seed_engine.program.Wire)
  (scaled : seed_engine.program.Wire) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, p1, sigmas1) => keygen.program_loop1.body all tags scaled
      iter1 p1 sigmas1)
    (iter, p, sigmas)

/-- [nunatak_cores::keygen::program]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.program
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (core.result.Result (seed_engine.program.Plan × keygen.Layout)
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid profile1
  if b
  then
    let b1 ← profile.Profile.fits profile1 terms
    if b1
    then
      let i ← 1#u32 <<< terms.n
      let all ← i - 1#u32
      let i1 ← terms.f + 1#usize
      let i2 ← 1#u32 <<< i1
      let narrow ← i2 - 1#u32
      let words ← profile.Profile.words profile1
      let (b2, narrow1) ←
        if profile1.sealed
        then ok (true, all)
        else ok (false, narrow)
      let p ←
        seed_engine.program.Program.new terms
          {
            preparers := all,
            outsiders := 0#u32,
            wide := all,
            narrow := narrow1,
            folds := (terms.slots = 1#usize)
          }
      let p1 ←
        if b2
        then seed_engine.program.sealed.Program.guard p all false
        else ok p
      let i3 ← 2#usize * keygen.PLACES
      let i4 ← i3 + seed_engine.roots.SPARES
      let (a, p2) ←
        seed_engine.program.Program.source p1 seed_engine.program.Family.All
          seed_engine.program.Ring.Residue i4
      let f ← seed_engine.program.Form.product a a none
      let (squares, p3) ← seed_engine.program.Program.keep p2 f all 0#usize
      let f1 ← seed_engine.program.Form.product a squares none
      let (cubes, p4) ← seed_engine.program.Program.open p3 f1 all 0#usize
      let tags :=
        alloc.vec.Vec.with_capacity (seed_engine.program.Wire × (alloc.vec.Vec
          seed_engine.program.Wire)) terms.n
      let sigmas :=
        alloc.vec.Vec.with_capacity seed_engine.program.Wire terms.n
      let (p5, tags1) ←
        keygen.program_loop0 { start := 0#usize, «end» := terms.n } terms.slots
          words p4 tags
      let p6 ← seed_engine.program.Program.turn_to p5 0#usize
      let (scaled, p7) ←
        seed_engine.program.Program.given p6 seed_engine.program.Ring.F
          key.SLOTS 2#usize 0#u32
      let (p8, sigmas1) ←
        keygen.program_loop1 { start := 0#usize, «end» := terms.n } all p7
          tags1 sigmas scaled
      let (bits, p9) ←
        seed_engine.program.Program.source p8 seed_engine.program.Family.All
          seed_engine.program.Ring.Bit 256#usize
      let f2 ← seed_engine.program.Form.impl.linear bits
      let (rho, p10) ← seed_engine.program.Program.open p9 f2 narrow1 2#usize
      let (side, p11) ←
        seed_engine.program.Program.given p10 seed_engine.program.Ring.Residue
          1536#usize 3#usize 0#u32
      let f3 ← seed_engine.program.Form.impl.linear side
      let (p12, p13) ← seed_engine.program.Program.open p11 f3 narrow 0#usize
      let r ← seed_engine.program.Program.finish p13
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val,
          {
            trits := (a, squares, cubes),
            tags := tags1,
            scaled,
            sigmas := sigmas1,
            rho,
            t := (side, p12)
          }))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (seed_engine.program.Plan × keygen.Layout) (core.convert.FromSame
          seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [nunatak_cores::keygen::seed_of]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.seed_of_loop.body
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

/-- [nunatak_cores::keygen::seed_of]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.seed_of_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.seed_of_loop.body words iter1 out1)
    (iter, out)

/-- [nunatak_cores::keygen::seed_of]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.seed_of
  (words : Slice Std.U64) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  keygen.seed_of_loop { start := 0#usize, «end» := 4#usize } words out

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::side]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.Keygen.side_loop.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize)
  (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × (alloc.vec.Vec Std.U32)) ((Array (Array Std.U32
    256#usize) 6#usize) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, points))
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize t i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let a2 ← mldsa.ring.add_assign a a1
    let t1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize t1 i
    let a4 ← mldsa.ring.intt a3
    let t2 := index_mut_back1 a4
    let a5 ← Array.index_usize t2 i
    let s ← lift (Array.to_slice a5)
    let points1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s
    ok (cont (iter1, t2, points1))

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::side]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.Keygen.side_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (t : Array (Array Std.U32 256#usize) 6#usize)
  (points : alloc.vec.Vec Std.U32) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, t1, points1) => keygen.Keygen.side_loop.body v iter1 t1
      points1)
    (iter, t, points)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::side]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.side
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
    let points := alloc.vec.Vec.with_capacity Std.U32 1536#usize
    let s1 := alloc.vec.Vec.deref self.s1
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut t)
    let s3 ← mldsa.ring.Matrix.times_ntt a1 s1 s2
    let t1 := to_slice_mut_back s3
    let (t2, points1) ←
      keygen.Keygen.side_loop { start := 0#usize, «end» := 6#usize } 
        self.s2 t1 points
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) t2
    let (w, _) := self.layout.t
    let run1 ← seed_engine.run.Run.give_residues run w points1
    ok (core.result.Result.Ok (), run1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, run)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::parts]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.Keygen.parts_loop.body
  (trits : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U32 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) trits
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) trits
    let i2 ← keygen.PLACES + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v3 i2
    let i4 ← mldsa.ring.mul 3#u32 i3
    let x ← mldsa.ring.add i1 i4
    if i < 1280#usize
    then
      let i5 ← i / 256#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) v i5
      let i6 ← i % 256#usize
      let a1 ← Array.update a i6 x
      let v4 := index_mut_back a1
      ok (cont (iter1, v4, v1))
    else
      let i5 ← i / 256#usize
      let i6 ← i5 - 5#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) v1 i6
      let i7 ← i % 256#usize
      let a1 ← Array.update a i7 x
      let v4 := index_mut_back a1
      ok (cont (iter1, v, v4))

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::parts]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.Keygen.parts_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (trits : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, v2, v3) => keygen.Keygen.parts_loop.body trits iter1 v2 v3)
    (iter, v, v1)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::parts]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.parts
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let (a, squares, cubes) := self.layout.trits
  let s ← seed_engine.run.Run.residues run a
  let s1 ← seed_engine.run.Run.residues run squares
  let s2 ← seed_engine.run.Run.public_residues run cubes
  let i ← 2#usize * keygen.PLACES
  let r ← seed_engine.roots.trits s s1 s2 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, v1) ←
      keygen.Keygen.parts_loop { start := 0#usize, «end» := keygen.PLACES }
        self.s1 self.s2 val
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s4 ← mldsa.ring.vector_ntt s3 5#usize
    let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s6 ← mldsa.ring.vector_ntt s5 6#usize
    let v2 := deref_mut_back s4
    let s7 := alloc.vec.Vec.deref v2
    let v3 := deref_mut_back1 s6
    let s8 := alloc.vec.Vec.deref v3
    let v4 ← key.scaled s7 s8
    let run1 ← seed_engine.run.Run.give_f run self.layout.scaled v4
    ok (core.result.Result.Ok (), { self with s1 := v2, s2 := v3 }, run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, run)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::round]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.round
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
      let i ← seed_engine.run.Run.impl.done val1
      if i = 2#usize
      then
        let (r2, self1, val2) ←
          keygen.Keygen.parts { self with run := o1 } val1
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
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r4, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r3, self1)
      else
        let i1 ← seed_engine.run.Run.impl.done val1
        if i1 = 3#usize
        then
          let (r2, val2) ← keygen.Keygen.side { self with run := o1 } val1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r3, val3) ← seed_engine.run.Run.send val2 keys
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              ok (core.result.Result.Ok val4, { self with run := (some val3) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r4, { self with run := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r3, { self with run := o1 })
        else
          let (r2, val2) ← seed_engine.run.Run.send val1 keys
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok val3, { self with run := (some val2) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r3, { self with run := o1 })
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

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::join]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.join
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

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::step]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.step
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (o, o1) := core.option.Option.take self.waiting
  let z ← seed_engine.keys.Keys.digest keys
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.setup ()
  let b ← seed_engine.hash.same s s1
  let (self1, out) ←
    if b
    then
      match o with
      | none =>
        do
        let (out1, self2) ←
          keygen.Keygen.round { self with waiting := o1 } keys incoming
        ok (self2, out1)
      | some p =>
        do
        let (salt, plan) := p
        let (out1, self2) ←
          keygen.Keygen.join { self with waiting := o1 } keys salt plan
            incoming
        ok (self2, out1)
    else
      ok ({ self with waiting := o1 }, core.result.Result.Err
        seed_engine.Abort.Order)
  let b1 ← core.result.Result.is_err out
  if b1
  then ok (out, { self1 with run := none })
  else ok (out, self1)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::waits_for_verdict]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.waits_for_verdict (self : keygen.Keygen) : Result Bool := do
  match self.run with
  | none => ok false
  | some run => seed_engine.run.Run.waits_for_verdict run

/-- [nunatak_cores::keygen::group]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.group_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (polys : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done polys)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize polys i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) t { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::keygen::group]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.group_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (polys : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, polys1) => keygen.group_loop.body t iter1 polys1)
    (iter, polys)

/-- [nunatak_cores::keygen::group]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.group
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (last : Array Std.U8 64#usize) (rho : Slice Std.U64) (t : Slice Std.U32) :
  Result (Option key.Group)
  := do
  let kid ← seed_engine.name.key_name last
  let a := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 6#usize a
  let polys1 ← keygen.group_loop { start := 0#usize, «end» := 6#usize } t polys
  let a1 ← keygen.seed_of rho
  key.Group.new profile1 terms.holders kid a1 polys1

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::finish]: loop body 1:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.Keygen.finish_loop0_loop0.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (run : seed_engine.run.Run) (v1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec seed_engine.k.K)
  (v3 : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.k.K)) ((alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v2, v3))
  | some s =>
    let (_, v4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire)))
        v v1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v4 s
    let s1 ← seed_engine.run.Run.k run w
    let v5 ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone v3
        s1
    let (_, v6) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire)))
        v v1
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v6 s
    let s2 ← seed_engine.run.Run.known_k run w1
    let v7 ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone v2
        s2
    ok (cont (iter1, v7, v5))

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::finish]: loop 1:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.Keygen.finish_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (run : seed_engine.run.Run)
  (v1 : alloc.vec.Vec seed_engine.k.K) (v2 : alloc.vec.Vec seed_engine.k.K)
  (v3 : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.k.K) × (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, v4, v5) => keygen.Keygen.finish_loop0_loop0.body v run v3
      iter1 v4 v5)
    (iter, v1, v2)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::finish]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.Keygen.finish_loop0.body
  (i : Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec seed_engine.k.K) (v3 : alloc.vec.Vec seed_engine.fq.F)
  (v4 : alloc.vec.Vec seed_engine.k.K) (v5 : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F)) ((alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v2, v3, v4, v5))
  | some v6 =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire)))
        v v6
    let s ← seed_engine.run.Run.f run w
    let v7 ←
      alloc.vec.Vec.extend_from_slice seed_engine.fq.F.Insts.CoreCloneClone v3
        s
    let (v8, v9) ←
      keygen.Keygen.finish_loop0_loop0 { start := 0#usize, «end» := i } v run
        v2 v4 v6
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v1 v6
    let s1 ← seed_engine.run.Run.f run w1
    let v10 ←
      alloc.vec.Vec.extend_from_slice seed_engine.fq.F.Insts.CoreCloneClone v5
        s1
    ok (cont (iter1, v8, v7, v9, v10))

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::finish]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.Keygen.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
  seed_engine.program.Wire))) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (run : seed_engine.run.Run) (v2 : alloc.vec.Vec seed_engine.k.K)
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) :
  Result ((alloc.vec.Vec seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F) ×
    (alloc.vec.Vec seed_engine.k.K) × (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, v6, v7, v8, v9) => keygen.Keygen.finish_loop0.body i v v1 run
      iter1 v6 v7 v8 v9)
    (iter, v2, v3, v4, v5)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::finish]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.finish
  (self : keygen.Keygen) (reply : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (o, _) := core.option.Option.take self.run
  let r ← core.option.Option.ok_or o seed_engine.Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1) ← seed_engine.run.Run.finish val reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let v ← profile.Profile.words self.profile
      let words ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          self.terms.slots
      let rho ← seed_engine.run.Run.public_bits val1 self.layout.rho
      let (_, p) := self.layout.t
      let t ← seed_engine.run.Run.public_residues val1 p
      let o1 ← keygen.group self.profile self.terms val2 rho t
      let r2 ← core.option.Option.ok_or o1 seed_engine.Abort.Test
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let s := alloc.vec.Vec.deref self.s1
        let v1 ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
            core.clone.CloneU32) s
        let s1 := alloc.vec.Vec.deref self.s2
        let v2 ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
            core.clone.CloneU32) s1
        let (w, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (seed_engine.program.Wire × (alloc.vec.Vec
            seed_engine.program.Wire))) self.layout.tags self.me
        let s2 ← seed_engine.run.Run.known_f val1 w
        let v3 ←
          alloc.slice.Slice.to_vec seed_engine.fq.F.Insts.CoreCloneClone s2
        let v4 := alloc.vec.Vec.with_capacity seed_engine.k.K words
        let i ← self.terms.n * key.SLOTS
        let v5 := alloc.vec.Vec.with_capacity seed_engine.fq.F i
        let i1 ← self.terms.n * words
        let v6 := alloc.vec.Vec.with_capacity seed_engine.k.K i1
        let i2 ← self.terms.n * key.SLOTS
        let v7 := alloc.vec.Vec.with_capacity seed_engine.fq.F i2
        let a := Array.repeat 32#usize 0#u8
        let a1 := Array.repeat 64#usize 0#u8
        let (v8, v9, v10, v11) ←
          keygen.Keygen.finish_loop0
            { start := 0#usize, «end» := self.terms.n } self.terms.slots
            self.layout.tags self.layout.sigmas val1 v4 v5 v6 v7
        let i3 ← key.vector_bytes self.profile
        let held := alloc.vec.Vec.with_capacity Std.U8 i3
        let held1 ←
          key.Share.put_vectors
            {
              group := val3,
              me := self.me,
              s1 := v1,
              s2 := v2,
              tag := v3,
              bit_tag := v8,
              tags := v9,
              bit_tags := v10,
              sigmas := v11,
              own := a,
              origin := seed_engine.keys.Origin.Run,
              setup := a1
            } held
        let s3 := alloc.vec.Vec.deref held1
        let a2 ← key.own_key self.fresh val3.kid self.me s3
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) held1
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.setup ()
        let share ←
          key.Share.bind
            {
              group := val3,
              me := self.me,
              s1 := v1,
              s2 := v2,
              tag := v3,
              bit_tag := v8,
              tags := v9,
              bit_tags := v10,
              sigmas := v11,
              own := a2,
              origin := seed_engine.keys.Origin.Run,
              setup := a1
            } seed_engine.keys.Origin.Run s4
        ok (core.result.Result.Ok share)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- Trait implementation: [nunatak_cores::keygen::{impl core::ops::drop::Drop for nunatak_cores::keygen::Keygen}]
    Source: 'nunatak-cores/src/keygen.rs' -/
@[reducible]
def _root_.nunatak_cores.keygen.Keygen.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Keygen := {
  drop := keygen.Keygen.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Keygen}::new]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Keygen.new
  (profile1 : profile.Profile)
  (t : (seed_engine.keys.Keys × (Option (Slice Std.U8)) × (Slice (alloc.vec.Vec
  Std.U8)))) (fresh : Array Std.U8 96#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (keys, dealer, kems) := t
  let b ← key.recorded keys dealer kems
  let b1 ← seed_engine.sealed.Keys.sealed keys
  let s ← seed_engine.keys.Keys.family keys
  let b2 ← core.slice.Slice.is_empty s
  if ((¬ b) || b1) || (¬ b2)
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let r ← keygen.program profile1 keys.terms
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let bytes := Array.repeat 64#usize 0#u8
      let (plan, layout1) := val
      if profile1.sealed
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
        let s2 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) fresh
            { «end» := 64#usize }
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
        let a ← keygen.stand_in profile1 keys.terms
        let bytes1 := to_slice_mut_back s3
        let salt ← seed_engine.name.Salt.draw keys a bytes1
        let a1 ← seed_engine.name.Salt.impl.bytes salt
        let s4 ← lift (Array.to_slice a1)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        let z ← seed_engine.keys.Keys.digest keys
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let a3 := Array.repeat 32#usize 0#u8
        let a4 := Array.repeat 256#usize 0#u32
        let v ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a4 5#usize
        let a5 := Array.repeat 256#usize 0#u32
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a5 6#usize
        let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut a3)
        let s6 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) fresh
            { start := 64#usize }
        let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
        let a6 := to_slice_mut_back1 s7
        ok (core.result.Result.Ok
          ({
             profile := profile1,
             terms := keys.terms,
             me := keys.me,
             setup := a2,
             layout := layout1,
             waiting := (some (salt, plan)),
             run := none,
             fresh := a6,
             s1 := v,
             s2 := v1
           }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Host}::new]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Host.new
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Host seed_engine.Abort)
  := do
  let r ← keygen.program profile1 terms
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, layout1) := val
    ok (core.result.Result.Ok
      {
        profile := profile1,
        terms,
        setup,
        layout := layout1,
        plan := (some plan),
        relay := none
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Host (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Host}::round]: loop body 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.keygen.Host.round_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (salts, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    if good && (i = 64#usize)
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) salts j
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let v1 ← Slice.index_usize messages j
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let salts1 := index_mut_back a1
      ok (cont (iter1, salts1, true))
    else ok (cont (iter1, salts, false))

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Host}::round]: loop 0:
    Source: 'nunatak-cores/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak_cores.keygen.Host.round_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, salts1, good1) => keygen.Host.round_loop.body messages iter1
      salts1 good1)
    (iter, salts, good)

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Host}::round]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Host.round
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
      let i := Slice.len messages
      if i != self.terms.n
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with plan := o1 })
      else
        let a := Array.repeat 64#usize 0#u8
        let salts ←
          alloc.vec.from_elem (core.clone.CloneArray 64#usize
            core.clone.CloneU8) a self.terms.n
        let (salts1, good) ←
          keygen.Host.round_loop { start := 0#usize, «end» := self.terms.n }
            messages salts true
        if good
        then
          let kid ← keygen.stand_in self.profile self.terms
          let i1 ← 1#u32 <<< self.terms.n
          let i2 ← i1 - 1#u32
          let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let a1 ←
            seed_engine.name.Request.name
              {
                kid,
                setup := self.setup,
                preparers := i2,
                outsiders := 0#u32,
                body := (alloc.vec.Vec.new Std.U8),
                salts := salts1
              } s
          let r1 ← seed_engine.relay.Relay.new val a1
          let v ←
            seed_engine.name.Request.encode
              {
                kid,
                setup := self.setup,
                preparers := i2,
                outsiders := 0#u32,
                body := (alloc.vec.Vec.new Std.U8),
                salts := salts1
              }
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) v self.terms.n
          ok (core.result.Result.Ok v1,
            { self with plan := o1, relay := (some r1) })
        else
          ok (core.result.Result.Err seed_engine.Abort.Malformed,
            { self with plan := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let out ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (out, { self with plan := o1 })
  | some relay =>
    let (out, relay1) ← seed_engine.relay.Relay.round relay messages
    let b ← core.result.Result.is_err out
    if b
    then ok (out, { self with relay := none })
    else ok (out, { self with relay := (some relay1) })

/-- [nunatak_cores::keygen::{nunatak_cores::keygen::Host}::group]:
    Source: 'nunatak-cores/src/keygen.rs' -/
def _root_.nunatak_cores.keygen.Host.group (self : keygen.Host) : Result (Option key.Group) := do
  match self.relay with
  | none => ok none
  | some relay =>
    let b ← seed_engine.relay.Relay.ended relay
    if b
    then
      let rho ← seed_engine.relay.Relay.public_bits relay self.layout.rho
      let (_, p) := self.layout.t
      let t ← seed_engine.relay.Relay.public_residues relay p
      let a ← seed_engine.relay.Relay.digest relay
      keygen.group self.profile self.terms a rho t
    else ok none

end nunatak_cores
