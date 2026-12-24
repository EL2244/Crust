-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Circuit
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.SeedEngineSrcRoots
import Rust.NunatakCores.Funs.Values
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::layout::of_attempts]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.of_attempts_loop0_loop0.body
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (side : Std.Usize) (i : Std.Usize) (places : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (new : Option layout.Fresh)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option layout.Fresh)
    × (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)))
    ((Option layout.Fresh) × (alloc.vec.Vec (seed_engine.program.Wire ×
    Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (new, parts))
  | some part =>
    let v ← Slice.index_usize «from» k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v part
    match o1 with
    | layout.Origin.New x =>
      match new with
      | none => ok (cont (iter1, none, parts))
      | some new1 =>
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.program.Wire) new1.kept i
        let i1 ← x * places
        let parts1 ← alloc.vec.Vec.push parts (w, i1, places)
        ok (cont (iter1, new, parts1))
    | layout.Origin.Carried x _ =>
      let v1 ← Array.index_usize a side
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) v1 i
      let i1 ← x * places
      let parts1 ← alloc.vec.Vec.push parts (w, i1, places)
      ok (cont (iter1, new, parts1))

/-- [nunatak_cores::layout::of_attempts]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.of_attempts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (side : Std.Usize) (i : Std.Usize) (new : Option layout.Fresh)
  (places : Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (k : Std.Usize) :
  Result ((Option layout.Fresh) × (alloc.vec.Vec (seed_engine.program.Wire ×
    Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, new1, parts1) => layout.of_attempts_loop0_loop0.body «from» a
      side i places k iter1 new1 parts1)
    (iter, new, parts)

/-- [nunatak_cores::layout::of_attempts]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.of_attempts_loop0.body
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (side : Std.Usize) (i : Std.Usize) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (new : Option layout.Fresh)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option layout.Fresh)
    × (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)))
    (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some k =>
    let i1 ←
      if side = 0#usize
      then ok 1#usize
      else do
           let v ← Slice.index_usize «from» k
           ok (alloc.vec.Vec.len v)
    let (new1, parts1) ←
      layout.of_attempts_loop0_loop0 { start := side, «end» := i1 } «from» a
        side i new places parts k
    ok (cont (iter1, new1, parts1))

/-- [nunatak_cores::layout::of_attempts]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.of_attempts_loop0
  (iter : core.ops.range.Range Std.Usize)
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (side : Std.Usize) (i : Std.Usize) (new : Option layout.Fresh)
  (places : Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, new1, parts1) => layout.of_attempts_loop0.body «from» a side i
      places iter1 new1 parts1)
    (iter, new, parts)

/-- [nunatak_cores::layout::of_attempts]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.of_attempts
  (c : circuit.Builder) («from» : Slice (alloc.vec.Vec layout.Origin))
  (l : layout.Slot) (side : Std.Usize) (i : Std.Usize) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let new ← if side = 0#usize
            then ok l.nonces
            else ok l.blocks
  let places ← Array.index_usize l.counts side
  let i1 := Slice.len «from»
  let parts ←
    layout.of_attempts_loop0 { start := 0#usize, «end» := i1 } «from» 
      l.carried side i new places (alloc.vec.Vec.new (seed_engine.program.Wire
      × Std.Usize × Std.Usize))
  let s := alloc.vec.Vec.deref parts
  let (w, p) ← seed_engine.program.Program.concat c.program s
  ok (w, { c with program := p })

/-- [nunatak_cores::layout::top]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.top_loop0.body
  (known : Std.Usize) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (v : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Public))
    (seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Public)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v))
  | some _ =>
    let (p1, p2) ← seed_engine.program.Program.given_public p lanes known
    let v1 ← alloc.vec.Vec.push v p1
    ok (cont (iter1, p2, v1))

/-- [nunatak_cores::layout::top]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.top_loop0
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (v : alloc.vec.Vec seed_engine.program.Public) (known : Std.Usize)
  (lanes : Std.Usize) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    seed_engine.program.Public))
  := do
  loop
    (fun (iter1, p1, v1) => layout.top_loop0.body known lanes iter1 p1 v1)
    (iter, p, v)

/-- [nunatak_cores::layout::top]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.top_loop1.body
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize)
  (a1 : Array Std.Usize 2#usize) (o : Option layout.Fresh)
  (o1 : Option layout.Fresh)
  (a2 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (o2 : Option layout.Masks)
  (o3 : Option layout.Ties) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (core1 : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (c, core1))
  | some i =>
    let (w, c1) ←
      layout.of_attempts c «from»
        {
          runs := a,
          counts := a1,
          nonces := o,
          blocks := o1,
          carried := a2,
          dithers := v,
          masks := o2,
          ties := o3,
          j := v1,
          w := v2
        } 1#usize i
    let core2 ← alloc.vec.Vec.push core1 w
    ok (cont (iter1, c1, core2))

/-- [nunatak_cores::layout::top]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.top_loop1
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize)
  (a1 : Array Std.Usize 2#usize) (o : Option layout.Fresh)
  (o1 : Option layout.Fresh)
  (a2 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (o2 : Option layout.Masks)
  (o3 : Option layout.Ties) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (core1 : alloc.vec.Vec seed_engine.program.Wire) :
  Result (circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, core2) => layout.top_loop1.body «from» a a1 o o1 a2 v o2
      o3 v1 v2 iter1 c1 core2)
    (iter, c, core1)

/-- [nunatak_cores::layout::top]: loop body 3:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.top_loop2_loop0.body
  (v : alloc.vec.Vec seed_engine.program.Wire) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (column : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.program.Wire)) (alloc.vec.Vec seed_engine.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some j =>
    let i ← 4#usize * j
    let i1 ← i + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let column1 ← alloc.vec.Vec.push column w
    ok (cont (iter1, column1))

/-- [nunatak_cores::layout::top]: loop 3:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.top_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (e : Std.Usize)
  (column : alloc.vec.Vec seed_engine.program.Wire) :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  loop
    (fun (iter1, column1) => layout.top_loop2_loop0.body v e iter1 column1)
    (iter, column)

/-- [nunatak_cores::layout::top]: loop body 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.top_loop2.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (core1 : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Wire))) (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some e =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) core1 e
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ w ] : Array
        seed_engine.program.Wire 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i9 ←
      profile.Profile.t
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let column ←
      layout.top_loop2_loop0 { start := 0#usize, «end» := i9 } v e ret
    let columns1 ← alloc.vec.Vec.push columns column
    ok (cont (iter1, columns1))

/-- [nunatak_cores::layout::top]: loop 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.top_loop2
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (core1 : alloc.vec.Vec seed_engine.program.Wire)
  (columns : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, columns1) => layout.top_loop2.body f i i1 i2 i3 i4 i5 i6 a i7
      i8 b v core1 iter1 columns1)
    (iter, columns)

/-- [nunatak_cores::layout::top]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.top
  (c : circuit.Builder) (p : profile.Profile)
  («from» : Slice (alloc.vec.Vec layout.Origin)) (l : layout.Slot)
  (known : Std.Usize) :
  Result (circuit.Builder × layout.Slot)
  := do
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) l.dithers 0#usize
  let lanes ← seed_engine.program.Program.count c.program w
  let (p1, v) ←
    layout.top_loop0 { start := 0#usize, «end» := p.middle } c.program 
      l.j known lanes
  let i ← 4#usize + p.middle
  let i1 ← p.middle / 2#usize
  let i2 ← i + i1
  let (c1, core1) ←
    layout.top_loop1 { start := 0#usize, «end» := i2 } { c with program := p1 }
      «from» l.runs l.counts l.nonces l.blocks l.carried l.dithers l.masks
      l.ties v l.w (alloc.vec.Vec.new seed_engine.program.Wire)
  let i3 ← 4#usize + p.middle
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.program.Wire) core1 { start := 4#usize, «end» := i3 }
  let i4 ← 4#usize + p.middle
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) core1 { start := i4 }
  let s2 := alloc.vec.Vec.deref v
  let (carry, c2) ←
    circuit.carry circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic c1
      s s1 s2
  let columns ←
    layout.top_loop2 { start := 0#usize, «end» := 4#usize } p.form p.n 
      p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits 
      p.masks p.slots p.approvers p.sealed l.dithers core1 (alloc.vec.Vec.new
      (alloc.vec.Vec seed_engine.program.Wire))
  let (v1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec seed_engine.program.Wire)) columns 0#usize
  let v2 ← alloc.vec.Vec.push v1 carry
  let columns1 := index_mut_back v2
  let (v3, c3) ←
    circuit.add circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic c2
      columns1
  ok (c3, { l with j := v, w := v3 })

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::weighed]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Piece.weighed_loop0.body
  (v : alloc.vec.Vec seed_engine.program.Wire) (i : Std.U32) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let i2 ← i1 + 1#usize
    if i2 < n
    then
      let i3 ← 1#u32 <<< i1
      let out1 ← alloc.vec.Vec.push out (w, i3)
      ok (cont (iter1, out1))
    else
      let i3 ← 1#u32 <<< i1
      let i4 ← i - i3
      let out1 ← alloc.vec.Vec.push out (w, i4)
      ok (cont (iter1, out1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::weighed]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Piece.weighed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (i : Std.U32)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) (n : Std.Usize) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, out1) => layout.Piece.weighed_loop0.body v i n iter1 out1)
    (iter, out)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::weighed]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Piece.weighed_loop1.body
  (v : alloc.vec.Vec seed_engine.program.Wire) (i : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let i2 ← i <<< i1
    let out1 ← alloc.vec.Vec.push out (w, i2)
    ok (cont (iter1, out1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::weighed]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Piece.weighed_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (i : Std.U32)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, out1) => layout.Piece.weighed_loop1.body v i iter1 out1)
    (iter, out)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::weighed]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Piece.weighed
  (self : layout.Piece) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  let n := alloc.vec.Vec.len self.inputs
  let out ←
    layout.Piece.weighed_loop0 { start := 0#usize, «end» := n } self.inputs
      self.odd (alloc.vec.Vec.new (seed_engine.program.Wire × Std.U32)) n
  let i := alloc.vec.Vec.len self.random
  layout.Piece.weighed_loop1 { start := 0#usize, «end» := i } self.random
    self.odd out

/-- [nunatak_cores::layout::ties]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.ties_loop0_loop0.body
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize)
  (a1 : Array Std.Usize 2#usize) (o : Option layout.Fresh)
  (o1 : Option layout.Fresh)
  (a2 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (o2 : Option layout.Masks)
  (o3 : Option layout.Ties) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (first : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))) (circuit.Builder ×
    (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (c, first))
  | some e =>
    let i ← 3#usize * j
    let i1 ← i + e
    let (w, c1) ←
      layout.of_attempts c «from»
        {
          runs := a,
          counts := a1,
          nonces := o,
          blocks := o1,
          carried := a2,
          dithers := v,
          masks := o2,
          ties := o3,
          j := v1,
          w := v2
        } 0#usize i1
    let i2 ← 1#u32 <<< e
    let first1 ← alloc.vec.Vec.push first (w, i2)
    ok (cont (iter1, c1, first1))

/-- [nunatak_cores::layout::ties]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.ties_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize)
  (a1 : Array Std.Usize 2#usize) (o : Option layout.Fresh)
  (o1 : Option layout.Fresh)
  (a2 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (o2 : Option layout.Masks)
  (o3 : Option layout.Ties) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire) (j : Std.Usize)
  (first : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (circuit.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    Std.U32)))
  := do
  loop
    (fun (iter1, c1, first1) => layout.ties_loop0_loop0.body «from» a a1 o o1
      a2 v o2 o3 v1 v2 j iter1 c1 first1)
    (iter, c, first)

/-- [nunatak_cores::layout::ties]: loop body 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.ties_loop0_loop1.body
  (v : alloc.vec.Vec seed_engine.program.Wire) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (second : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done second)
  | some e =>
    let i ← 4#usize * j
    let i1 ← i + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let i2 ← 1#u32 <<< e
    let second1 ← alloc.vec.Vec.push second (w, i2)
    ok (cont (iter1, second1))

/-- [nunatak_cores::layout::ties]: loop 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.ties_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (j : Std.Usize)
  (second : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, second1) => layout.ties_loop0_loop1.body v j iter1 second1)
    (iter, second)

/-- [nunatak_cores::layout::ties]: loop body 3:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.ties_loop0_loop2.body
  (m : alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × Std.U32)) m i
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × Std.U32)) m i
    let i2 ← 8#u32 * i1
    let first1 ← alloc.vec.Vec.push first (w, i2)
    ok (cont (iter1, first1))

/-- [nunatak_cores::layout::ties]: loop 3:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.ties_loop0_loop2
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  (m : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, first1) => layout.ties_loop0_loop2.body m iter1 first1)
    (iter, first)

/-- [nunatak_cores::layout::ties]: loop body 4:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.ties_loop0_loop3.body
  (m2 : alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (second : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done second)
  | some i =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × Std.U32)) m2 i
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × Std.U32)) m2 i
    let i2 ← 16#u32 * i1
    let second1 ← alloc.vec.Vec.push second (w, i2)
    ok (cont (iter1, second1))

/-- [nunatak_cores::layout::ties]: loop 4:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.ties_loop0_loop3
  (iter : core.ops.range.Range Std.Usize)
  (second : alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  (m2 : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, second1) => layout.ties_loop0_loop3.body m2 iter1 second1)
    (iter, second)

/-- [nunatak_cores::layout::ties]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.ties_loop0.body
  («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize)
  (a1 : Array Std.Usize 2#usize) (o : Option layout.Fresh)
  (o1 : Option layout.Fresh)
  (a2 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (o2 : Option layout.Masks)
  (o3 : Option layout.Ties) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire) (masks : layout.Masks)
  (signers : alloc.vec.Vec Std.Usize) (tie : seed_engine.program.Tie)
  (factors : seed_engine.program.Factors)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (i : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × Std.U32) (seed_engine.program.Program ×
    Std.U32))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (p, i))
  | some j =>
    let (c, first) ←
      layout.ties_loop0_loop0 { start := 0#usize, «end» := 3#usize }
        { program := p, wide := i } «from» a a1 o o1 a2 v o2 o3 v1 v2 j
        (alloc.vec.Vec.new (seed_engine.program.Wire × Std.U32))
    let second ←
      layout.ties_loop0_loop1 { start := 0#usize, «end» := 4#usize } v j
        (alloc.vec.Vec.new (seed_engine.program.Wire × Std.U32))
    let (p1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (layout.Piece
        × layout.Piece)) masks.pieces j
    let m ← layout.Piece.weighed p1
    let (_, p2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (layout.Piece
        × layout.Piece)) masks.pieces j
    let m2 ← layout.Piece.weighed p2
    let i1 := alloc.vec.Vec.len m
    let first1 ←
      layout.ties_loop0_loop2 { start := 0#usize, «end» := i1 } first m
    let i2 := alloc.vec.Vec.len m2
    let second1 ←
      layout.ties_loop0_loop3 { start := 0#usize, «end» := i2 } second m2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers j
    let s := alloc.vec.Vec.deref first1
    let p3 ← seed_engine.program.Program.numbers c.program i3 s factors
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers j
    let s1 := alloc.vec.Vec.deref second1
    let i5 ← seed_engine.fq.inverse 16#u32
    let p4 ←
      seed_engine.program.Program.numbers p3 i4 s1
        (seed_engine.program.Factors.Direct tie i5)
    ok (cont (iter1, p4, c.wide))

/-- [nunatak_cores::layout::ties]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.ties_loop0
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (i : Std.U32) («from» : Slice (alloc.vec.Vec layout.Origin))
  (a : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize)
  (a1 : Array Std.Usize 2#usize) (o : Option layout.Fresh)
  (o1 : Option layout.Fresh)
  (a2 : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (v : alloc.vec.Vec seed_engine.program.Wire) (o2 : Option layout.Masks)
  (o3 : Option layout.Ties) (v1 : alloc.vec.Vec seed_engine.program.Public)
  (v2 : alloc.vec.Vec seed_engine.program.Wire) (masks : layout.Masks)
  (signers : alloc.vec.Vec Std.Usize) (tie : seed_engine.program.Tie)
  (factors : seed_engine.program.Factors) :
  Result (seed_engine.program.Program × Std.U32)
  := do
  loop
    (fun (iter1, p1, i1) => layout.ties_loop0.body «from» a a1 o o1 a2 v o2 o3
      v1 v2 masks signers tie factors iter1 p1 i1)
    (iter, p, i)

/-- [nunatak_cores::layout::ties]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.ties
  (c : circuit.Builder) (roles : profile.Roles)
  («from» : Slice (alloc.vec.Vec layout.Origin)) (l : layout.Slot)
  (masks : layout.Masks) (round : Std.Usize) :
  Result (layout.Ties × circuit.Builder)
  := do
  let signers ← seed_engine.program.members roles.signers
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) l.dithers 0#usize
  let lanes ← seed_engine.program.Program.count c.program w
  let (side, p) ←
    seed_engine.program.Program.given c.program
      seed_engine.program.Ring.Residue lanes round 0#u32
  let (tie, p1) ← seed_engine.program.Program.tie p side
  let i := Slice.len «from»
  let i1 ← Array.index_usize l.counts 0#usize
  let i2 ← i * i1
  let (factors, p2) ← seed_engine.program.Program.factors p1 i2 0#usize
  let i3 := alloc.vec.Vec.len signers
  let (p3, i4) ←
    layout.ties_loop0 { start := 0#usize, «end» := i3 } p2 c.wide «from» 
      l.runs l.counts l.nonces l.blocks l.carried l.dithers l.masks l.ties 
      l.j l.w masks signers tie factors
  ok ({ side, tie, factors }, { program := p3, wide := i4 })

/-- [nunatak_cores::layout::above]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.above_loop.body
  (l : layout.Slot) (iter : core.ops.range.Range Std.Usize)
  (c : circuit.Builder) (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    Std.Usize) (Std.Usize × circuit.Builder × layout.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (last, c, l))
  | some e =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.w e
    let p ← seed_engine.program.Program.output c.program w
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.w e
    let i ←
      circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.ready
        { c with program := p } w1
    let i1 ← i + 1#usize
    let last1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize last i1
    ok (cont (iter1, { c with program := p }, last1))

/-- [nunatak_cores::layout::above]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.above_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (l : layout.Slot) (last : Std.Usize) :
  Result (Std.Usize × circuit.Builder × layout.Slot)
  := do
  loop
    (fun (iter1, c1, last1) => layout.above_loop.body l iter1 c1 last1)
    (iter, c, last)

/-- [nunatak_cores::layout::above]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.above
  (c : circuit.Builder) (p : profile.Profile) (roles : profile.Roles)
  («from» : Slice (alloc.vec.Vec layout.Origin)) (l : layout.Slot)
  (round : Std.Usize) (known : Std.Usize) :
  Result (Std.Usize × circuit.Builder × layout.Slot)
  := do
  let (c1, o, o1) ←
    match l.masks with
    | none => ok (c, none, none)
    | some made =>
      do
      let (t, c2) ← layout.ties c roles «from» l made round
      ok (c2, l.masks, some t)
  let (c2, l1) ← layout.top c1 p «from» { l with masks := o, ties := o1 } known
  layout.above_loop { start := 0#usize, «end» := 4#usize } c2 l1 0#usize

/-- [nunatak_cores::layout::difference]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.difference
  (c : circuit.Builder) (p : profile.Profile) (signers : Std.U32)
  (count : Std.Usize) (round : Std.Usize) :
  Result (((seed_engine.program.Place × seed_engine.program.Public) × (Option
    seed_engine.program.Public)) × circuit.Builder)
  := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Exact
  if b
  then
    let i ← count * profile.CORE
    let (p1, p2) ← seed_engine.program.Program.sum c.program signers i round
    ok ((p1, none), { c with program := p2 })
  else
    let i ← p.cell_bits - 5#usize
    let i1 ← 1#u32 <<< i
    let i2 ← profile.Profile.t p
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 / 2#u32
    let offset ← i1 + i4
    let i5 ← p.middle + 4#usize
    let i6 ← count * profile.CORE
    let ((place, reply, listed), p1) ←
      seed_engine.program.Program.cut c.program signers i6
        { group := profile.CORE, bits := p.cell_bits, kept := i5, offset }
        round
    ok (((place, reply), some listed), { c with program := p1 })

/-- [nunatak_cores::layout::joint]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.joint (l : layout.Slot) : Result Bool := do
  match l.masks with
  | none => ok false
  | some made => ok (core.option.Option.is_some made.joint)

/-- [nunatak_cores::layout::rounded]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.rounded_loop.body
  (c : circuit.Builder) (new : layout.Fresh)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) new.g e
    let i ← seed_engine.program.Program.ready_public c.program p
    let out1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize out i
    ok (cont (iter1, out1))

/-- [nunatak_cores::layout::rounded]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.rounded_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (out : Std.Usize) (new : layout.Fresh) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => layout.rounded_loop.body c new iter1 out1)
    (iter, out)

/-- [nunatak_cores::layout::rounded]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.rounded
  (c : circuit.Builder) (l : layout.Slot) : Result Std.Usize := do
  match l.nonces with
  | none => ok 0#usize
  | some new =>
    layout.rounded_loop { start := 0#usize, «end» := 3#usize } c 0#usize new

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::new]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Piece.new_loop0.body
  (owner : Std.Usize) (lanes : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (c : circuit.Builder) (random : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (c, random))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.source c.program
        (seed_engine.program.Family.Known owner 0#u32)
        seed_engine.program.Ring.Bit lanes
    let random1 ← alloc.vec.Vec.push random w
    ok (cont (iter1, { c with program := p }, random1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::new]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Piece.new_loop0
  (iter : core.ops.range.Range Std.U32) (c : circuit.Builder)
  (owner : Std.Usize) (lanes : Std.Usize)
  (random : alloc.vec.Vec seed_engine.program.Wire) :
  Result (circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, random1) => layout.Piece.new_loop0.body owner lanes iter1
      c1 random1)
    (iter, c, random)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::new]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Piece.new_loop1.body
  (owner : Std.Usize) (lanes : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (c : circuit.Builder) (inputs : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (c, inputs))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.input c.program owner
        seed_engine.program.Ring.Bit lanes 1#usize
    let inputs1 ← alloc.vec.Vec.push inputs w
    ok (cont (iter1, { c with program := p }, inputs1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::new]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Piece.new_loop1
  (iter : core.ops.range.Range Std.U32) (c : circuit.Builder)
  (owner : Std.Usize) (lanes : Std.Usize)
  (inputs : alloc.vec.Vec seed_engine.program.Wire) :
  Result (circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, inputs1) => layout.Piece.new_loop1.body owner lanes iter1
      c1 inputs1)
    (iter, c, inputs)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Piece}::new]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Piece.new
  (c : circuit.Builder) (owner : Std.Usize) (width : Std.Usize)
  (lanes : Std.Usize) :
  Result (layout.Piece × circuit.Builder)
  := do
  let a ← core.num.Usize.trailing_zeros width
  let i ← width >>> a
  let odd ← lift (UScalar.cast .U32 i)
  let (c1, random) ←
    layout.Piece.new_loop0 { start := 0#u32, «end» := a } c owner lanes
      (alloc.vec.Vec.new seed_engine.program.Wire)
  let i1 ← lift (UScalar.cast .Usize odd)
  let i2 ← core.num.Usize.next_power_of_two i1
  let i3 ← core.num.Usize.trailing_zeros i2
  let (c2, inputs) ←
    layout.Piece.new_loop1 { start := 0#u32, «end» := i3 } c1 owner lanes
      (alloc.vec.Vec.new seed_engine.program.Wire)
  ok ({ random, inputs, odd }, c2)

/-- [nunatak_cores::layout::masks]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.masks_loop0_loop0.body
  (lanes : Array Std.Usize 2#usize) (signers : alloc.vec.Vec Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (dithers : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, dithers))
  | some _ =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers j
    let i1 ← Array.index_usize lanes 1#usize
    let (w, p) ←
      seed_engine.program.Program.source c.program
        (seed_engine.program.Family.Known i 0#u32) seed_engine.program.Ring.Bit
        i1
    let dithers1 ← alloc.vec.Vec.push dithers w
    ok (cont (iter1, { c with program := p }, dithers1))

/-- [nunatak_cores::layout::masks]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.masks_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (lanes : Array Std.Usize 2#usize) (signers : alloc.vec.Vec Std.Usize)
  (dithers : alloc.vec.Vec seed_engine.program.Wire) (j : Std.Usize) :
  Result (circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, dithers1) => layout.masks_loop0_loop0.body lanes signers j
      iter1 c1 dithers1)
    (iter, c, dithers)

/-- [nunatak_cores::layout::masks]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.masks_loop0.body
  (p : profile.Profile) (lanes : Array Std.Usize 2#usize)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : circuit.Builder) (pieces : alloc.vec.Vec (layout.Piece × layout.Piece))
  (dithers : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec (layout.Piece × layout.Piece)) × (alloc.vec.Vec
    seed_engine.program.Wire)) (circuit.Builder × profile.Profile ×
    (alloc.vec.Vec (layout.Piece × layout.Piece)) × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, p, pieces, dithers))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers j
    let i1 ← Array.index_usize p.masks 0#usize
    let i2 ← Array.index_usize lanes 0#usize
    let (first, c1) ← layout.Piece.new c i i1 i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers j
    let i4 ← Array.index_usize p.masks 2#usize
    let i5 ← Array.index_usize lanes 1#usize
    let (p1, c2) ← layout.Piece.new c1 i3 i4 i5
    let pieces1 ← alloc.vec.Vec.push pieces (first, p1)
    let (c3, dithers1) ←
      layout.masks_loop0_loop0 { start := 0#usize, «end» := 4#usize } c2 lanes
        signers dithers j
    ok (cont (iter1, c3, pieces1, dithers1))

/-- [nunatak_cores::layout::masks]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.masks_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (p : profile.Profile) (lanes : Array Std.Usize 2#usize)
  (signers : alloc.vec.Vec Std.Usize)
  (pieces : alloc.vec.Vec (layout.Piece × layout.Piece))
  (dithers : alloc.vec.Vec seed_engine.program.Wire) :
  Result (circuit.Builder × profile.Profile × (alloc.vec.Vec (layout.Piece ×
    layout.Piece)) × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, pieces1, dithers1) => layout.masks_loop0.body p lanes
      signers iter1 c1 pieces1 dithers1)
    (iter, c, pieces, dithers)

/-- [nunatak_cores::layout::masks]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.masks
  (c : circuit.Builder) (p : profile.Profile) (roles : profile.Roles)
  (lanes : Array Std.Usize 2#usize) :
  Result ((layout.Masks × (alloc.vec.Vec seed_engine.program.Wire)) ×
    circuit.Builder)
  := do
  let signers ← seed_engine.program.members roles.signers
  let i := alloc.vec.Vec.len signers
  let (c1, p1, pieces, dithers) ←
    layout.masks_loop0 { start := 0#usize, «end» := i } c p lanes signers
      (alloc.vec.Vec.new (layout.Piece × layout.Piece)) (alloc.vec.Vec.new
      seed_engine.program.Wire)
  let i1 ← Array.index_usize lanes 0#usize
  let i2 ← Array.index_usize lanes 1#usize
  let bits ← profile.Profile.joint_bits p1 i1 i2
  if bits > 0#usize
  then
    let (p2, a, here) ←
      if p1.slots = 1#usize
      then
        do
        let i3 ← bits + seed_engine.roots.SPARES
        let (a1, p3) ←
          seed_engine.program.Program.source c1.program
            seed_engine.program.Family.All seed_engine.program.Ring.Residue i3
        ok (p3, a1, a1)
      else
        do
        let i3 ← bits + seed_engine.roots.SPARES
        let ((a1, here1), p3) ←
          seed_engine.program.Program.paired c1.program i3
        ok (p3, a1, here1)
    let f ← seed_engine.program.Form.product here here none
    let (p3, p4) ← seed_engine.program.Program.open p2 f c1.wide 0#usize
    ok (({ pieces, joint := (some (a, p3)) }, dithers),
      { c1 with program := p4 })
  else ok (({ pieces, joint := none }, dithers), c1)

/-- [nunatak_cores::layout::given]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.given_loop0.body
  (old : Array Std.Usize 2#usize) (signers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (l : layout.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    layout.Slot) (circuit.Builder × layout.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, l))
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize l.carried 0#usize
    let i1 ← Array.index_usize old 0#usize
    let i2 ← Array.index_usize l.counts 0#usize
    let i3 ← i1 * i2
    let i4 ← i / 3#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i4
    let i6 ← 1#u32 <<< i5
    let (w, p) ←
      seed_engine.program.Program.given c.program seed_engine.program.Ring.Bit
        i3 0#usize i6
    let v1 ← alloc.vec.Vec.push v w
    let a := index_mut_back v1
    ok (cont (iter1, { c with program := p }, { l with carried := a }))

/-- [nunatak_cores::layout::given]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.given_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (l : layout.Slot) (old : Array Std.Usize 2#usize)
  (signers : alloc.vec.Vec Std.Usize) :
  Result (circuit.Builder × layout.Slot)
  := do
  loop
    (fun (iter1, c1, l1) => layout.given_loop0.body old signers iter1 c1 l1)
    (iter, c, l)

/-- [nunatak_cores::layout::given]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.given_loop1.body
  (old : Array Std.Usize 2#usize) (iter : core.ops.range.Range Std.Usize)
  (c : circuit.Builder) (l : layout.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    layout.Slot) (circuit.Builder × layout.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, l))
  | some _ =>
    let (v, index_mut_back) ← Array.index_mut_usize l.carried 1#usize
    let i ← Array.index_usize old 1#usize
    let i1 ← Array.index_usize l.counts 1#usize
    let i2 ← i * i1
    let (w, p) ←
      seed_engine.program.Program.given c.program seed_engine.program.Ring.Bit
        i2 0#usize 0#u32
    let v1 ← alloc.vec.Vec.push v w
    let a := index_mut_back v1
    ok (cont (iter1, { c with program := p }, { l with carried := a }))

/-- [nunatak_cores::layout::given]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.given_loop1
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (l : layout.Slot) (old : Array Std.Usize 2#usize) :
  Result (circuit.Builder × layout.Slot)
  := do
  loop
    (fun (iter1, c1, l1) => layout.given_loop1.body old iter1 c1 l1)
    (iter, c, l)

/-- [nunatak_cores::layout::given]: loop body 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.given_loop2.body
  (signers : alloc.vec.Vec Std.Usize) (lanes : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (v : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (circuit.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, v))
  | some i =>
    let i1 ← i / 4#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i1
    let i3 ← Array.index_usize lanes 1#usize
    let (w, p) ←
      seed_engine.program.Program.source c.program
        (seed_engine.program.Family.Known i2 0#u32)
        seed_engine.program.Ring.Bit i3
    let v1 ← alloc.vec.Vec.push v w
    ok (cont (iter1, { c with program := p }, v1))

/-- [nunatak_cores::layout::given]: loop 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.given_loop2
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (signers : alloc.vec.Vec Std.Usize) (lanes : Array Std.Usize 2#usize) :
  Result (circuit.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, v1) => layout.given_loop2.body signers lanes iter1 c1 v1)
    (iter, c, v)

/-- [nunatak_cores::layout::given]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.given
  (c : circuit.Builder) (p : profile.Profile) (roles : profile.Roles)
  (l : layout.Slot) (old : Array Std.Usize 2#usize) (count : Std.Usize) :
  Result (circuit.Builder × layout.Slot)
  := do
  let signers ← seed_engine.program.members roles.signers
  let i ← Array.index_usize old 0#usize
  let (p1, i1) ←
    if i > 0#usize
    then
      do
      let b ←
        profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Exact
      let i2 ←
        if b
        then let i3 := alloc.vec.Vec.len signers
             3#usize * i3
        else ok 0#usize
      ok (p, i2)
    else ok (p, 0#usize)
  let (c1, l1) ←
    layout.given_loop0 { start := 0#usize, «end» := i1 } c l old signers
  let i2 ← Array.index_usize old 1#usize
  let (p2, i3) ←
    if i2 > 0#usize
    then
      do
      let i4 ← 4#usize + p1.middle
      let i5 ← p1.middle / 2#usize
      let i6 ← i4 + i5
      ok (p1, i6)
    else ok (p1, 0#usize)
  let (c2, l2) ← layout.given_loop1 { start := 0#usize, «end» := i3 } c1 l1 old
  let i4 ← Array.index_usize l2.counts 0#usize
  let i5 ← count * i4
  let i6 ← count * p2.stages
  let i7 ← Array.index_usize l2.counts 1#usize
  let i8 ← i6 * i7
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p2.form profile.Form.Exact
  if b
  then
    let ((made, dithers), c3) ←
      layout.masks c2 p2 roles (Array.make 2#usize [ i5, i8 ])
    ok (c3, { l2 with dithers, masks := (some made) })
  else
    let i9 := alloc.vec.Vec.len signers
    let i10 ← 4#usize * i9
    let (c3, v) ←
      layout.given_loop2 { start := 0#usize, «end» := i10 } c2 l2.dithers
        signers (Array.make 2#usize [ i5, i8 ])
    ok (c3, { l2 with dithers := v })

/-- [nunatak_cores::layout::origins]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.origins_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (new : Array Std.Usize 2#usize)
  (old : Array Std.Usize 2#usize) (items1 : alloc.vec.Vec layout.Origin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × (Array Std.Usize 2#usize) × (alloc.vec.Vec layout.Origin))
    ((Array Std.Usize 2#usize) × (Array Std.Usize 2#usize) × (alloc.vec.Vec
    layout.Origin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (new, old, items1))
  | some part =>
    let side ← lift (UScalar.cast_fromBool .Usize (part > 0#usize))
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v1 part
    let b := core.option.Option.is_some o1
    if b
    then
      let i ← Array.index_usize old side
      let i1 ← Array.index_usize old 0#usize
      let i2 ← Array.index_usize old 1#usize
      let i3 ← i1 + i2
      let items2 ← alloc.vec.Vec.push items1 (layout.Origin.Carried i i3)
      let i4 ← Array.index_usize old side
      let i5 ← i4 + 1#usize
      let a ← Array.update old side i5
      ok (cont (iter1, new, a, items2))
    else
      let i ← Array.index_usize new side
      let items2 ← alloc.vec.Vec.push items1 (layout.Origin.New i)
      let i1 ← Array.index_usize new side
      let i2 ← i1 + 1#usize
      let a ← Array.update new side i2
      ok (cont (iter1, a, old, items2))

/-- [nunatak_cores::layout::origins]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.origins_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (new : Array Std.Usize 2#usize) (old : Array Std.Usize 2#usize)
  (k : Std.Usize) (items1 : alloc.vec.Vec layout.Origin) :
  Result ((Array Std.Usize 2#usize) × (Array Std.Usize 2#usize) ×
    (alloc.vec.Vec layout.Origin))
  := do
  loop
    (fun (iter1, new1, old1, items2) => layout.origins_loop0_loop0.body v k
      iter1 new1 old1 items2)
    (iter, new, old, items1)

/-- [nunatak_cores::layout::origins]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.origins_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (iter : core.ops.range.Range Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (new : Array Std.Usize 2#usize) (old : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec layout.Origin)) × (Array Std.Usize 2#usize) × (Array
    Std.Usize 2#usize)) ((alloc.vec.Vec (alloc.vec.Vec layout.Origin)) × (Array
    Std.Usize 2#usize) × (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («from», new, old))
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let i := alloc.vec.Vec.len v1
    let (new1, old1, items1) ←
      layout.origins_loop0_loop0 { start := 0#usize, «end» := i } v new old k
        (alloc.vec.Vec.new layout.Origin)
    let from1 ← alloc.vec.Vec.push «from» items1
    ok (cont (iter1, from1, new1, old1))

/-- [nunatak_cores::layout::origins]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.origins_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  («from» : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (new : Array Std.Usize 2#usize) (old : Array Std.Usize 2#usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec layout.Origin)) × (Array Std.Usize
    2#usize) × (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, from1, new1, old1) => layout.origins_loop0.body v iter1 from1
      new1 old1)
    (iter, «from», new, old)

/-- [nunatak_cores::layout::origins]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.origins
  (order : items.Order) :
  Result ((alloc.vec.Vec (alloc.vec.Vec layout.Origin)) × (Array Std.Usize
    2#usize) × (Array Std.Usize 2#usize))
  := do
  let new := Array.repeat 2#usize 0#usize
  let old := Array.repeat 2#usize 0#usize
  let i := alloc.vec.Vec.len order.attempts
  layout.origins_loop0 { start := 0#usize, «end» := i } order.attempts
    (alloc.vec.Vec.new (alloc.vec.Vec layout.Origin)) new old

/-- [nunatak_cores::layout::{nunatak_cores::layout::Slot}::new]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Slot.new
  (p : profile.Profile) (s : Std.Usize) : Result layout.Slot := do
  let v ← profile.Profile.runs p profile.NONCE s
  let i ← profile.Profile.block p
  let v1 ← profile.Profile.runs p i s
  let v2 ← Array.index_usize (Array.make 2#usize [ v, v1 ]) 0#usize
  let i1 ← values.count v2
  let v3 ← Array.index_usize (Array.make 2#usize [ v, v1 ]) 1#usize
  let i2 ← values.count v3
  ok
    {
      runs := (Array.make 2#usize [ v, v1 ]),
      counts := (Array.make 2#usize [ i1, i2 ]),
      nonces := none,
      blocks := none,
      carried :=
        (Array.make 2#usize [
          alloc.vec.Vec.new seed_engine.program.Wire, alloc.vec.Vec.new
          seed_engine.program.Wire
          ]),
      dithers := (alloc.vec.Vec.new seed_engine.program.Wire),
      masks := none,
      ties := none,
      j := (alloc.vec.Vec.new seed_engine.program.Public),
      w := (alloc.vec.Vec.new seed_engine.program.Wire)
    }

/-- [nunatak_cores::layout::block_kept]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.block_kept_loop.body
  (placed : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (kept : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, c))
  | some i =>
    let i1 ← 2#usize * i
    let w ← Slice.index_usize placed i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let w1 ← Slice.index_usize placed i3
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (w, w1) ] : Array
        (seed_engine.program.Wire × seed_engine.program.Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (w2, c1) ←
      circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.keep c ret none
    let kept1 ← alloc.vec.Vec.push kept w2
    ok (cont (iter1, c1, kept1))

/-- [nunatak_cores::layout::block_kept]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.block_kept_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (placed : Slice seed_engine.program.Wire)
  (kept : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  loop
    (fun (iter1, c1, kept1) => layout.block_kept_loop.body placed iter1 c1
      kept1)
    (iter, c, kept)

/-- [nunatak_cores::layout::block_kept]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.block_kept
  (c : circuit.Builder) (placed : Slice seed_engine.program.Wire)
  (middle : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.program.Wire)
      placed { start := middle }
  let kept ←
    alloc.slice.Slice.to_vec seed_engine.program.Wire.Insts.CoreCloneClone s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.program.Wire) placed { «end» := middle }
  let kept1 ←
    alloc.vec.Vec.extend_from_slice
      seed_engine.program.Wire.Insts.CoreCloneClone kept s1
  let i ← middle / 2#usize
  layout.block_kept_loop { start := 0#usize, «end» := i } c placed kept1

/-- [nunatak_cores::layout::by_place]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.by_place_loop0_loop0.body
  (lines : Slice seed_engine.program.Wire)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some r =>
    let w ← Slice.index_usize lines r
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs 0#usize
    let i1 ← x * i
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let parts1 ← alloc.vec.Vec.push parts (w, i1, i2)
    ok (cont (iter1, parts1))

/-- [nunatak_cores::layout::by_place]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.by_place_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lines : Slice seed_engine.program.Wire)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (x : Std.Usize) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, parts1) => layout.by_place_loop0_loop0.body lines runs x iter1
      parts1)
    (iter, parts)

/-- [nunatak_cores::layout::by_place]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.by_place_loop0.body
  (lines : Slice seed_engine.program.Wire)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some x =>
    let i := Slice.len lines
    let parts1 ←
      layout.by_place_loop0_loop0 { start := 0#usize, «end» := i } lines runs
        parts x
    ok (cont (iter1, parts1))

/-- [nunatak_cores::layout::by_place]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.by_place_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lines : Slice seed_engine.program.Wire)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, parts1) => layout.by_place_loop0.body lines runs iter1 parts1)
    (iter, parts)

/-- [nunatak_cores::layout::by_place]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.by_place
  (c : circuit.Builder) (lines : Slice seed_engine.program.Wire)
  (count : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let parts ←
    layout.by_place_loop0 { start := 0#usize, «end» := count } lines runs
      (alloc.vec.Vec.new (seed_engine.program.Wire × Std.Usize × Std.Usize))
  let s := alloc.vec.Vec.deref parts
  let (w, p) ← seed_engine.program.Program.concat c.program s
  ok (w, { c with program := p })

/-- [nunatak_cores::layout::nonce_kept]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.nonce_kept_loop.body
  (dithers : Slice (alloc.vec.Vec seed_engine.program.Wire))
  (count : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (kept : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, c))
  | some i =>
    let v ← Slice.index_usize dithers i
    let s := alloc.vec.Vec.deref v
    let (w, c1) ← layout.by_place c s count runs
    let kept1 ← alloc.vec.Vec.push kept w
    ok (cont (iter1, c1, kept1))

/-- [nunatak_cores::layout::nonce_kept]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.nonce_kept_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (dithers : Slice (alloc.vec.Vec seed_engine.program.Wire))
  (count : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (kept : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  loop
    (fun (iter1, c1, kept1) => layout.nonce_kept_loop.body dithers count runs
      iter1 c1 kept1)
    (iter, c, kept)

/-- [nunatak_cores::layout::nonce_kept]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.nonce_kept
  (c : circuit.Builder)
  (dithers : Slice (alloc.vec.Vec seed_engine.program.Wire))
  (count : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  let i := Slice.len dithers
  layout.nonce_kept_loop { start := 0#usize, «end» := i } c dithers count runs
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [nunatak_cores::layout::opened]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.opened_loop.body
  (p : profile.Profile) (placed : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (roles : profile.Roles) (g : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    profile.Roles × (alloc.vec.Vec seed_engine.program.Public)) ((alloc.vec.Vec
    seed_engine.program.Public) × circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, c))
  | some e =>
    let (roles1, panel) ←
      if p.slots = 1#usize
      then do
           let panel1 ← profile.Roles.narrow roles e
           ok (roles, panel1)
      else ok (roles, roles.preparers)
    let w ← Slice.index_usize placed e
    let f ← seed_engine.program.Form.impl.linear w
    let (p1, p2) ← seed_engine.program.Program.open c.program f panel 0#usize
    let g1 ← alloc.vec.Vec.push g p1
    ok (cont (iter1, { c with program := p2 }, roles1, g1))

/-- [nunatak_cores::layout::opened]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.opened_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (p : profile.Profile) (roles : profile.Roles)
  (placed : Slice seed_engine.program.Wire)
  (g : alloc.vec.Vec seed_engine.program.Public) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × circuit.Builder)
  := do
  loop
    (fun (iter1, c1, roles1, g1) => layout.opened_loop.body p placed iter1 c1
      roles1 g1)
    (iter, c, roles, g)

/-- [nunatak_cores::layout::opened]:
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.opened
  (c : circuit.Builder) (p : profile.Profile) (roles : profile.Roles)
  (placed : Slice seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × circuit.Builder)
  := do
  layout.opened_loop { start := 0#usize, «end» := 3#usize } c p roles placed
    (alloc.vec.Vec.new seed_engine.program.Public)

/-- [nunatak_cores::layout::ends]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.ends
  (c : circuit.Builder) (p : profile.Profile) (roles : profile.Roles)
  (placed : Slice seed_engine.program.Wire)
  (dithers : Slice (alloc.vec.Vec seed_engine.program.Wire))
  (count : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Public)) × circuit.Builder)
  := do
  let b ← core.slice.Slice.is_empty dithers
  if b
  then
    let (v, c1) ← layout.block_kept c placed p.middle
    ok ((v, alloc.vec.Vec.new seed_engine.program.Public), c1)
  else
    let (g, c1) ← layout.opened c p roles placed
    let (v, c2) ← layout.nonce_kept c1 dithers count runs
    ok ((v, g), c2)

/-- [nunatak_cores::layout::placed]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.placed_loop0_loop0.body
  (sums : Slice (alloc.vec.Vec seed_engine.program.Wire)) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (digit : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.program.Wire)) (alloc.vec.Vec seed_engine.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digit)
  | some r =>
    let v ← Slice.index_usize sums r
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v d
    let digit1 ← alloc.vec.Vec.push digit w
    ok (cont (iter1, digit1))

/-- [nunatak_cores::layout::placed]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.placed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec seed_engine.program.Wire)) (d : Std.Usize)
  (digit : alloc.vec.Vec seed_engine.program.Wire) :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  loop
    (fun (iter1, digit1) => layout.placed_loop0_loop0.body sums d iter1 digit1)
    (iter, digit)

/-- [nunatak_cores::layout::placed]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.placed_loop0.body
  (sums : Slice (alloc.vec.Vec seed_engine.program.Wire)) (count : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some d =>
    let i := Slice.len sums
    let digit ←
      layout.placed_loop0_loop0 { start := 0#usize, «end» := i } sums d
        (alloc.vec.Vec.new seed_engine.program.Wire)
    let s := alloc.vec.Vec.deref digit
    let (w, c1) ← layout.by_place c s count runs
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, c1, out1))

/-- [nunatak_cores::layout::placed]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.placed_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (sums : Slice (alloc.vec.Vec seed_engine.program.Wire)) (count : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.placed_loop0.body sums count runs iter1 c1
      out1)
    (iter, c, out)

/-- [nunatak_cores::layout::placed]:
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.placed
  (c : circuit.Builder) (sums : Slice (alloc.vec.Vec seed_engine.program.Wire))
  («from» : Std.Usize) («to» : Std.Usize) (count : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  layout.placed_loop0 { start := «from», «end» := «to» } c sums count runs
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [nunatak_cores::layout::dithered]: loop body 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.dithered_loop0_loop0_loop0.body
  (signers : Slice Std.Usize) (top : Std.Usize) (lanes : Std.Usize)
  (j : Std.Usize) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : circuit.Builder)
  (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
  seed_engine.program.Wire)))
  (dithers : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) (circuit.Builder
    × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)))
    × (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, further, dithers))
  | some e =>
    let i ← Slice.index_usize signers j
    let (u, p) ←
      seed_engine.program.Program.source c.program
        (seed_engine.program.Family.Known i 0#u32) seed_engine.program.Ring.Bit
        lanes
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) further r
    let (v1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.program.Wire)) v e
    let v2 ← alloc.vec.Vec.push v1 u
    let i1 ← top * j
    let i2 ← i1 + e
    let (v3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.program.Wire)) dithers i2
    let v4 ← alloc.vec.Vec.push v3 u
    let dithers1 := index_mut_back2 v4
    let v5 := index_mut_back1 v2
    let further1 := index_mut_back v5
    ok (cont (iter1, { c with program := p }, further1, dithers1))

/-- [nunatak_cores::layout::dithered]: loop 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.dithered_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (signers : Slice Std.Usize) (top : Std.Usize) (lanes : Std.Usize)
  (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
  seed_engine.program.Wire)))
  (dithers : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (j : Std.Usize) (r : Std.Usize) :
  Result (circuit.Builder × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, c1, further1, dithers1) =>
      layout.dithered_loop0_loop0_loop0.body signers top lanes j r iter1 c1
      further1 dithers1)
    (iter, c, further, dithers)

/-- [nunatak_cores::layout::dithered]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.dithered_loop0_loop0.body
  (signers : Slice Std.Usize) (top : Std.Usize) (lanes : Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
  seed_engine.program.Wire)))
  (dithers : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) (circuit.Builder
    × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)))
    × (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, further, dithers))
  | some r =>
    let (c1, further1, dithers1) ←
      layout.dithered_loop0_loop0_loop0 { start := 0#usize, «end» := top } c
        signers top lanes further dithers j r
    ok (cont (iter1, c1, further1, dithers1))

/-- [nunatak_cores::layout::dithered]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.dithered_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (signers : Slice Std.Usize) (top : Std.Usize) (lanes : Std.Usize)
  (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
  seed_engine.program.Wire)))
  (dithers : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (j : Std.Usize) :
  Result (circuit.Builder × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, c1, further1, dithers1) => layout.dithered_loop0_loop0.body
      signers top lanes j iter1 c1 further1 dithers1)
    (iter, c, further, dithers)

/-- [nunatak_cores::layout::dithered]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.dithered_loop0.body
  (signers : Slice Std.Usize) (top : Std.Usize) (lines : Std.Usize)
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : circuit.Builder)
  (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
  seed_engine.program.Wire)))
  (dithers : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))) (circuit.Builder
    × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)))
    × (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, further, dithers))
  | some j =>
    let (c1, further1, dithers1) ←
      layout.dithered_loop0_loop0 { start := 0#usize, «end» := lines } c
        signers top lanes further dithers j
    ok (cont (iter1, c1, further1, dithers1))

/-- [nunatak_cores::layout::dithered]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.dithered_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (signers : Slice Std.Usize) (top : Std.Usize) (lines : Std.Usize)
  (lanes : Std.Usize)
  (further : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
  seed_engine.program.Wire)))
  (dithers : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (circuit.Builder × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, c1, further1, dithers1) => layout.dithered_loop0.body signers
      top lines lanes iter1 c1 further1 dithers1)
    (iter, c, further, dithers)

/-- [nunatak_cores::layout::dithered]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.dithered
  (c : circuit.Builder) (signers : Slice Std.Usize) (top : Std.Usize)
  (lines : Std.Usize) (lanes : Std.Usize) :
  Result (((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire))) × circuit.Builder)
  := do
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      seed_engine.program.Wire.Insts.CoreCloneClone) (alloc.vec.Vec.new
      seed_engine.program.Wire) top
  let further ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec
      seed_engine.program.Wire.Insts.CoreCloneClone)) v lines
  let i := Slice.len signers
  let i1 ← top * i
  let dithers ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      seed_engine.program.Wire.Insts.CoreCloneClone) (alloc.vec.Vec.new
      seed_engine.program.Wire) i1
  let i2 := Slice.len signers
  let (c1, further1, dithers1) ←
    layout.dithered_loop0 { start := 0#usize, «end» := i2 } c signers top lines
      lanes further dithers
  ok ((further1, dithers1), c1)

/-- [nunatak_cores::layout::joined]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.joined
  (words : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (set : Slice seed_engine.program.Wire) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  := do
  let b ← core.slice.Slice.is_empty set
  if b
  then ok words
  else
    let v ←
      alloc.slice.Slice.to_vec seed_engine.program.Wire.Insts.CoreCloneClone
        set
    alloc.vec.Vec.push words v

/-- [nunatak_cores::layout::of_set]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.of_set_loop.body
  (within : Std.U32) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) ((alloc.vec.Vec
    seed_engine.program.Wire) × circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some _ =>
    let (w, p) ←
      seed_engine.program.Program.of_set c.program within lanes 0#usize
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, { c with program := p }, out1))

/-- [nunatak_cores::layout::of_set]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.of_set_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (within : Std.U32) (lanes : Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Wire) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => layout.of_set_loop.body within lanes iter1 c1
      out1)
    (iter, c, out)

/-- [nunatak_cores::layout::of_set]:
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.of_set
  (c : circuit.Builder) (within : Std.U32) (lanes : Std.Usize)
  (digits : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Wire) × circuit.Builder)
  := do
  layout.of_set_loop { start := 0#usize, «end» := digits } c within lanes
    (alloc.vec.Vec.new seed_engine.program.Wire)

/-- [nunatak_cores::layout::summands]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.summands_loop.body
  (order : Slice Std.Usize) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder) (one : Bool)
  (xi : alloc.vec.Vec seed_engine.program.Wire) (within : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    Bool × (alloc.vec.Vec seed_engine.program.Wire) × Std.U32) (circuit.Builder
    × Bool × (alloc.vec.Vec seed_engine.program.Wire) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, one, xi, within))
  | some i =>
    let i1 ← Slice.index_usize order i
    let (w, p) ←
      seed_engine.program.Program.source c.program
        (seed_engine.program.Family.Known i1 within)
        seed_engine.program.Ring.Residue lanes
    let xi1 ← alloc.vec.Vec.push xi w
    if one
    then
      let i2 ← Slice.index_usize order i
      let i3 ← 1#u32 <<< i2
      let within1 ← lift (within ||| i3)
      ok (cont (iter1, { c with program := p }, true, xi1, within1))
    else ok (cont (iter1, { c with program := p }, false, xi1, within))

/-- [nunatak_cores::layout::summands]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.summands_loop
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (order : Slice Std.Usize) (one : Bool) (lanes : Std.Usize)
  (xi : alloc.vec.Vec seed_engine.program.Wire) (within : Std.U32) :
  Result (circuit.Builder × Bool × (alloc.vec.Vec seed_engine.program.Wire) ×
    Std.U32)
  := do
  loop
    (fun (iter1, c1, one1, xi1, within1) => layout.summands_loop.body order
      lanes iter1 c1 one1 xi1 within1)
    (iter, c, one, xi, within)

/-- [nunatak_cores::layout::summands]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.summands
  (c : circuit.Builder) (order : Slice Std.Usize) (dealers : Std.Usize)
  (one : Bool) (lanes : Std.Usize) :
  Result (((alloc.vec.Vec seed_engine.program.Wire) × Std.U32) ×
    circuit.Builder)
  := do
  let (c1, one1, xi, within) ←
    layout.summands_loop { start := 0#usize, «end» := dealers } c order one
      lanes (alloc.vec.Vec.new seed_engine.program.Wire) 0#u32
  if one1
  then
    let (w, p) ←
      seed_engine.program.Program.source c1.program
        (seed_engine.program.Family.One within)
        seed_engine.program.Ring.Residue lanes
    let xi1 ← alloc.vec.Vec.push xi w
    ok ((xi1, within), { c1 with program := p })
  else ok ((xi, within), c1)

/-- [nunatak_cores::layout::dealer]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.dealer_loop0.body
  (owner : Std.Usize) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (inputs : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Wire))
    (seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, inputs))
  | some _ =>
    let (w, p1) ←
      seed_engine.program.Program.input p owner seed_engine.program.Ring.Bit
        lanes 1#usize
    let inputs1 ← alloc.vec.Vec.push inputs w
    ok (cont (iter1, p1, inputs1))

/-- [nunatak_cores::layout::dealer]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.dealer_loop0
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.program.Program)
  (owner : Std.Usize) (lanes : Std.Usize)
  (inputs : alloc.vec.Vec seed_engine.program.Wire) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, p1, inputs1) => layout.dealer_loop0.body owner lanes iter1 p1
      inputs1)
    (iter, p, inputs)

/-- [nunatak_cores::layout::dealer]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.dealer_loop1.body
  (inputs : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (before : Option seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (Option seed_engine.program.Wire)) circuit.Builder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some e =>
    let i ← 10#usize + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) inputs i
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) inputs e
    let (both, c1) ←
      circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor c w w1
    let i1 ← 22#usize + e
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) inputs i1
    let (borrow, c2) ←
      circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor c1 w2 both
    let i2 ← 9#usize + e
    let w3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) inputs i2
    let (left, c3) ←
      circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.not c2 w3
    let i3 ← e - 1#usize
    let right ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) inputs i3
    let (c4, left1, right1, linear) ←
      match before with
      | none => ok (c3, left, right, borrow)
      | some o1 =>
        do
        let (left2, c5) ←
          circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor c3 left
            o1
        let (right2, c6) ←
          circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor c5
            right o1
        let (linear1, c7) ←
          circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor c6
            borrow o1
        ok (c7, left2, right2, linear1)
    let f ← seed_engine.program.Form.product left1 right1 (some linear)
    let p ← seed_engine.program.Program.claim c4.program f
    ok (cont (iter1, { c4 with program := p }, some borrow))

/-- [nunatak_cores::layout::dealer]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.dealer_loop1
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (inputs : alloc.vec.Vec seed_engine.program.Wire)
  (before : Option seed_engine.program.Wire) :
  Result circuit.Builder
  := do
  loop
    (fun (iter1, c1, before1) => layout.dealer_loop1.body inputs iter1 c1
      before1)
    (iter, c, before)

/-- [nunatak_cores::layout::dealer]: loop body 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.dealer_loop2.body
  (inputs : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (weighed : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weighed)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) inputs i
    let i1 ← values.weight i
    let weighed1 ← alloc.vec.Vec.push weighed (w, i1)
    ok (cont (iter1, weighed1))

/-- [nunatak_cores::layout::dealer]: loop 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.dealer_loop2
  (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec seed_engine.program.Wire)
  (weighed : alloc.vec.Vec (seed_engine.program.Wire × Std.U32)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.U32))
  := do
  loop
    (fun (iter1, weighed1) => layout.dealer_loop2.body inputs iter1 weighed1)
    (iter, weighed)

/-- [nunatak_cores::layout::dealer]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.dealer
  (c : circuit.Builder) (owner : Std.Usize) (xi : seed_engine.program.Wire)
  (digits : Std.Usize) (top : Std.Usize) :
  Result (((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Wire)) × circuit.Builder)
  := do
  let lanes ← seed_engine.program.Program.count c.program xi
  let i ← 22#usize + top
  let (p, inputs) ←
    layout.dealer_loop0 { start := 0#usize, «end» := i } c.program owner lanes
      (alloc.vec.Vec.new seed_engine.program.Wire)
  let i1 ← 23#usize - digits
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.program.Wire) inputs { start := i1, «end» := 23#usize }
  let word ←
    alloc.slice.Slice.to_vec seed_engine.program.Wire.Insts.CoreCloneClone s
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) inputs 10#usize
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) inputs 0#usize
  let (w2, c1) ←
    circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor
      { c with program := p } w w1
  let word1 ← alloc.vec.Vec.push word w2
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.program.Wire) inputs { start := 23#usize }
  let word2 ←
    alloc.vec.Vec.extend_from_slice
      seed_engine.program.Wire.Insts.CoreCloneClone word1 s1
  let c2 ←
    layout.dealer_loop1 { start := 1#usize, «end» := top } c1 inputs none
  let weighed ←
    layout.dealer_loop2 { start := 0#usize, «end» := 23#usize } inputs
      (alloc.vec.Vec.new (seed_engine.program.Wire × Std.U32))
  let (tie, p1) ← seed_engine.program.Program.tie c2.program xi
  let s2 := alloc.vec.Vec.deref weighed
  let p2 ←
    seed_engine.program.Program.numbers p1 owner s2
      (seed_engine.program.Factors.Direct tie 1#u32)
  ok ((inputs, word2), { c2 with program := p2 })

/-- [nunatak_cores::layout::fresh]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.fresh_loop0.body
  (order : Slice Std.Usize) (digits : Std.Usize) (top : Std.Usize)
  (xi : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (inputs : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (words : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Wire))) (circuit.Builder ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, inputs, words))
  | some i =>
    let i1 ← Slice.index_usize order i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) xi i
    let ((own, word), c1) ← layout.dealer c i1 w digits top
    let inputs1 ← alloc.vec.Vec.push inputs own
    let words1 ← alloc.vec.Vec.push words word
    ok (cont (iter1, c1, inputs1, words1))

/-- [nunatak_cores::layout::fresh]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.fresh_loop0
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (order : Slice Std.Usize) (digits : Std.Usize) (top : Std.Usize)
  (xi : alloc.vec.Vec seed_engine.program.Wire)
  (inputs : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (words : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) :
  Result (circuit.Builder × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)) × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, c1, inputs1, words1) => layout.fresh_loop0.body order digits
      top xi iter1 c1 inputs1 words1)
    (iter, c, inputs, words)

/-- [nunatak_cores::layout::fresh]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.fresh_loop1.body
  (kept : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Builder)
    circuit.Builder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) kept i
    let p ← seed_engine.program.Program.output c.program w
    ok (cont (iter1, { c with program := p }))

/-- [nunatak_cores::layout::fresh]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.fresh_loop1
  (iter : core.ops.range.Range Std.Usize) (c : circuit.Builder)
  (kept : alloc.vec.Vec seed_engine.program.Wire) :
  Result circuit.Builder
  := do
  loop
    (fun (iter1, c1) => layout.fresh_loop1.body kept iter1 c1)
    (iter, c)

/-- [nunatak_cores::layout::fresh]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.fresh
  (c : circuit.Builder) (p : profile.Profile) (roles : profile.Roles)
  (count : Std.Usize) (nonce : Bool) (s : Std.Usize) :
  Result (layout.Fresh × circuit.Builder)
  := do
  let i ← if nonce
          then ok profile.NONCE
          else profile.Profile.block p
  let runs ← profile.Profile.runs p i s
  let i1 ← profile.Profile.first_dealer p s
  let order ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.Usize) roles.order { start := i1 }
  let (digits, top) ←
    if nonce
    then ok (p.nonce_digits, 3#usize)
    else ok (p.block_digits, 4#usize)
  let (low, dither) ←
    if nonce
    then ok (digits, 3#usize)
    else do
         let i2 ← digits - p.middle
         ok (i2, 0#usize)
  let places ← values.count runs
  let (_, groups) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize)) runs 0#usize
  let chain ← profile.Profile.chain p
  let signers ← seed_engine.program.members roles.signers
  let lanes ← count * groups
  let lines := alloc.vec.Vec.len chain.lines
  let (dealers, shared) ←
    if lines = 1#usize
    then do
         let i2 ← digits + top
         ok (p.f, i2)
    else ok (chain.summands, 0#usize)
  let ((xi, within), c1) ←
    layout.summands c order dealers (lines = 1#usize) lanes
  let (c2, inputs, words) ←
    layout.fresh_loop0 { start := 0#usize, «end» := dealers } c1 order digits
      top xi (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))
      (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Wire))
  let (set, c3) ← layout.of_set c2 within lanes shared
  let s1 := alloc.vec.Vec.deref signers
  let ((further, dithers), c4) ← layout.dithered c3 s1 dither lines lanes
  let s2 := alloc.vec.Vec.deref set
  let v ← layout.joined words s2
  let s3 := alloc.vec.Vec.deref further
  let (sums, c5) ←
    circuit.lines circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic c4
      chain v s3
  let s4 := alloc.vec.Vec.deref sums
  let i2 ← digits + top
  let (placed, c6) ← layout.placed c5 s4 low i2 count runs
  let s5 := alloc.vec.Vec.deref placed
  let s6 := alloc.vec.Vec.deref dithers
  let ((kept, g), c7) ← layout.ends c6 p roles s5 s6 count runs
  let i3 := alloc.vec.Vec.len kept
  let c8 ← layout.fresh_loop1 { start := 0#usize, «end» := i3 } c7 kept
  ok ({ places, groups, digits, top, xi, inputs, set, kept, g }, c8)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop0.body
  (p : profile.Profile) (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool)
    (profile.Profile × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, good))
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let i := alloc.vec.Vec.len v1
    let i1 ← 1#usize + p.stages
    ok (cont (iter1, good && (i = i1)))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 0:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (good : Bool) :
  Result (profile.Profile × Bool)
  := do
  loop
    (fun (iter1, good1) => layout.Layout.new_loop0.body p v iter1 good1)
    (iter, good)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop1.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec layout.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    layout.Slot)) (alloc.vec.Vec layout.Slot))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let s1 ←
      layout.Slot.new
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s
    let slots1 ← alloc.vec.Vec.push slots s1
    ok (cont (iter1, slots1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 1:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (slots : alloc.vec.Vec layout.Slot) :
  Result (alloc.vec.Vec layout.Slot)
  := do
  loop
    (fun (iter1, slots1) => layout.Layout.new_loop1.body f i i1 i2 i3 i4 i5 i6
      a i7 i8 b iter1 slots1)
    (iter, slots)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop2.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (roles : profile.Roles) (new : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec layout.Slot)
  (c : circuit.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    layout.Slot) × circuit.Builder) ((alloc.vec.Vec layout.Slot) ×
    circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slots, c))
  | some s =>
    let p ← seed_engine.program.Program.turn_to c.program s
    let i9 ← Array.index_usize new 0#usize
    let (f1, c1) ←
      layout.fresh { c with program := p }
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } roles i9 true s
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Slot) slots s
    let slots1 := index_mut_back { s1 with nonces := (some f1) }
    ok (cont (iter1, slots1, c1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 2:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop2
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (roles : profile.Roles)
  (new : Array Std.Usize 2#usize) (slots : alloc.vec.Vec layout.Slot)
  (c : circuit.Builder) :
  Result ((alloc.vec.Vec layout.Slot) × circuit.Builder)
  := do
  loop
    (fun (iter1, slots1, c1) => layout.Layout.new_loop2.body f i i1 i2 i3 i4 i5
      i6 a i7 i8 b roles new iter1 slots1 c1)
    (iter, slots, c)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 3:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop3.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (roles : profile.Roles) (new : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec layout.Slot)
  (c : circuit.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    layout.Slot) × circuit.Builder) ((alloc.vec.Vec layout.Slot) ×
    circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slots, c))
  | some s =>
    let p ← seed_engine.program.Program.turn_to c.program s
    let i9 ← Array.index_usize new 1#usize
    let (f1, c1) ←
      layout.fresh { c with program := p }
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } roles i9 false s
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Slot) slots s
    let slots1 := index_mut_back { s1 with blocks := (some f1) }
    ok (cont (iter1, slots1, c1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 3:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop3
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (roles : profile.Roles)
  (new : Array Std.Usize 2#usize) (slots : alloc.vec.Vec layout.Slot)
  (c : circuit.Builder) :
  Result ((alloc.vec.Vec layout.Slot) × circuit.Builder)
  := do
  loop
    (fun (iter1, slots1, c1) => layout.Layout.new_loop3.body f i i1 i2 i3 i4 i5
      i6 a i7 i8 b roles new iter1 slots1 c1)
    (iter, slots, c)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 4:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop4.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (count : Std.Usize) (roles : profile.Roles) (old : Array Std.Usize 2#usize)
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec layout.Slot)
  (c : circuit.Builder) (opened : Std.Usize) (round : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    layout.Slot) × circuit.Builder × Std.Usize × Std.Usize) ((alloc.vec.Vec
    layout.Slot) × circuit.Builder × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slots, c, opened, round))
  | some s =>
    let p ← seed_engine.program.Program.turn_to c.program s
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Slot) slots s
    let (c1, s2) ←
      layout.given { c with program := p }
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } roles s1 old count
    let slots1 := index_mut_back s2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        slots1 s
    let i9 ← layout.rounded c1 s3
    let opened1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize opened i9
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        slots1 s
    let b1 ← layout.joint s4
    let i10 ← lift (UScalar.cast_fromBool .Usize b1)
    let round1 ← 1#usize + i10
    ok (cont (iter1, slots1, c1, opened1, round1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 4:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop4
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (count : Std.Usize)
  (roles : profile.Roles) (old : Array Std.Usize 2#usize)
  (slots : alloc.vec.Vec layout.Slot) (c : circuit.Builder)
  (opened : Std.Usize) (round : Std.Usize) :
  Result ((alloc.vec.Vec layout.Slot) × circuit.Builder × Std.Usize ×
    Std.Usize)
  := do
  loop
    (fun (iter1, slots1, c1, opened1, round1) => layout.Layout.new_loop4.body f
      i i1 i2 i3 i4 i5 i6 a i7 i8 b count roles old iter1 slots1 c1 opened1
      round1)
    (iter, slots, c, opened, round)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 5:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop5.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (i9 : Std.U32) (i10 : Std.U32) (v : alloc.vec.Vec Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec layout.Origin)) (round : Std.Usize)
  (known : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec layout.Slot) (c : circuit.Builder) (last : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    layout.Slot) × circuit.Builder × Std.Usize) ((alloc.vec.Vec layout.Slot) ×
    circuit.Builder × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (slots, c, last))
  | some s =>
    let p ← seed_engine.program.Program.turn_to c.program s
    let s1 := alloc.vec.Vec.deref «from»
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        layout.Slot) slots s
    let (i11, c1, s3) ←
      layout.above { c with program := p }
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } { signers := i9, preparers := i10, order := v } s1 s2 round known
    let last1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize last i11
    let slots1 := index_mut_back s3
    ok (cont (iter1, slots1, c1, last1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 5:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop5
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (i9 : Std.U32) (i10 : Std.U32)
  (v : alloc.vec.Vec Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (slots : alloc.vec.Vec layout.Slot) (c : circuit.Builder) (round : Std.Usize)
  (known : Std.Usize) (last : Std.Usize) :
  Result ((alloc.vec.Vec layout.Slot) × circuit.Builder × Std.Usize)
  := do
  loop
    (fun (iter1, slots1, c1, last1) => layout.Layout.new_loop5.body f i i1 i2
      i3 i4 i5 i6 a i7 i8 b i9 i10 v «from» round known iter1 slots1 c1 last1)
    (iter, slots, c, last)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop body 6:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.layout.Layout.new_loop6.body
  (i : Std.Usize) (count : Std.Usize) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec Std.Usize) (last : Std.Usize)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : seed_engine.program.Program) (tags : alloc.vec.Vec layout.Tags) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec layout.Tags))
    (seed_engine.program.Program × (alloc.vec.Vec layout.Tags)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, tags))
  | some v1 =>
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let panel ←
      profile.Roles.panel { signers := i1, preparers := i2, order := v } i4 v1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers v1
    let (residues, p1) ←
      seed_engine.program.Program.loose p seed_engine.program.Ring.F count i5
        panel last
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers v1
    let (p2, p3) ←
      seed_engine.program.Program.loose p1 seed_engine.program.Ring.K count i6
        panel last
    let tags1 ←
      alloc.vec.Vec.push tags ({ residues, bits := p2 } : layout.Tags)
    ok (cont (iter1, p3, tags1))

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]: loop 6:
    Source: 'nunatak-cores/src/layout.rs' -/
@[rust_loop]
def _root_.nunatak_cores.layout.Layout.new_loop6
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (count : Std.Usize)
  (i1 : Std.U32) (i2 : Std.U32) (v : alloc.vec.Vec Std.Usize)
  (p : seed_engine.program.Program) (last : Std.Usize)
  (signers : alloc.vec.Vec Std.Usize) (tags : alloc.vec.Vec layout.Tags) :
  Result (seed_engine.program.Program × (alloc.vec.Vec layout.Tags))
  := do
  loop
    (fun (iter1, p1, tags1) => layout.Layout.new_loop6.body i count i1 i2 v
      last signers iter1 p1 tags1)
    (iter, p, tags)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Layout}::new]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Layout.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (preparers : Std.U32)
  (order : items.Order) :
  Result (core.result.Result (layout.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let count := alloc.vec.Vec.len order.attempts
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.fits p terms
    if b1
    then
      if count = 0#usize
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let o ← profile.Roles.new p order.signers preparers
        match o with
        | none => ok (core.result.Result.Err seed_engine.Abort.Order)
        | some roles =>
          let (p1, good) ←
            layout.Layout.new_loop0 { start := 0#usize, «end» := count } p
              order.attempts true
          if good
          then
            let («from», new, old) ← layout.origins order
            let (folds, narrow) ←
              if p1.slots = 1#usize
              then
                do
                let narrow1 ← profile.Roles.narrow roles p1.f
                ok (true, narrow1)
              else
                do
                let i ← p1.f + 1#usize
                let narrow1 ← profile.Roles.panel roles i 0#usize
                ok (false, narrow1)
            let (b2, roles1, narrow1) ←
              if p1.sealed
              then ok (true, roles, roles.signers)
              else ok (false, roles, narrow)
            let p2 ←
              seed_engine.program.Program.new terms
                {
                  preparers,
                  outsiders := 0#u32,
                  wide := preparers,
                  narrow := narrow1,
                  folds
                }
            let (roles2, p3) ←
              if b2
              then
                do
                let p4 ←
                  seed_engine.program.sealed.Program.guard p2 roles1.signers
                    false
                ok (roles1, p4)
              else ok (roles1, p2)
            let slots ←
              layout.Layout.new_loop1 { start := 0#usize, «end» := p1.slots }
                p1.form p1.n p1.f p1.stages p1.nonce_digits p1.block_digits
                p1.middle p1.cell_bits p1.masks p1.slots p1.approvers b2
                (alloc.vec.Vec.new layout.Slot)
            let i ← Array.index_usize new 0#usize
            let i1 ← if i > 0#usize
                     then ok p1.slots
                     else ok 0#usize
            let (slots1, c) ←
              layout.Layout.new_loop2 { start := 0#usize, «end» := i1 } 
                p1.form p1.n p1.f p1.stages p1.nonce_digits p1.block_digits
                p1.middle p1.cell_bits p1.masks p1.slots p1.approvers b2 roles2
                new slots { program := p3, wide := preparers }
            let i2 ← Array.index_usize new 1#usize
            let i3 ← if i2 > 0#usize
                     then ok p1.slots
                     else ok 0#usize
            let (slots2, c1) ←
              layout.Layout.new_loop3 { start := 0#usize, «end» := i3 } 
                p1.form p1.n p1.f p1.stages p1.nonce_digits p1.block_digits
                p1.middle p1.cell_bits p1.masks p1.slots p1.approvers b2 roles2
                new slots1 c
            let (slots3, c2, opened, first) ←
              layout.Layout.new_loop4 { start := 0#usize, «end» := p1.slots }
                p1.form p1.n p1.f p1.stages p1.nonce_digits p1.block_digits
                p1.middle p1.cell_bits p1.masks p1.slots p1.approvers b2 count
                roles2 old slots2 c1 0#usize 1#usize
            let b3 ←
              profile.Form.Insts.CoreCmpPartialEqForm.eq p1.form
                profile.Form.Exact
            let first1 ← if b3
                         then ok first
                         else opened + 1#usize
            let (((p4, p5), voids), c3) ←
              layout.difference c2 { p1 with sealed := b2 } roles2.signers
                count first1
            let i4 ← seed_engine.program.Program.ready_public c3.program p5
            let known ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize opened i4
            let last ← known + 1#usize
            let (slots4, c4, last1) ←
              layout.Layout.new_loop5 { start := 0#usize, «end» := p1.slots }
                p1.form p1.n p1.f p1.stages p1.nonce_digits p1.block_digits
                p1.middle p1.cell_bits p1.masks p1.slots p1.approvers b2
                roles2.signers roles2.preparers roles2.order «from» slots3 c3
                first known last
            let p6 ← seed_engine.program.Program.turn_to c4.program 0#usize
            let signers ← seed_engine.program.members roles2.signers
            let i5 := alloc.vec.Vec.len signers
            let (p7, tags) ←
              layout.Layout.new_loop6 { start := 0#usize, «end» := i5 } 
                p1.f count roles2.signers roles2.preparers roles2.order p6
                last1 signers (alloc.vec.Vec.new layout.Tags)
            let r ← seed_engine.program.Program.finish p7
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              ok (core.result.Result.Ok
                ({
                   roles := roles2,
                   «from»,
                   slots := slots4,
                   difference := (p4, p5),
                   voids,
                   tags
                 }, val))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (layout.Layout × seed_engine.program.Plan)
                (core.convert.FromSame seed_engine.Abort) residual
          else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [nunatak_cores::layout::{nunatak_cores::layout::Slot}::new_items]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Slot.new_items
  (self : layout.Slot) (side : Std.Usize) : Result (Option layout.Fresh) := do
  if side = 0#usize
  then ok self.nonces
  else ok self.blocks

/-- [nunatak_cores::layout::{impl core::clone::Clone for nunatak_cores::layout::Origin}::clone]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Origin.Insts.CoreCloneClone.clone
  (self : layout.Origin) : Result layout.Origin := do
  ok self

/-- Trait implementation: [nunatak_cores::layout::{impl core::clone::Clone for nunatak_cores::layout::Origin}]
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.Origin.Insts.CoreCloneClone : core.clone.Clone layout.Origin := {
  clone := layout.Origin.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::layout::{impl core::marker::Copy for nunatak_cores::layout::Origin}]
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.Origin.Insts.CoreMarkerCopy : core.marker.Copy layout.Origin := {
  cloneInst := layout.Origin.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_cores::layout::{impl core::marker::StructuralPartialEq for nunatak_cores::layout::Origin}]
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.Origin.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq layout.Origin := {
}

/-- [nunatak_cores::layout::{impl core::cmp::PartialEq<nunatak_cores::layout::Origin> for nunatak_cores::layout::Origin}::eq]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Origin.Insts.CoreCmpPartialEqOrigin.eq
  (self : layout.Origin) (other : layout.Origin) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | layout.Origin.New __self_0 =>
      match other with
      | layout.Origin.New __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | layout.Origin.Carried _ _ => fail panic
    | layout.Origin.Carried __self_0 __self_1 =>
      match other with
      | layout.Origin.New _ => fail panic
      | layout.Origin.Carried __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqUsize.eq __self_1 __arg1_1)
        else ok false
  else ok false

/-- Trait implementation: [nunatak_cores::layout::{impl core::cmp::PartialEq<nunatak_cores::layout::Origin> for nunatak_cores::layout::Origin}]
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
impl_def layout.Origin.Insts.CoreCmpPartialEqOrigin : core.cmp.PartialEq
  layout.Origin layout.Origin := {
  eq := layout.Origin.Insts.CoreCmpPartialEqOrigin.eq
  ne := core.cmp.PartialEq.ne.trait_default
    layout.Origin.Insts.CoreCmpPartialEqOrigin
}

/-- [nunatak_cores::layout::{impl core::cmp::Eq for nunatak_cores::layout::Origin}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/layout.rs' -/
def _root_.nunatak_cores.layout.Origin.Insts.CoreCmpEq.assert_fields_are_eq
  (self : layout.Origin) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::layout::{impl core::cmp::Eq for nunatak_cores::layout::Origin}]
    Source: 'nunatak-cores/src/layout.rs' -/
@[reducible]
def _root_.nunatak_cores.layout.Origin.Insts.CoreCmpEq : core.cmp.Eq layout.Origin := {
  partialEqInst := layout.Origin.Insts.CoreCmpPartialEqOrigin
  assert_fields_are_eq := layout.Origin.Insts.CoreCmpEq.assert_fields_are_eq
}

end nunatak_cores
