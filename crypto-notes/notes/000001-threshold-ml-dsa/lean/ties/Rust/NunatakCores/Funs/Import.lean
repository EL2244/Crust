-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::import::kid]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.kid
  (owner : Array Std.U8 64#usize) (setup : Array Std.U8 64#usize)
  («name» : Slice Std.U8) (group : key.Group) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← key.Group.encode group
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      b { start := 68#usize, «end» := 132#usize }
  let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
  let s2 ← lift (Array.to_slice owner)
  let s3 ← lift (Array.to_slice setup)
  let b1 := index_mut_back s1
  let s4 := alloc.vec.Vec.deref b1
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s2, s3, «name», s4 ]))
  seed_engine.hash.digest (Rust.toStr "nunatak-cores/import") s5

/-- [nunatak_cores::import::horner]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.horner_loop.body
  (x : Std.U32) (next : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← mldsa.ring.mul i1 x
    let i3 ← Slice.index_usize next i
    let i4 ← mldsa.ring.add i2 i3
    let s ← Slice.update row i i4
    ok (cont (iter1, s))

/-- [nunatak_cores::import::horner]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.horner_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) (x : Std.U32)
  (next : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => nunatak_cores.import.horner_loop.body x next iter1 row1)
    (iter, row)

/-- [nunatak_cores::import::horner]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.horner
  (row : Slice Std.U32) (x : Std.U32) (next : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  nunatak_cores.import.horner_loop { start := 0#usize, «end» := i } row x next

/-- [nunatak_cores::import::share_residues]: loop body 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.share_residues_loop0_loop0.body
  (next : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) out j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    let s1 := alloc.vec.Vec.deref next
    let s2 ← nunatak_cores.import.horner s i1 s1
    let v1 := deref_mut_back s2
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::share_residues]: loop 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.share_residues_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.share_residues_loop0_loop0.body next iter1
      out1)
    (iter, out)

/-- [nunatak_cores::import::share_residues]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.share_residues_loop0.body
  (values1 : Slice Std.U32) (f : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : alloc.vec.Vec Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32))
    (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out, next))
  | some d =>
    let (s1, next1) ←
      if d < f
      then
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let (s3, s4) ← seed_engine.hash.residues s s2
        let next2 := deref_mut_back s4
        ok (s3, next2)
      else
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let s3 ←
          core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 values1
        let next2 := deref_mut_back s3
        ok (s, next2)
    let out1 ←
      nunatak_cores.import.share_residues_loop0_loop0 { start := 0#usize, «end» := n } out
        next1
    ok (cont (iter1, s1, out1, next1))

/-- [nunatak_cores::import::share_residues]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.share_residues_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (f : Std.Usize) (n : Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : alloc.vec.Vec Std.U32)
  :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, s1, out1, next1) => nunatak_cores.import.share_residues_loop0.body values1 f
      n iter1 s1 out1 next1)
    (iter, s, out, next)

/-- [nunatak_cores::import::share_residues]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.share_residues
  (values1 : Slice Std.U32) (f : Std.Usize) (n : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream)
  := do
  let i := Slice.len values1
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v n
  let i1 := Slice.len values1
  let next ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← f + 1#usize
  let (s1, out1, next1) ←
    nunatak_cores.import.share_residues_loop0 { start := 0#usize, «end» := i2 } values1 f n s
      out next
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) next1
  ok (out1, s1)

/-- [nunatak_cores::import::horner_k]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.horner_k_loop.body
  (x : seed_engine.k.K) (next : Slice seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (row : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let k ← Slice.index_usize row i
    let k1 ← seed_engine.k.K.times k x
    let k2 ← Slice.index_usize next i
    let k3 ← seed_engine.k.K.plus k1 k2
    let s ← Slice.update row i k3
    ok (cont (iter1, s))

/-- [nunatak_cores::import::horner_k]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.horner_k_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice seed_engine.k.K)
  (x : seed_engine.k.K) (next : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, row1) => nunatak_cores.import.horner_k_loop.body x next iter1 row1)
    (iter, row)

/-- [nunatak_cores::import::horner_k]:
    Source: 'nunatak-cores/src/import.rs' -/
@[reducible]
def _root_.nunatak_cores.import.horner_k
  (row : Slice seed_engine.k.K) (x : seed_engine.k.K)
  (next : Slice seed_engine.k.K) («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice seed_engine.k.K)
  := do
  nunatak_cores.import.horner_k_loop { start := «from», «end» := «to» } row x next

/-- [nunatak_cores::import::horner_slots]: loop body 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.horner_slots_loop0_loop0.body
  (i : Std.Usize) (words : Slice Std.Usize) (next : Slice seed_engine.k.K)
  (slot : Std.Usize) (x : seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (row : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some v =>
    let i1 ← Slice.index_usize words i
    let «at» ← v * i1
    let i2 ← Slice.index_usize words slot
    let i3 ← «at» + i2
    let i4 ← slot + 1#usize
    let i5 ← Slice.index_usize words i4
    let i6 ← «at» + i5
    let row1 ← nunatak_cores.import.horner_k row x next i3 i6
    ok (cont (iter1, row1))

/-- [nunatak_cores::import::horner_slots]: loop 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.horner_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice seed_engine.k.K)
  (i : Std.Usize) (words : Slice Std.Usize) (next : Slice seed_engine.k.K)
  (slot : Std.Usize) (x : seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, row1) => nunatak_cores.import.horner_slots_loop0_loop0.body i words next
      slot x iter1 row1)
    (iter, row)

/-- [nunatak_cores::import::horner_slots]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.horner_slots_loop0.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (words : Slice Std.Usize) (j : Std.Usize) (next : Slice seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (row : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some slot =>
    let s ←
      profile.Profile.small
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
    let i9 ← lift (UScalar.cast .U8 j)
    let i10 ← i9 + 1#u8
    let i11 ←
      profile.Profile.slot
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
        } slot
    let i12 ← lift (i10 ^^^ i11)
    let x ← seed_engine.k.K.embed s i12
    let row1 ←
      nunatak_cores.import.horner_slots_loop0_loop0 { start := 0#usize, «end» := i } row i7
        words next slot x
    ok (cont (iter1, row1))

/-- [nunatak_cores::import::horner_slots]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.horner_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (row : Slice seed_engine.k.K)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (words : Slice Std.Usize) (j : Std.Usize) (next : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, row1) => nunatak_cores.import.horner_slots_loop0.body f i i1 i2 i3 i4 i5 i6
      a i7 i8 b words j next iter1 row1)
    (iter, row)

/-- [nunatak_cores::import::horner_slots]:
    Source: 'nunatak-cores/src/import.rs' -/
@[reducible]
def _root_.nunatak_cores.import.horner_slots
  (row : Slice seed_engine.k.K) (p : profile.Profile) (words : Slice Std.Usize)
  (j : Std.Usize) (next : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  nunatak_cores.import.horner_slots_loop0 { start := 0#usize, «end» := p.slots } row 
    p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits
    p.masks p.slots p.approvers p.sealed words j next

/-- [nunatak_cores::import::draw_f]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.draw_f_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice seed_engine.fq.F)) (mldsa.keccak.Stream × (Slice seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some i =>
    let (f, s1) ← seed_engine.fq.F.draw s
    let s2 ← Slice.update out i f
    ok (cont (iter1, s1, s2))

/-- [nunatak_cores::import::draw_f]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.draw_f_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice seed_engine.fq.F) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.fq.F))
  := do
  loop
    (fun (iter1, s1, out1) => nunatak_cores.import.draw_f_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak_cores::import::draw_f]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.draw_f
  (s : mldsa.keccak.Stream) (out : Slice seed_engine.fq.F) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.fq.F))
  := do
  let i := Slice.len out
  nunatak_cores.import.draw_f_loop { start := 0#usize, «end» := i } s out

/-- [nunatak_cores::import::draw_k]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.draw_k_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice seed_engine.k.K)) (mldsa.keccak.Stream × (Slice seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some i =>
    let (k, s1) ← seed_engine.k.K.draw s
    let s2 ← Slice.update out i k
    ok (cont (iter1, s1, s2))

/-- [nunatak_cores::import::draw_k]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.draw_k_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  loop
    (fun (iter1, s1, out1) => nunatak_cores.import.draw_k_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak_cores::import::draw_k]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.draw_k
  (s : mldsa.keccak.Stream) (out : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  let i := Slice.len out
  nunatak_cores.import.draw_k_loop { start := 0#usize, «end» := i } s out

/-- [nunatak_cores::import::share_k]: loop body 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.share_k_loop0_loop0.body
  (f : profile.Form) (n : Std.Usize) (f1 : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i5 : Std.Usize) (i6 : Std.Usize) (b : Bool)
  (words : alloc.vec.Vec Std.Usize) (next : alloc.vec.Vec seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.k.K))) (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.k.K)) out j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 := alloc.vec.Vec.deref words
    let s2 := alloc.vec.Vec.deref next
    let s3 ←
      nunatak_cores.import.horner_slots s
        {
          form := f,
          n,
          f := f1,
          stages := i,
          nonce_digits := i1,
          block_digits := i2,
          middle := i3,
          cell_bits := i4,
          masks := a,
          slots := i5,
          approvers := i6,
          sealed := b
        } s1 j s2
    let v1 := deref_mut_back s3
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::share_k]: loop 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.share_k_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (n : Std.Usize)
  (f1 : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (b : Bool)
  (words : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (next : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.share_k_loop0_loop0.body f n f1 i i1 i2 i3 i4
      a i5 i6 b words next iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::share_k]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.share_k_loop0.body
  (p : profile.Profile) (values1 : Slice seed_engine.k.K) (f : profile.Form)
  (n : Std.Usize) (f1 : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i5 : Std.Usize) (i6 : Std.Usize) (b : Bool)
  (words : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (next : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) × (alloc.vec.Vec
    seed_engine.k.K)) (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.k.K)) × (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out, next))
  | some d =>
    let (s1, next1) ←
      if d < p.f
      then
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let (s3, s4) ← nunatak_cores.import.draw_k s s2
        let next2 := deref_mut_back s4
        ok (s3, next2)
      else
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let s3 ←
          core.slice.Slice.copy_from_slice seed_engine.k.K.Insts.CoreMarkerCopy
            s2 values1
        let next2 := deref_mut_back s3
        ok (s, next2)
    let out1 ←
      nunatak_cores.import.share_k_loop0_loop0 { start := 0#usize, «end» := p.n } f n f1 i i1
        i2 i3 i4 a i5 i6 b words out next1
    ok (cont (iter1, s1, out1, next1))

/-- [nunatak_cores::import::share_k]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.share_k_loop0
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (values1 : Slice seed_engine.k.K) (f : profile.Form) (n : Std.Usize)
  (f1 : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (b : Bool) (s : mldsa.keccak.Stream)
  (words : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (next : alloc.vec.Vec seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
    × (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, s1, out1, next1) => nunatak_cores.import.share_k_loop0.body p values1 f n f1
      i i1 i2 i3 i4 a i5 i6 b words iter1 s1 out1 next1)
    (iter, s, out, next)

/-- [nunatak_cores::import::share_k]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.share_k
  (values1 : Slice seed_engine.k.K) (p : profile.Profile)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) ×
    mldsa.keccak.Stream)
  := do
  let words ← profile.Profile.words p
  let i := Slice.len values1
  let v ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      seed_engine.k.K.Insts.CoreCloneClone) v p.n
  let i1 := Slice.len values1
  let next ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i1
  let i2 ← p.f + 1#usize
  let (s1, out1, next1) ←
    nunatak_cores.import.share_k_loop0 p { start := 0#usize, «end» := i2 } values1 
      p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle
      p.cell_bits p.masks p.slots p.approvers p.sealed s words out next
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) next1
  ok (out1, s1)

/-- [nunatak_cores::import::elements]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.elements_loop.body
  (values1 : Slice Std.U32) («at» : Std.Usize)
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
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f)
    let i1 ← 11#usize * i
    let i2 ← «at» + i1
    let i3 ← i + 1#usize
    let i4 ← 11#usize * i3
    let i5 ← «at» + i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values1 { start := i2, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a := to_slice_mut_back s2
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::elements]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.elements_loop
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  («at» : Std.Usize) (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.elements_loop.body values1 «at» iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::elements]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.elements
  (values1 : Slice Std.U32) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let out ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO count
  nunatak_cores.import.elements_loop { start := 0#usize, «end» := count } values1 «at» out

/-- [nunatak_cores::import::polys]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.polys_loop.body
  (values1 : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← «at» + i1
    let i3 ← i + 1#usize
    let i4 ← 256#usize * i3
    let i5 ← «at» + i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values1 { start := i2, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::polys]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.polys_loop
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.polys_loop.body values1 «at» iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::polys]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.polys
  (values1 : Slice Std.U32) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      count
  nunatak_cores.import.polys_loop { start := 0#usize, «end» := count } values1 «at» out

/-- [nunatak_cores::import::secret_key]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.secret_key
  (kept : Slice Std.U8) :
  Result (core.result.Result (Slice Std.U8) seed_engine.Abort)
  := do
  let o ← seed_engine.hash.whole (Rust.toStr "nunatak-cores/owner-key") kept
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some len =>
    let i ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
    if len != i
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) kept
          { «end» := len }
      ok (core.result.Result.Ok s)

/-- [nunatak_cores::import::group_of]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.group_of_loop.body
  (a : Array (Array Std.U32 256#usize) 8#usize)
  (a1 : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) (differs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × Bool) ((Array (Array Std.U32 256#usize) 6#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, differs))
  | some i =>
    let (a2, index_mut_back) ← Array.index_mut_usize t i
    let a3 ← Array.index_usize a i
    let a4 ← mldsa.ring.add_assign a2 a3
    let t1 := index_mut_back a4
    let a5 ← Array.index_usize t1 i
    let s ← lift (Array.to_slice a5)
    ct.open_slice core.marker.CopyU32 s
    let a6 ← Array.index_usize a1 i
    let s1 ← lift (Array.to_slice a6)
    ct.open_slice core.marker.CopyU32 s1
    let a7 ← Array.index_usize t1 i
    let (_, a8) ← mldsa.round.power2rounds a7
    let a9 ← mldsa.ring.lifted a8
    let a10 ← Array.index_usize a1 i
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU32 a9 a10
    ok (cont (iter1, t1, differs || b))

/-- [nunatak_cores::import::group_of]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.group_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 8#usize)
  (a1 : Array (Array Std.U32 256#usize) 8#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) (differs : Bool) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × Bool)
  := do
  loop
    (fun (iter1, t1, differs1) => nunatak_cores.import.group_of_loop.body a a1 iter1 t1
      differs1)
    (iter, t, differs)

/-- [nunatak_cores::import::group_of]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.group_of
  (profile1 : profile.Profile) (holders : Array Std.U8 64#usize)
  (parts : mldsa.encode.SecretParts) :
  Result (core.result.Result key.Group seed_engine.Abort)
  := do
  let s ← lift (Array.to_slice parts.s1)
  let i ← mldsa.ring.vector_norm s 5#usize
  let s1 ← lift (Array.to_slice parts.s2)
  let i1 ← mldsa.ring.vector_norm s1 6#usize
  let long ← mldsa.ring.larger i i1
  let i2 ← lift (core.num.U32.wrapping_sub 4#u32 long)
  let i3 ← i2 >>> 31#i32
  let b ← ct.open core.core.marker.CopyBool (i3 != 0#u32)
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let rho ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
        parts.rho
    let a := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a
    let m ← mldsa.sample.expand_a mldsa.params.Set.MlDsa65 rho
    let s2 ← lift (Array.to_slice parts.s1)
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut t)
    let s4 ← mldsa.ring.Matrix.times m s2 s3
    let t1 := to_slice_mut_back s4
    let (t2, differs) ←
      nunatak_cores.import.group_of_loop { start := 0#usize, «end» := 6#usize } parts.s2
        parts.t0 t1 false
    let a1 := Array.repeat 64#usize 0#u8
    let o ← key.Group.new profile1 holders a1 rho t2
    let r ← core.option.Option.ok_or o seed_engine.Abort.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if differs
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let a2 ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
            parts.tr
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val.tr a2
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::import::values]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.values_loop0.body
  (tags : Slice seed_engine.fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize tags i
    let s ← lift (Array.to_slice f)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::values]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.values_loop0
  (iter : core.ops.range.Range Std.Usize) (tags : Slice seed_engine.fq.F)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.values_loop0.body tags iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::values]: loop body 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.values_loop1.body
  (tags : Slice seed_engine.fq.F) (scaled : alloc.vec.Vec seed_engine.fq.F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize tags i
    let i1 ← i % key.SLOTS
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) scaled i1
    let f2 ← seed_engine.fq.F.times f f1
    let s ← lift (Array.to_slice f2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::values]: loop 1:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.values_loop1
  (iter : core.ops.range.Range Std.Usize) (tags : Slice seed_engine.fq.F)
  (scaled : alloc.vec.Vec seed_engine.fq.F) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.values_loop1.body tags scaled iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::values]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.values
  (parts : mldsa.encode.SecretParts) (tags : Slice seed_engine.fq.F) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 5#usize a
  let s1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 5#usize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a1
  let a2 := Array.repeat 256#usize 0#u32
  let a3 := Array.repeat 6#usize a2
  let s2 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 6#usize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a3
  let (a4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 5#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) s1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a4)
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32 256#usize)))
      parts.s1 { «end» := 5#usize }
  let s4 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
      core.marker.CopyU32) s s3
  let (a5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 6#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) s2
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut a5)
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32 256#usize)))
      parts.s2 { «end» := 6#usize }
  let s7 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
      core.marker.CopyU32) s5 s6
  let a6 := to_slice_mut_back s4
  let s11 := deref_mut_back a6
  let (a7, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 5#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) s11
  let (s8, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize))) a7
      ()
  let s9 ← mldsa.ring.vector_ntt s8 5#usize
  let a8 := to_slice_mut_back1 s7
  let s21 := deref_mut_back1 a8
  let (a9, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 6#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) s21
  let (s10, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize))) a9
      ()
  let s12 ← mldsa.ring.vector_ntt s10 6#usize
  let a10 := index_mut_back s9
  let s13 := deref_mut_back2 a10
  let a11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      5#usize (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) s13
  let s14 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize)))
      a11 ()
  let a12 := index_mut_back1 s12
  let s22 := deref_mut_back3 a12
  let a13 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      6#usize (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) s22
  let s15 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize)))
      a13 ()
  let scaled ← key.scaled s14 s15
  let i := Slice.len tags
  let i1 ← 22#usize * i
  let i2 ← 2816#usize + i1
  let out := alloc.vec.Vec.with_capacity Std.U32 i2
  let a14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      5#usize (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) s13
  let s16 ← lift (Array.to_slice a14)
  let s17 ← core.slice.SliceArray.as_flattened s16
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s17
  let a15 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      6#usize (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) s22
  let s18 ← lift (Array.to_slice a15)
  let s19 ← core.slice.SliceArray.as_flattened s18
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out1 s19
  let i3 := Slice.len tags
  let out3 ← nunatak_cores.import.values_loop0 { start := 0#usize, «end» := i3 } tags out2
  let i4 := Slice.len tags
  let out4 ←
    nunatak_cores.import.values_loop1 { start := 0#usize, «end» := i4 } tags scaled out3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) scaled
  ok out4

/-- [nunatak_cores::import::string]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.string
  (group : key.Group) (j : Std.Usize) («name» : Array Std.U8 64#usize)
  (tag : Slice seed_engine.fq.F) (bit_tag : Slice seed_engine.k.K)
  (points : Slice Std.U32) (bit_points : Slice seed_engine.k.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let g ← key.Group.Insts.CoreCloneClone.clone group
  let v ← nunatak_cores.import.polys points 0#usize 5#usize
  let v1 ← nunatak_cores.import.polys points 1280#usize 6#usize
  let v2 ← alloc.slice.Slice.to_vec seed_engine.fq.F.Insts.CoreCloneClone tag
  let v3 ←
    alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone bit_tag
  let i ← group.profile.n * key.SLOTS
  let v4 ← nunatak_cores.import.elements points 2816#usize i
  let v5 ←
    alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone bit_points
  let i1 ← 1#usize + group.profile.n
  let i2 ← 2816#usize * i1
  let i3 ← group.profile.n * key.SLOTS
  let v6 ← nunatak_cores.import.elements points i2 i3
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let i4 ← key.GROUP_BYTES
  let i5 ← i4 + 129#usize
  let i6 ← key.vector_bytes group.profile
  let i7 ← i5 + i6
  let v7 := alloc.vec.Vec.with_capacity Std.U8 i7
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v7
  let (v8, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let v9 ← key.Group.encode group
  let s := alloc.vec.Vec.deref v9
  let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s
  let b1 := deref_mut_back v10
  let (v11, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i8 ← lift (UScalar.cast .U8 j)
  let v12 ← alloc.vec.Vec.push v11 i8
  let b2 := deref_mut_back1 v12
  let (v13, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b2
  let s1 ← lift (Array.to_slice «name»)
  let v14 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v13 s1
  let b3 := deref_mut_back2 v14
  let (v15, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b3
  let v16 ←
    key.Share.put_vectors
      {
        group := g,
        me := j,
        s1 := v,
        s2 := v1,
        tag := v2,
        bit_tag := v3,
        tags := v4,
        bit_tags := v5,
        sigmas := v6,
        own := a,
        origin := seed_engine.keys.Origin.Run,
        setup := a1
      } v15
  let b4 := deref_mut_back3 v16
  let (v17, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b4
  let v18 ← seed_engine.hash.end (Rust.toStr "nunatak-cores/string") v17
  ok (deref_mut_back4 v18)

/-- [nunatak_cores::import::split]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.split_loop.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a3 : Array (Array Std.U32 256#usize) 6#usize)
  («name» : Array Std.U8 64#usize) (words : Std.Usize)
  (tags : alloc.vec.Vec seed_engine.fq.F)
  (bit_tags : alloc.vec.Vec seed_engine.k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (bit_points : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j * key.SLOTS
    let i1 ← j + 1#usize
    let i2 ← i1 * key.SLOTS
    let tag ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.fq.F) tags { start := i, «end» := i2 }
    let i3 ← j * words
    let i4 ← j + 1#usize
    let i5 ← i4 * words
    let bit_tag ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) bit_tags { start := i3, «end» := i5 }
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) points j
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.k.K)) bit_points j
    let s1 := alloc.vec.Vec.deref v2
    let z ←
      nunatak_cores.import.string
        {
          profile := p,
          holders := a,
          kid := a1,
          pk := v,
          tr := a2,
          a := m,
          t := a3
        } j «name» tag bit_tag s s1
    let out1 ← alloc.vec.Vec.push out z
    ok (cont (iter1, out1))

/-- [nunatak_cores::import::split]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.split_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  («name» : Array Std.U8 64#usize) (words : Std.Usize)
  (tags : alloc.vec.Vec seed_engine.fq.F)
  (bit_tags : alloc.vec.Vec seed_engine.k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (bit_points : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.split_loop.body p a a1 v a2 m a3 «name» words
      tags bit_tags points bit_points iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::split]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.split
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (t : ((Slice (alloc.vec.Vec Std.U8)) × (Array Std.U8 64#usize) × (Array
  Std.U8 64#usize))) (kept : Slice Std.U8) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) seed_engine.Abort)
  := do
  let (kems, owner, setup) := t
  let b ← profile.Profile.valid profile1
  if b
  then
    let b1 ← profile.Profile.fits profile1 terms
    if b1
    then
      let b2 ← key.lists terms kems
      if b2
      then
        let r ← nunatak_cores.import.secret_key kept
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let parts ← mldsa.encode.sk_decode mldsa.params.Set.MlDsa65 val
          let r1 ← nunatak_cores.import.group_of profile1 terms.holders parts
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s ← lift (Array.to_slice fresh)
            let s1 ← lift (Array.to_slice owner)
            let s2 ← lift (Array.to_slice setup)
            let v ← key.Group.encode val1
            let s3 := alloc.vec.Vec.deref v
            let s4 ←
              lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, val ]))
            let s5 ← seed_engine.hash.oracle (Rust.toStr "nunatak-cores/split") s4
            let «name» := Array.repeat 64#usize 0#u8
            let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
            let (s7, s8) ← mldsa.keccak.Stream.squeeze s5 s6
            let name1 := to_slice_mut_back s8
            let a ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                name1
            let s9 ← lift (Array.to_slice a)
            let a1 ← nunatak_cores.import.kid owner setup s9 val1
            let v1 ← profile.Profile.words profile1
            let words ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) v1 profile1.slots
            let i ← profile1.n * key.SLOTS
            let tags ←
              alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
                seed_engine.fq.F.ZERO i
            let i1 ← profile1.n * words
            let bit_tags ←
              alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
                seed_engine.k.K.ZERO i1
            let (s10, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut tags)
            let (s11, s12) ← nunatak_cores.import.draw_f s7 s10
            let (s13, deref_mut_back1) ←
              lift (alloc.vec.Vec.deref_mut bit_tags)
            let (s14, s15) ← nunatak_cores.import.draw_k s11 s13
            let tags1 := deref_mut_back s12
            let s16 := alloc.vec.Vec.deref tags1
            let values1 ← nunatak_cores.import.values parts s16
            let s17 := alloc.vec.Vec.deref values1
            let (points, s18) ←
              nunatak_cores.import.share_residues s17 profile1.f profile1.n s14
            let bit_tags1 := deref_mut_back1 s15
            let s19 := alloc.vec.Vec.deref bit_tags1
            let (bit_points, _) ← nunatak_cores.import.share_k s19 profile1 s18
            let out :=
              alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec
                Std.U8)) profile1.n
            let out1 ←
              nunatak_cores.import.split_loop { start := 0#usize, «end» := profile1.n }
                val1.profile val1.holders a1 val1.pk val1.tr val1.a val1.t
                name1 words tags1 bit_tags1 points bit_points out
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)
                values1
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket
                seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) tags1
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket
                seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) bit_tags1
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) points
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) bit_points
            ok (core.result.Result.Ok out1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
              (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [nunatak_cores::import::listed]: loop body 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.import.listed_loop.body
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize list i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a x
    ok (cont (iter1, out || b))

/-- [nunatak_cores::import::listed]: loop 0:
    Source: 'nunatak-cores/src/import.rs' -/
@[rust_loop]
def _root_.nunatak_cores.import.listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => nunatak_cores.import.listed_loop.body list x iter1 out1)
    (iter, out)

/-- [nunatak_cores::import::listed]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.listed
  (list : Slice (Array Std.U8 64#usize)) (x : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len list
  nunatak_cores.import.listed_loop { start := 0#usize, «end» := i } list x false

/-- [nunatak_cores::import::take]:
    Source: 'nunatak-cores/src/import.rs' -/
def _root_.nunatak_cores.import.take
  (profile1 : profile.Profile)
  (p : ((Array Std.U8 64#usize) × (Slice (Array Std.U8 64#usize))))
  (t : (seed_engine.keys.Keys × (Option (Slice Std.U8)) × (Slice (alloc.vec.Vec
  Std.U8)))) (pk : Slice Std.U8) (dealt : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (owner, stored) := p
  let (keys, dealer, kems) := t
  let o ← seed_engine.hash.whole (Rust.toStr "nunatak-cores/string") dealt
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some len =>
    let dealt1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
        { «end» := len }
    let i ← key.GROUP_BYTES
    let i1 ← i + 65#usize
    if len < i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← key.GROUP_BYTES
      let i3 ← i2 + 65#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i3 }
      ct.open_slice core.marker.CopyU8 s
      let i4 ← key.GROUP_BYTES
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i4 }
      let r ← key.Group.decode s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 ← key.GROUP_BYTES
        let i6 ← i5 + 1#usize
        let i7 ← key.GROUP_BYTES
        let i8 ← i7 + 65#usize
        let «name» ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) dealt1
            { start := i6, «end» := i8 }
        let b ←
          profile.Profile.Insts.CoreCmpPartialEqProfile.eq val.profile profile1
        let same : Bool ←
          if b
          then
            alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
              core.cmp.PartialEqU8 val.pk pk
          else ok false
        if same
        then
          let i9 ← key.GROUP_BYTES
          let i10 ← Slice.index_usize dealt1 i9
          let i11 ← lift (UScalar.cast .Usize i10)
          if i11 != keys.me
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let a ← nunatak_cores.import.kid owner keys.name «name» val
            let b1 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                val.kid a
            if b1
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let i12 ← key.GROUP_BYTES
              let i13 ← i12 + 65#usize
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  dealt1 { start := i13 }
              let a1 ← key.own_key fresh val.kid keys.me s2
              let own ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
              let a2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) own
              let i14 ← key.GROUP_BYTES
              let i15 ← i14 + 65#usize
              let s3 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  dealt1 { start := i15 }
              let r1 ← key.Share.of_vectors val keys.me a2 s3
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let b2 ← key.Share.matches val1 keys
                if b2
                then
                  let b3 ← key.recorded keys dealer kems
                  if b3
                  then
                    let b4 ← nunatak_cores.import.listed stored val1.group.kid
                    if b4
                    then ok (core.result.Result.Err seed_engine.Abort.Used)
                    else
                      if profile1.sealed
                      then
                        let (r2, share) ← key.Share.derive_own val1 keys
                        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                        match cf2 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let z ← seed_engine.keys.Keys.digest keys
                          let a3 ←
                            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                              (Array.Insts.ZeroizeZeroize 64#usize
                              (zeroize.Zeroize.Blanket
                              U8.Insts.ZeroizeDefaultIsZeroes)) z
                          let s4 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFullSlice
                              Std.U8)) a3 ()
                          let share1 ←
                            key.Share.bind share (seed_engine.keys.Origin.Dealt
                              owner) s4
                          ok (core.result.Result.Ok share1)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            key.Share (core.convert.FromSame seed_engine.Abort)
                            residual
                      else
                        let z ← seed_engine.keys.Keys.digest keys
                        let a3 ←
                          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                            (Array.Insts.ZeroizeZeroize 64#usize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) z
                        let s4 ←
                          core.array.Array.index (core.ops.index.IndexSlice
                            (core.slice.index.SliceIndexRangeFullSlice Std.U8))
                            a3 ()
                        let share ←
                          key.Share.bind val1 (seed_engine.keys.Origin.Dealt
                            owner) s4
                        ok (core.result.Result.Ok share)
                  else ok (core.result.Result.Err seed_engine.Abort.Order)
                else ok (core.result.Result.Err seed_engine.Abort.Order)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.Share (core.convert.FromSame seed_engine.Abort) residual
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual

end nunatak_cores
