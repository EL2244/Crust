-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.CoreSrcArrayEquality
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::dealer::kid]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.kid
  (dealer1 : Array Std.U8 64#usize) (group : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice dealer1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, group ]))
  seed_engine.hash.digest (Rust.toStr "serac/dealt") s1

/-- [serac::dealer::horner]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.horner_loop.body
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

/-- [serac::dealer::horner]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.horner_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32) (x : Std.U32)
  (next : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, row1) => dealer.horner_loop.body x next iter1 row1)
    (iter, row)

/-- [serac::dealer::horner]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.horner
  (row : Slice Std.U32) (x : Std.U32) (next : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len row
  dealer.horner_loop { start := 0#usize, «end» := i } row x next

/-- [serac::dealer::share_q]: loop body 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_q_loop0_loop0.body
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
    let s2 ← dealer.horner s i1 s1
    let v1 := deref_mut_back s2
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [serac::dealer::share_q]: loop 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_q_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => dealer.share_q_loop0_loop0.body next iter1 out1)
    (iter, out)

/-- [serac::dealer::share_q]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_q_loop0.body
  (values : Slice Std.U32) (f : Std.Usize) (n : Std.Usize)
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
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 values
        let next2 := deref_mut_back s3
        ok (s, next2)
    let out1 ←
      dealer.share_q_loop0_loop0 { start := 0#usize, «end» := n } out next1
    ok (cont (iter1, s1, out1, next1))

/-- [serac::dealer::share_q]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_q_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (f : Std.Usize) (n : Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (next : alloc.vec.Vec Std.U32)
  :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, s1, out1, next1) => dealer.share_q_loop0.body values f n iter1
      s1 out1 next1)
    (iter, s, out, next)

/-- [serac::dealer::share_q]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.share_q
  (values : Slice Std.U32) (f : Std.Usize) (n : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream)
  := do
  let i := Slice.len values
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) v n
  let i1 := Slice.len values
  let next ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← f + 1#usize
  let (s1, out1, next1) ←
    dealer.share_q_loop0 { start := 0#usize, «end» := i2 } values f n s out
      next
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) next1
  ok (out1, s1)

/-- [serac::dealer::horner_p]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.horner_p_loop.body
  (i : Std.Usize) (next : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize out j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← lift (UScalar.cast .U64 j)
    let i3 ← i2 + 1#u64
    let i4 ← seed_engine.prime.mul i1 i3
    let i5 ← seed_engine.prime.add i4 next
    let (v1, index_mut_back) ← Slice.index_mut_usize out j
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i
    let v2 := index_mut_back1 i5
    let s := index_mut_back v2
    ok (cont (iter1, s))

/-- [serac::dealer::horner_p]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.horner_p_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U64))
  (i : Std.Usize) (next : Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => dealer.horner_p_loop.body i next iter1 out1)
    (iter, out)

/-- [serac::dealer::horner_p]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.horner_p
  (out : Slice (alloc.vec.Vec Std.U64)) (i : Std.Usize) (next : Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  let i1 := Slice.len out
  dealer.horner_p_loop { start := 0#usize, «end» := i1 } out i next

/-- [serac::dealer::share_p]: loop body 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_p_loop0_loop0.body
  (values : Slice Std.U64) (f : Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some i =>
    let (s1, next) ←
      if d < f
      then do
           let (next1, s2) ← seed_engine.prime.draw s
           ok (s2, next1)
      else do
           let next1 ← Slice.index_usize values i
           ok (s, next1)
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s3 ← dealer.horner_p s2 i next
    let out1 := deref_mut_back s3
    ok (cont (iter1, s1, out1))

/-- [serac::dealer::share_p]: loop 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_p_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64)
  (f : Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (d : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, s1, out1) => dealer.share_p_loop0_loop0.body values f d iter1
      s1 out1)
    (iter, s, out)

/-- [serac::dealer::share_p]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_p_loop0.body
  (values : Slice Std.U64) (f : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, s))
  | some d =>
    let i := Slice.len values
    let (s1, out1) ←
      dealer.share_p_loop0_loop0 { start := 0#usize, «end» := i } values f s
        out d
    ok (cont (iter1, s1, out1))

/-- [serac::dealer::share_p]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_p_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64)
  (f : Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, out1) => dealer.share_p_loop0.body values f iter1 s1 out1)
    (iter, s, out)

/-- [serac::dealer::share_p]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.share_p
  (values : Slice Std.U64) (f : Std.Usize) (n : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × mldsa.keccak.Stream)
  := do
  let i := Slice.len values
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v n
  let i1 ← f + 1#usize
  dealer.share_p_loop0 { start := 0#usize, «end» := i1 } values f s out

/-- [serac::dealer::horner_k]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.horner_k_loop.body
  (e : seed_engine.small.Small) (i : Std.Usize) (next : seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    seed_engine.k.K))) (Slice (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize out j
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let i1 ← lift (UScalar.cast .U8 j)
    let i2 ← i1 + 1#u8
    let k1 ← seed_engine.k.K.embed e i2
    let k2 ← seed_engine.k.K.times k k1
    let k3 ← seed_engine.k.K.plus k2 next
    let (v1, index_mut_back) ← Slice.index_mut_usize out j
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v1 i
    let v2 := index_mut_back1 k3
    let s := index_mut_back v2
    ok (cont (iter1, s))

/-- [serac::dealer::horner_k]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.horner_k_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec seed_engine.k.K)) (e : seed_engine.small.Small)
  (i : Std.Usize) (next : seed_engine.k.K) :
  Result (Slice (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, out1) => dealer.horner_k_loop.body e i next iter1 out1)
    (iter, out)

/-- [serac::dealer::horner_k]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.horner_k
  (out : Slice (alloc.vec.Vec seed_engine.k.K)) (e : seed_engine.small.Small)
  (i : Std.Usize) (next : seed_engine.k.K) :
  Result (Slice (alloc.vec.Vec seed_engine.k.K))
  := do
  let i1 := Slice.len out
  dealer.horner_k_loop { start := 0#usize, «end» := i1 } out e i next

/-- [serac::dealer::share_k]: loop body 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_k_loop0_loop0.body
  (values : Slice seed_engine.k.K) (i : Std.Usize)
  (e : seed_engine.small.Small) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))) (mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some i1 =>
    let (s1, next) ←
      if d < i
      then do
           let (next1, s2) ← seed_engine.k.K.draw s
           ok (s2, next1)
      else do
           let next1 ← Slice.index_usize values i1
           ok (s, next1)
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s3 ← dealer.horner_k s2 e i1 next
    let out1 := deref_mut_back s3
    ok (cont (iter1, s1, out1))

/-- [serac::dealer::share_k]: loop 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_k_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice seed_engine.k.K)
  (i : Std.Usize) (s : mldsa.keccak.Stream) (e : seed_engine.small.Small)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) (d : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.k.K)))
  := do
  loop
    (fun (iter1, s1, out1) => dealer.share_k_loop0_loop0.body values i e d
      iter1 s1 out1)
    (iter, s, out)

/-- [serac::dealer::share_k]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_k_loop0.body
  (values : Slice seed_engine.k.K) (i : Std.Usize)
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))) ((alloc.vec.Vec
    (alloc.vec.Vec seed_engine.k.K)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, s))
  | some d =>
    let i1 := Slice.len values
    let (s1, out1) ←
      dealer.share_k_loop0_loop0 { start := 0#usize, «end» := i1 } values i s e
        out d
    ok (cont (iter1, s1, out1))

/-- [serac::dealer::share_k]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_k_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice seed_engine.k.K)
  (i : Std.Usize) (s : mldsa.keccak.Stream) (e : seed_engine.small.Small)
  (out : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, out1) => dealer.share_k_loop0.body values i e iter1 s1
      out1)
    (iter, s, out)

/-- [serac::dealer::share_k]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.share_k
  (values : Slice seed_engine.k.K) (p : profile.Profile)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) ×
    mldsa.keccak.Stream)
  := do
  let e ← nunatak_cores.profile.Profile.small p.cores
  let i := Slice.len values
  let v ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      seed_engine.k.K.Insts.CoreCloneClone) v p.cores.n
  let i1 ← p.cores.f + 1#usize
  dealer.share_k_loop0 { start := 0#usize, «end» := i1 } values p.cores.f s e
    out

/-- [serac::dealer::coordinates]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.coordinates_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (next : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Slice.index_usize bytes i11
    let i13 ← lift (UScalar.cast .U64 i12)
    let i14 ← lift (i13 &&& 1#u64)
    let i15 ← i14 <<< 16#i32
    let i16 ← lift (i9 ||| i15)
    let s ← Slice.update next i i16
    ok (cont (iter1, s))

/-- [serac::dealer::coordinates]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.coordinates_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (next : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, next1) => dealer.coordinates_loop.body bytes iter1 next1)
    (iter, next)

/-- [serac::dealer::coordinates]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.coordinates
  (bytes : Slice Std.U8) (next : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len next
  dealer.coordinates_loop { start := 0#usize, «end» := i } bytes next

/-- [serac::dealer::horner_ring]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.horner_ring_loop.body
  (e : seed_engine.small.Small) (slot : Std.U8) (next : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U64))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let sum ← alloc.slice.Slice.to_vec core.clone.CloneU64 next
    let i ← lift (UScalar.cast .U8 j)
    let i1 ← i + 1#u8
    let a ← seed_engine.gr.lift i1
    let a1 ← seed_engine.gr.lift slot
    let x ← seed_engine.gr.sub a a1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let v ← Slice.index_usize out j
    let s1 := alloc.vec.Vec.deref v
    let s2 ← seed_engine.gr.add_scaled e s s1 x 17#usize
    let sum1 := deref_mut_back s2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum1)
    let s4 ← seed_engine.lifts.cut s3 17#usize
    let (v1, index_mut_back) ← Slice.index_mut_usize out j
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v1
    let sum2 := deref_mut_back1 s4
    let out1 := index_mut_back v2
    let (v3, index_mut_back1) ← Slice.index_mut_usize out1 j
    let out2 := index_mut_back1 v3
    let s5 ← Slice.update out2 j sum2
    ok (cont (iter1, s5))

/-- [serac::dealer::horner_ring]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.horner_ring_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U64))
  (e : seed_engine.small.Small) (slot : Std.U8) (next : Slice Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => dealer.horner_ring_loop.body e slot next iter1 out1)
    (iter, out)

/-- [serac::dealer::horner_ring]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.horner_ring
  (out : Slice (alloc.vec.Vec Std.U64)) (e : seed_engine.small.Small)
  (slot : Std.U8) (next : Slice Std.U64) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len out
  dealer.horner_ring_loop { start := 0#usize, «end» := i } out e slot next

/-- [serac::dealer::share_ring]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.share_ring_loop.body
  (values : Slice Std.U64) (f : nunatak_cores.profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) («at» : Std.Usize)
  (i9 : Std.Usize) (i10 : Std.U8) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (next : alloc.vec.Vec Std.U64)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U8)) (mldsa.keccak.Stream × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out, next, bytes))
  | some d =>
    let (s1, next1, bytes1) ←
      if d < i1
      then
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
        let (s3, s4) ← mldsa.keccak.Stream.squeeze s s2
        let bytes2 := deref_mut_back s4
        let s5 := alloc.vec.Vec.deref bytes2
        let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut next)
        let s7 ← dealer.coordinates s5 s6
        let next2 := deref_mut_back1 s7
        ok (s3, next2, bytes2)
      else
        do
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
        let s3 ← core.slice.Slice.fill core.clone.CloneU64 s2 0#u64
        let next2 := deref_mut_back s3
        let (s4, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U64) next2 { «end» := count }
        let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s4 values
        let next3 := index_mut_back s5
        ok (s, next3, bytes)
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i11 ←
      nunatak_cores.profile.Profile.slot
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
        } «at»
    let s3 := alloc.vec.Vec.deref next1
    let s4 ← dealer.horner_ring s2 { m := i9, low := i10 } i11 s3
    let out1 := deref_mut_back s4
    ok (cont (iter1, s1, out1, next1, bytes1))

/-- [serac::dealer::share_ring]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.share_ring_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64)
  (f : nunatak_cores.profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) («at» : Std.Usize) (s : mldsa.keccak.Stream)
  (i9 : Std.Usize) (i10 : Std.U8) (count : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (next : alloc.vec.Vec Std.U64)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, s1, out1, next1, bytes1) => dealer.share_ring_loop.body values
      f i i1 i2 i3 i4 i5 i6 a i7 i8 b «at» i9 i10 count iter1 s1 out1 next1
      bytes1)
    (iter, s, out, next, bytes)

/-- [serac::dealer::share_ring]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.share_ring
  (values : Slice Std.U64) (p : profile.Profile) («at» : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × mldsa.keccak.Stream)
  := do
  let e ← nunatak_cores.profile.Profile.small p.cores
  let count := Slice.len values
  let i ← e.m * count
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      p.cores.n
  let i1 ← e.m * count
  let next ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := alloc.vec.Vec.len next
  let i3 ← 3#usize * i2
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let i4 ← p.cores.f + 1#usize
  let (s1, out1, next1, bytes1) ←
    dealer.share_ring_loop { start := 0#usize, «end» := i4 } values
      p.cores.form p.cores.n p.cores.f p.cores.stages p.cores.nonce_digits
      p.cores.block_digits p.cores.middle p.cores.cell_bits p.cores.masks
      p.cores.slots p.cores.approvers p.cores.sealed «at» s e.m e.low count out
      next bytes
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) next1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (out1, s1)

/-- [serac::dealer::elements]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.elements_loop.body
  (values : Slice Std.U32) («at» : Std.Usize)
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
        Std.U32) values { start := i2, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a := to_slice_mut_back s2
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [serac::dealer::elements]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.elements_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  («at» : Std.Usize) (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => dealer.elements_loop.body values «at» iter1 out1)
    (iter, out)

/-- [serac::dealer::elements]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.elements
  (values : Slice Std.U32) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let out ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO count
  dealer.elements_loop { start := 0#usize, «end» := count } values «at» out

/-- [serac::dealer::small]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.small_loop.body
  (s : mldsa.keccak.Stream) (b : Array Std.U8 1#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U8 1#usize))
    (mldsa.keccak.Stream × (Array Std.U8 1#usize)))
  := do
  let i ← Array.index_usize b 0#usize
  let i1 ← lift (i &&& 15#u8)
  let b1 ← ct.open core.core.marker.CopyBool (i1 < 9#u8)
  if b1
  then ok (done (s, b))
  else
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let b2 := to_slice_mut_back s3
    ok (cont (s2, b2))

/-- [serac::dealer::small]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.small_loop
  (s : mldsa.keccak.Stream) (b : Array Std.U8 1#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U8 1#usize))
  := do
  loop
    (fun (s1, b1) => dealer.small_loop.body s1 b1)
    (s, b)

/-- [serac::dealer::small]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.small
  (s : mldsa.keccak.Stream) : Result (Std.I32 × mldsa.keccak.Stream) := do
  let (s1, b) ← dealer.small_loop s (Array.make 1#usize [ 15#u8 ])
  let i ← Array.index_usize b 0#usize
  let i1 ← lift (i &&& 15#u8)
  let i2 ← lift (UScalar.hcast .I32 i1)
  let i3 ← lift (core.num.I32.wrapping_sub 4#i32 i2)
  ok (i3, s1)

/-- [serac::dealer::smalls]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.smalls_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice (Array Std.I32 256#usize))) (mldsa.keccak.Stream × (Slice (Array
    Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some l =>
    let (i, s1) ← dealer.small s
    let i1 ← l / 256#usize
    let i2 ← l % 256#usize
    let (a, index_mut_back) ← Slice.index_mut_usize out i1
    let a1 ← Array.update a i2 i
    let s2 := index_mut_back a1
    ok (cont (iter1, s1, s2))

/-- [serac::dealer::smalls]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.smalls_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, s1, out1) => dealer.smalls_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [serac::dealer::smalls]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.smalls
  (s : mldsa.keccak.Stream) (out : Slice (Array Std.I32 256#usize)) :
  Result (mldsa.keccak.Stream × (Slice (Array Std.I32 256#usize)))
  := do
  let i := Slice.len out
  let i1 ← 256#usize * i
  dealer.smalls_loop { start := 0#usize, «end» := i1 } s out

/-- [serac::dealer::lift]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.lift_loop.body
  («from» : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize «from» i
    let a1 ← mldsa.ring.lifted a
    let s ← Slice.update out i a1
    ok (cont (iter1, s))

/-- [serac::dealer::lift]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.lift_loop
  (iter : core.ops.range.Range Std.Usize)
  («from» : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => dealer.lift_loop.body «from» iter1 out1)
    (iter, out)

/-- [serac::dealer::lift]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.lift
  («from» : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len out
  dealer.lift_loop { start := 0#usize, «end» := i } «from» out

/-- [serac::dealer::draw_f]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.draw_f_loop.body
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

/-- [serac::dealer::draw_f]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.draw_f_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice seed_engine.fq.F) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.fq.F))
  := do
  loop
    (fun (iter1, s1, out1) => dealer.draw_f_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [serac::dealer::draw_f]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.draw_f
  (s : mldsa.keccak.Stream) (out : Slice seed_engine.fq.F) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.fq.F))
  := do
  let i := Slice.len out
  dealer.draw_f_loop { start := 0#usize, «end» := i } s out

/-- [serac::dealer::draw_k]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.draw_k_loop.body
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

/-- [serac::dealer::draw_k]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.draw_k_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  loop
    (fun (iter1, s1, out1) => dealer.draw_k_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [serac::dealer::draw_k]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.draw_k
  (s : mldsa.keccak.Stream) (out : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  let i := Slice.len out
  dealer.draw_k_loop { start := 0#usize, «end» := i } s out

/-- [serac::dealer::polys]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.polys_loop.body
  (values : Slice Std.U32) («at» : Std.Usize)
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
        Std.U32) values { start := i2, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [serac::dealer::polys]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.polys_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => dealer.polys_loop.body values «at» iter1 out1)
    (iter, out)

/-- [serac::dealer::polys]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.polys
  (values : Slice Std.U32) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      count
  dealer.polys_loop { start := 0#usize, «end» := count } values «at» out

/-- [serac::dealer::string]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.string
  (group : key.Group) (j : Std.Usize)
  (tag : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (points : Slice Std.U32) (bit_points : alloc.vec.Vec seed_engine.k.K)
  (gamma : alloc.vec.Vec Std.U64)
  (ring : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let keyed ← key.tagged group.profile
  let g ← key.Group.Insts.CoreCloneClone.clone group
  let a := Array.repeat 32#usize 0#u8
  let v ← dealer.polys points 0#usize 5#usize
  let v1 ← dealer.polys points profile.NONCE 6#usize
  let i ← keyed * nunatak_cores.key.SLOTS
  let v2 ← dealer.elements points 2816#usize i
  let i1 ← 1#usize + keyed
  let i2 ← 2816#usize * i1
  let i3 ← keyed * nunatak_cores.key.SLOTS
  let v3 ← dealer.elements points i2 i3
  let a1 := Array.repeat 64#usize 0#u8
  let i4 ←
    key.Share.stored_bytes
      {
        group := g,
        me := j,
        own := a,
        s1 := v,
        s2 := v1,
        ring,
        gamma,
        tag,
        tags := (v2, bit_points),
        sigmas := v3,
        origin := seed_engine.keys.Origin.Run,
        keys := a1
      }
  let v4 := alloc.vec.Vec.with_capacity Std.U8 i4
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v4
  let (v5, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let v6 ← key.Group.encode group
  let s := alloc.vec.Vec.deref v6
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s
  let b1 := deref_mut_back v7
  let (v8, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i5 ← lift (UScalar.cast .U8 j)
  let v9 ← alloc.vec.Vec.push v8 i5
  let b2 := deref_mut_back1 v9
  let (v10, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b2
  let v11 ←
    key.Share.put_vectors
      {
        group := g,
        me := j,
        own := a,
        s1 := v,
        s2 := v1,
        ring,
        gamma,
        tag,
        tags := (v2, bit_points),
        sigmas := v3,
        origin := seed_engine.keys.Origin.Run,
        keys := a1
      } v10
  let b3 := deref_mut_back2 v11
  let (v12, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b3
  let v13 ← seed_engine.hash.end (Rust.toStr "serac/string") v12
  ok (deref_mut_back3 v13)

/-- [serac::dealer::ring_of]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.ring_of_loop.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rings : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, rings))
  | some «at» =>
    let (v, index_mut_back) ← Slice.index_mut_usize rings «at»
    let (v1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v j
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let out1 ← alloc.vec.Vec.push out v2
    let v4 := index_mut_back1 v3
    let s := index_mut_back v4
    ok (cont (iter1, s, out1))

/-- [serac::dealer::ring_of]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.ring_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (rings : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (j : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))))
  := do
  loop
    (fun (iter1, rings1, out1) => dealer.ring_of_loop.body j iter1 rings1 out1)
    (iter, rings, out)

/-- [serac::dealer::ring_of]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.ring_of
  (rings : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (j : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (Slice (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))))
  := do
  let i := Slice.len rings
  dealer.ring_of_loop { start := 0#usize, «end» := i } rings j
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))

/-- [serac::dealer::values_wide]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.values_wide_loop0.body
  (first : Array (Array Std.I32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (plain : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plain)
  | some l =>
    let i ← l / 256#usize
    let i1 ← l % 256#usize
    let a ← Array.index_usize first i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (IScalar.hcast .U64 i2)
    let i4 ← seed_engine.gr.mask 17#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        plain l
    let i5 ← lift (i3 &&& i4)
    let plain1 := index_mut_back i5
    ok (cont (iter1, plain1))

/-- [serac::dealer::values_wide]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.values_wide_loop0
  (iter : core.ops.range.Range Std.Usize)
  (first : Array (Array Std.I32 256#usize) 5#usize)
  (plain : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, plain1) => dealer.values_wide_loop0.body first iter1 plain1)
    (iter, plain)

/-- [serac::dealer::values_wide]: loop body 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.values_wide_loop1.body
  (gamma : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let i1 ← Array.index_usize gamma i
    let i2 ← seed_engine.prime.P
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let i5 ← lift (IScalar.hcast .U128 i4)
    let i6 ← seed_engine.prime.reduce i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        high i
    let high1 := index_mut_back i6
    ok (cont (iter1, high1))

/-- [serac::dealer::values_wide]: loop 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.values_wide_loop1
  (iter : core.ops.range.Range Std.Usize) (gamma : Array Std.I64 128#usize)
  (high : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, high1) => dealer.values_wide_loop1.body gamma iter1 high1)
    (iter, high)

/-- [serac::dealer::values_wide]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.values_wide
  (first : Array (Array Std.I32 256#usize) 5#usize)
  (gamma : Array Std.I64 128#usize) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  let plain ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.NONCE
  let high ← alloc.vec.from_elem core.clone.CloneU64 0#u64 deposits.GAMMA
  let plain1 ←
    dealer.values_wide_loop0 { start := 0#usize, «end» := profile.NONCE } first
      plain
  let high1 ←
    dealer.values_wide_loop1 { start := 0#usize, «end» := deposits.GAMMA }
      gamma high
  ok (plain1, high1)

/-- [serac::dealer::values_q]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.values_q_loop0.body
  (tags : Slice seed_engine.fq.F) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let f ← Slice.index_usize tags i
    let s ← lift (Array.to_slice f)
    let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values s
    ok (cont (iter1, values1))

/-- [serac::dealer::values_q]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.values_q_loop0
  (iter : core.ops.range.Range Std.Usize) (tags : Slice seed_engine.fq.F)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => dealer.values_q_loop0.body tags iter1 values1)
    (iter, values)

/-- [serac::dealer::values_q]: loop body 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.values_q_loop1.body
  (s2 : Array (Array Std.U32 256#usize) 6#usize)
  (tags : Slice seed_engine.fq.F) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let a := Array.repeat 256#usize 0#u32
    let a1 := Array.repeat 5#usize a
    let s ← lift (Array.to_slice a1)
    let s1 ← lift (Array.to_slice s2)
    let i1 ← i % nunatak_cores.key.SLOTS
    let f ← nunatak_cores.key.slot s s1 i1
    let i2 ← mldsa.ring.Q - 16#u32
    let x ← seed_engine.fq.F.scale f i2
    let f1 ← Slice.index_usize tags i
    let f2 ← seed_engine.fq.F.times f1 x
    let s3 ← lift (Array.to_slice f2)
    let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values s3
    ok (cont (iter1, values1))

/-- [serac::dealer::values_q]: loop 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.values_q_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s2 : Array (Array Std.U32 256#usize) 6#usize)
  (tags : Slice seed_engine.fq.F) (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => dealer.values_q_loop1.body s2 tags iter1 values1)
    (iter, values)

/-- [serac::dealer::values_q]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.values_q
  (s1 : Array (Array Std.U32 256#usize) 5#usize)
  (s2 : Array (Array Std.U32 256#usize) 6#usize)
  (tags : Slice seed_engine.fq.F) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len tags
  let i1 ← 22#usize * i
  let i2 ← 2816#usize + i1
  let values := alloc.vec.Vec.with_capacity Std.U32 i2
  let s ← lift (Array.to_slice s1)
  let s3 ← core.slice.SliceArray.as_flattened s
  let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values s3
  let s4 ← lift (Array.to_slice s2)
  let s5 ← core.slice.SliceArray.as_flattened s4
  let values2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values1 s5
  let i3 := Slice.len tags
  let values3 ←
    dealer.values_q_loop0 { start := 0#usize, «end» := i3 } tags values2
  let i4 := Slice.len tags
  dealer.values_q_loop1 { start := 0#usize, «end» := i4 } s2 tags values3

/-- [serac::dealer::strings]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.strings_loop0.body
  (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (f : nunatak_cores.profile.Form) (n : Std.Usize) (f1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (b1 : Bool) (plain : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (rings : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
    (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, rings))
  | some «at» =>
    let s1 := alloc.vec.Vec.deref plain
    let (v, s2) ←
      dealer.share_ring s1
        {
          kind := k,
          t := i,
          scale := i1,
          cores :=
            {
              form := f,
              n,
              f := f1,
              stages := i2,
              nonce_digits := i3,
              block_digits := i4,
              middle := i5,
              cell_bits := i6,
              masks := a,
              slots := i7,
              approvers := i8,
              sealed := b
            },
          sealed := b1
        } «at» s
    let rings1 ← alloc.vec.Vec.push rings v
    ok (cont (iter1, s2, rings1))

/-- [serac::dealer::strings]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.strings_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (f : nunatak_cores.profile.Form) (n : Std.Usize) (f1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a : Array Std.Usize 4#usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (b : Bool) (b1 : Bool) (plain : alloc.vec.Vec Std.U64)
  (rings : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  loop
    (fun (iter1, s1, rings1) => dealer.strings_loop0.body k i i1 f n f1 i2 i3
      i4 i5 i6 a i7 i8 b b1 plain iter1 s1 rings1)
    (iter, s, rings)

/-- [serac::dealer::strings]: loop body 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.strings_loop1.body
  (k : profile.Kind) (i : Std.Usize) (i1 : Std.Usize)
  (f : nunatak_cores.profile.Form) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (a : Array Std.Usize 4#usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (b : Bool) (b1 : Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a5 : Array Std.U8 64#usize)
  (tags : alloc.vec.Vec seed_engine.fq.F)
  (bit_tags : alloc.vec.Vec seed_engine.k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bit_points : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (high_points : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (rings : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.k.K)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))
    × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i11 ← each * j
    let i12 ← i11 * nunatak_cores.key.SLOTS
    let i13 ← j + 1#usize
    let i14 ← each * i13
    let i15 ← i14 * nunatak_cores.key.SLOTS
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.fq.F) tags { start := i12, «end» := i15 }
    let v1 ← alloc.slice.Slice.to_vec seed_engine.fq.F.Insts.CoreCloneClone s
    let i16 ← each * j
    let i17 ← i16 * key.WORDS
    let i18 ← j + 1#usize
    let i19 ← each * i18
    let i20 ← i19 * key.WORDS
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) bit_tags { start := i17, «end» := i20 }
    let v2 ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s1
    let (v3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.k.K)) bit_points j
    let (bits, v4) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault seed_engine.k.K) v3
    let (v5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) high_points j
    let (high, v6) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v5
    let v7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) points j
    let s2 := alloc.vec.Vec.deref v7
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rings)
    let (v8, s4) ← dealer.ring_of s3 j
    let z ←
      dealer.string
        {
          profile :=
            {
              kind := k,
              t := i,
              scale := i1,
              cores :=
                {
                  form := f,
                  n := i2,
                  f := i3,
                  stages := i4,
                  nonce_digits := i5,
                  block_digits := i6,
                  middle := i7,
                  cell_bits := i8,
                  masks := a,
                  slots := i9,
                  approvers := i10,
                  sealed := b
                },
              sealed := b1
            },
          holders := a1,
          setup := a2,
          kid := a3,
          pk := v,
          t := a4,
          a := m,
          tr := a5
        } j (v1, v2) s2 bits high v8
    let out1 ← alloc.vec.Vec.push out z
    let rings1 := deref_mut_back s4
    let high_points1 := index_mut_back1 v6
    let bit_points1 := index_mut_back v4
    ok (cont (iter1, bit_points1, high_points1, rings1, out1))

/-- [serac::dealer::strings]: loop 1:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.strings_loop1
  (iter : core.ops.range.Range Std.Usize) (k : profile.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (f : nunatak_cores.profile.Form) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i9 : Std.Usize) (i10 : Std.Usize) (b : Bool) (b1 : Bool)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a5 : Array Std.U8 64#usize) (tags : alloc.vec.Vec seed_engine.fq.F)
  (bit_tags : alloc.vec.Vec seed_engine.k.K)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (bit_points : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K))
  (high_points : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (rings : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (each : Std.Usize) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, bit_points1, high_points1, rings1, out1) =>
      dealer.strings_loop1.body k i i1 f i2 i3 i4 i5 i6 i7 i8 a i9 i10 b b1 a1
      a2 a3 v a4 m a5 tags bit_tags points each iter1 bit_points1 high_points1
      rings1 out1)
    (iter, bit_points, high_points, rings, out)

/-- [serac::dealer::strings]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.strings
  (group : key.Group) (first : Array (Array Std.I32 256#usize) 5#usize)
  (gamma : Array Std.I64 128#usize)
  (s1 : Array (Array Std.U32 256#usize) 5#usize)
  (s2 : Array (Array Std.U32 256#usize) 6#usize) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) ×
    mldsa.keccak.Stream)
  := do
  let keyed ← key.tagged group.profile
  let i ← keyed * nunatak_cores.key.SLOTS
  let tags ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO i
  let i1 ← keyed * key.WORDS
  let bit_tags ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i1
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut tags)
  let (s4, s5) ← dealer.draw_f s s3
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut bit_tags)
  let (s7, s8) ← dealer.draw_k s4 s6
  let tags1 := deref_mut_back s5
  let s9 := alloc.vec.Vec.deref tags1
  let values ← dealer.values_q s1 s2 s9
  let (plain, high) ← dealer.values_wide first gamma
  let s10 := alloc.vec.Vec.deref values
  let (points, s11) ←
    dealer.share_q s10 group.profile.cores.f group.profile.cores.n s7
  let bit_tags1 := deref_mut_back1 s8
  let s12 := alloc.vec.Vec.deref bit_tags1
  let (bit_points, s13) ← dealer.share_k s12 group.profile s11
  let s14 := alloc.vec.Vec.deref high
  let (high_points, s15) ←
    dealer.share_p s14 group.profile.cores.f group.profile.cores.n s13
  let (s16, rings) ←
    dealer.strings_loop0
      { start := 0#usize, «end» := group.profile.cores.slots } s15
      group.profile.kind group.profile.t group.profile.scale
      group.profile.cores.form group.profile.cores.n group.profile.cores.f
      group.profile.cores.stages group.profile.cores.nonce_digits
      group.profile.cores.block_digits group.profile.cores.middle
      group.profile.cores.cell_bits group.profile.cores.masks
      group.profile.cores.slots group.profile.cores.approvers
      group.profile.cores.sealed group.profile.sealed plain (alloc.vec.Vec.new
      (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  let each ← lift (UScalar.cast_fromBool .Usize (keyed > 0#usize))
  let out ←
    dealer.strings_loop1 { start := 0#usize, «end» := group.profile.cores.n }
      group.profile.kind group.profile.t group.profile.scale
      group.profile.cores.form group.profile.cores.n group.profile.cores.f
      group.profile.cores.stages group.profile.cores.nonce_digits
      group.profile.cores.block_digits group.profile.cores.middle
      group.profile.cores.cell_bits group.profile.cores.masks
      group.profile.cores.slots group.profile.cores.approvers
      group.profile.cores.sealed group.profile.sealed group.holders group.setup
      group.kid group.pk group.t group.a group.tr tags1 bit_tags1 points
      bit_points high_points rings (alloc.vec.Vec.new (zeroize.Zeroizing
      (alloc.vec.Vec Std.U8))) each
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) values
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) tags1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) bit_tags1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) plain
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) high
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) points
  ok (out, s16)

/-- [serac::dealer::group_of]: loop body 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop_body]
def _root_.serac.dealer.group_of_loop.body
  (s2 : Array (Array Std.U32 256#usize) 6#usize)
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
    let a1 ← Array.index_usize s2 i
    let a2 ← mldsa.ring.add_assign a a1
    let t1 := index_mut_back a2
    let a3 ← Array.index_usize t1 i
    let s ← lift (Array.to_slice a3)
    ct.open_slice core.marker.CopyU32 s
    ok (cont (iter1, t1))

/-- [serac::dealer::group_of]: loop 0:
    Source: 'serac/src/dealer.rs' -/
@[rust_loop]
def _root_.serac.dealer.group_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (s2 : Array (Array Std.U32 256#usize) 6#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => dealer.group_of_loop.body s2 iter1 t1)
    (iter, t)

/-- [serac::dealer::group_of]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.group_of
  (p : profile.Profile) (holders : Array Std.U8 64#usize)
  (setup : Array Std.U8 64#usize)
  (s1 : Array (Array Std.U32 256#usize) 5#usize)
  (s2 : Array (Array Std.U32 256#usize) 6#usize) (s : mldsa.keccak.Stream) :
  Result ((core.result.Result key.Group seed_engine.Abort) ×
    mldsa.keccak.Stream)
  := do
  let rho := Array.repeat 32#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s s3
  let rho1 := to_slice_mut_back s5
  let a ← ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) rho1
  let (a1, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 a
  if whole
  then
    let a2 := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a2
    let salt := Array.repeat 64#usize 0#u8
    let s6 ← lift (Array.to_slice s1)
    let (s7, to_slice_mut_back1) ← lift (Array.to_slice_mut t)
    let s8 ← mldsa.ring.Matrix.times a1 s6 s7
    let t1 := to_slice_mut_back1 s8
    let t2 ← dealer.group_of_loop { start := 0#usize, «end» := 6#usize } s2 t1
    let (s9, to_slice_mut_back2) ← lift (Array.to_slice_mut salt)
    let (s10, s11) ← mldsa.keccak.Stream.squeeze s4 s9
    let salt1 := to_slice_mut_back2 s11
    let a3 ←
      ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) salt1
    let a4 ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) rho1
    let o ← key.Group.new p (Array.make 3#usize [ holders, setup, a3 ]) a4 t2
    let r ← core.option.Option.ok_or o seed_engine.Abort.Test
    ok (r, s10)
  else ok (core.result.Result.Err seed_engine.Abort.Test, s4)

/-- [serac::dealer::dealt]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.dealt
  (p : profile.Profile) (holders : Array Std.U8 64#usize)
  (setup : Array Std.U8 64#usize) (dealer1 : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) seed_engine.Abort)
  := do
  let s ← lift (Array.to_slice fresh)
  let a ← profile.Profile.encode p
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice holders)
  let s3 ← lift (Array.to_slice setup)
  let s4 ← lift (Array.to_slice dealer1)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let s6 ← seed_engine.hash.oracle (Rust.toStr "serac/deal") s5
  let a1 := Array.repeat 256#usize 0#i32
  let first := Array.repeat 5#usize a1
  let a2 := Array.repeat 256#usize 0#i32
  let second := Array.repeat 6#usize a2
  let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut first)
  let (s8, s9) ← dealer.smalls s6 s7
  let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut second)
  let (s11, s12) ← dealer.smalls s8 s10
  let first1 := to_slice_mut_back s9
  let s13 ← lift (Array.to_slice first1)
  let gamma ← key.correlation s13
  let b ← key.meets gamma
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let a3 := Array.repeat 256#usize 0#u32
    let s14 := Array.repeat 5#usize a3
    let a4 := Array.repeat 256#usize 0#u32
    let s21 := Array.repeat 6#usize a4
    let s15 ← lift (Array.to_slice first1)
    let (s16, to_slice_mut_back2) ← lift (Array.to_slice_mut s14)
    let s17 ← dealer.lift s15 s16
    let second1 := to_slice_mut_back1 s12
    let s18 ← lift (Array.to_slice second1)
    let (s19, to_slice_mut_back3) ← lift (Array.to_slice_mut s21)
    let s20 ← dealer.lift s18 s19
    let s110 := to_slice_mut_back2 s17
    let s22 := to_slice_mut_back3 s20
    let (r, s23) ← dealer.group_of p holders setup s110 s22 s11
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (s24, to_slice_mut_back4) ← lift (Array.to_slice_mut s110)
      let s25 ← mldsa.ring.vector_ntt s24 5#usize
      let (s26, to_slice_mut_back5) ← lift (Array.to_slice_mut s22)
      let s27 ← mldsa.ring.vector_ntt s26 6#usize
      let s111 := to_slice_mut_back4 s25
      let s28 := to_slice_mut_back5 s27
      let (v, _) ← dealer.strings val first1 gamma s111 s28 s23
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [serac::dealer::deal]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.deal
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (kems : Slice (alloc.vec.Vec Std.U8))
  (p : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) seed_engine.Abort)
  := do
  let (setup, dealer1) := p
  let b ← profile.Profile.valid profile1
  if b
  then
    if profile1.sealed
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let b1 ← profile.Profile.fits profile1 terms
      if b1
      then
        let b2 ← nunatak_cores.key.lists terms kems
        if b2
        then
          let a := Array.repeat 64#usize 0#u8
          let s ← lift (Array.to_slice fresh)
          let s1 ← lift (Array.to_slice a)
          let b3 ← seed_engine.hash.same s s1
          if b3
          then ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else dealer.dealt profile1 terms.holders setup dealer1 fresh
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::dealer::{serac::dealer::Known}::meets]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.Known.meets
  (self : dealer.Known) (keys : seed_engine.keys.Keys) : Result Bool := do
  if self.profile.sealed
  then ok false
  else
    match self.setup with
    | none =>
      let s := alloc.vec.Vec.deref self.kems
      nunatak_cores.key.recorded keys none s
    | some key1 =>
      let s := alloc.vec.Vec.deref key1
      let s1 := alloc.vec.Vec.deref self.kems
      nunatak_cores.key.recorded keys (some s) s1

/-- [serac::dealer::take]:
    Source: 'serac/src/dealer.rs' -/
def _root_.serac.dealer.take
  (known : dealer.Known) (stored : Slice (Array Std.U8 64#usize))
  (keys : seed_engine.keys.Keys) (dealt : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let o ← seed_engine.hash.whole (Rust.toStr "serac/string") dealt
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some len =>
    let dealt1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
        { «end» := len }
    let i ← key.GROUP_BYTES
    if len <= i
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i1 ← key.GROUP_BYTES
      let i2 ← i1 + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i2 }
      ct.open_slice core.marker.CopyU8 s
      let i3 ← key.GROUP_BYTES
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i3 }
      let r ← key.Group.decode s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b ←
          profile.Profile.Insts.CoreCmpPartialEqProfile.eq val.profile
            known.profile
        let named ← if b
                    then dealer.Known.meets known keys
                    else ok false
        if named
        then
          let b1 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              val.holders keys.terms.holders
          if b1
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let i4 ← key.GROUP_BYTES
            let i5 ← Slice.index_usize dealt1 i4
            let i6 ← lift (UScalar.cast .Usize i5)
            if i6 != keys.me
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let i7 ← key.GROUP_BYTES
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
                  { «end» := i7 }
              let a ← dealer.kid known.dealer s2
              let b2 ←
                core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray
                  64#usize core.cmp.PartialEqU8) stored a
              if b2
              then ok (core.result.Result.Err seed_engine.Abort.Used)
              else
                let i8 ← key.GROUP_BYTES
                let i9 ← i8 + 1#usize
                let s3 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    dealt1 { start := i9 }
                let r1 ← key.Share.of_vectors { val with kid := a } keys.me s3
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let b3 ← key.Share.names val1 keys
                  if b3
                  then
                    let val2 ← key.Share.draw_own val1 fresh
                    let z ← seed_engine.keys.Keys.digest keys
                    let a1 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (Array.Insts.ZeroizeZeroize 64#usize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) z
                    let s4 ←
                      core.array.Array.index (core.ops.index.IndexSlice
                        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1
                        ()
                    let val3 ←
                      key.Share.bind val2 (seed_engine.keys.Origin.Dealt
                        known.dealer) s4
                    ok (core.result.Result.Ok val3)
                  else ok (core.result.Result.Err seed_engine.Abort.Order)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.Share (core.convert.FromSame seed_engine.Abort)
                    residual
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual

end serac
