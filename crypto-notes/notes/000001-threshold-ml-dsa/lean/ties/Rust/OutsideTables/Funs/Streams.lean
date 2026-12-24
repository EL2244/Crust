-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Rule
import Rust.OutsideTables.Funs.View
import Rust.OutsideTables.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::streams::phi]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.phi_loop.body
  (j : Std.Usize) (s : Std.Usize) (list1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U64) (below : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list1 i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (UScalar.cast .U64 j)
    let i4 ← seed_engine.large.sub i2 i3
    let above1 ← seed_engine.large.mul above i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list1 i
    let i6 ← i5 + 1#usize
    let i7 ← i6 + s
    let i8 ← lift (UScalar.cast .U64 i7)
    let below1 ← seed_engine.large.mul below i8
    ok (cont (iter1, above1, below1))

/-- [outside_tables::streams::phi]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.phi_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (s : Std.Usize)
  (list1 : alloc.vec.Vec Std.Usize) (above : Std.U64) (below : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, above1, below1) => streams.phi_loop.body j s list1 iter1
      above1 below1)
    (iter, above, below)

/-- [outside_tables::streams::phi]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.phi
  (set : Std.U32) (j : Std.Usize) (s : Std.Usize) : Result Std.U64 := do
  let list1 ← seed_engine.program.members set
  let i := alloc.vec.Vec.len list1
  let (above, below) ←
    streams.phi_loop { start := 0#usize, «end» := i } j s list1 1#u64 1#u64
  let i1 ← seed_engine.large.inverse below
  seed_engine.large.mul above i1

/-- [outside_tables::streams::weight]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.weight
  (p : profile.Profile) (senders : Std.U32) (a : Std.Usize) (s : Std.Usize) :
  Result (Std.U64 × seed_engine.k.K)
  := do
  let e ← frazil.profile.Profile.small p.inner
  let i ← 1#u32 <<< a
  let i1 ← lift (~~~ i)
  let i2 ← lift (senders &&& i1)
  let i3 ← streams.phi i2 a s
  let i4 ← seed_engine.large.inverse i3
  let i5 ← frazil.profile.Profile.slot p.inner s
  let i6 ← seed_engine.small.Small.lagrange_at e senders a i5
  let k ← seed_engine.k.K.embed e i6
  ok (i4, k)

/-- [outside_tables::streams::oracle]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.oracle
  (label : Str) (kid : Array Std.U8 64#usize) («name» : view.Name)
  (keeper : Std.Usize) (input : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice kid)
  let a ← view.Name.bytes «name»
  let s1 ← lift (Array.to_slice a)
  let i ← lift (UScalar.cast .U8 keeper)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, input ]))
  seed_engine.hash.oracle label s3

/-- [outside_tables::streams::bytes]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.bytes_loop.body
  (k : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k1 ← Slice.index_usize k i
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v1 ← seed_engine.k.K.encode k1 v
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [outside_tables::streams::bytes]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (k : Slice seed_engine.k.K)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => streams.bytes_loop.body k iter1 out1)
    (iter, out)

/-- [outside_tables::streams::bytes]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.bytes
  (p : Slice Std.U64) (k : Slice seed_engine.k.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 128#usize
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← seed_engine.wire.put_wide v1 p 49#usize
  let i := Slice.len k
  let out1 := deref_mut_back v2
  streams.bytes_loop { start := 0#usize, «end» := i } k out1

/-- [outside_tables::streams::cover]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.cover
  (kid : Array Std.U8 64#usize) («name» : view.Name) (keeper : Std.Usize)
  (tokens : ((Slice Std.U64) × seed_engine.k.K)) (without : Std.U64) :
  Result mldsa.keccak.Stream
  := do
  let (s, accept) := tokens
  let i ← rule.BOTH_TOKENS
  let b ← rule.holds without i
  let accept1 ← if b
                then ok accept
                else ok seed_engine.k.K.ZERO
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ accept1 ]))
  let z ← streams.bytes s s1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v
  streams.oracle (Rust.toStr "frazil-outside/cover") kid «name» keeper s2

/-- [outside_tables::streams::mix_q]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.mix_q_loop.body
  (add : Bool) (r : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ← Slice.index_usize x i
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) r
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            i
        mldsa.ring.add i2 i3
      else
        do
        let i2 ← Slice.index_usize x i
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) r
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            i
        mldsa.ring.sub i2 i3
    let s ← Slice.update x i i1
    ok (cont (iter1, s))

/-- [outside_tables::streams::mix_q]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.mix_q_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) (add : Bool)
  (r : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => streams.mix_q_loop.body add r iter1 x1)
    (iter, x)

/-- [outside_tables::streams::mix_q]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.mix_q
  (s : mldsa.keccak.Stream) (x : Slice Std.U32) (add : Bool) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let i := Slice.len x
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let r ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) r
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (s2, s3) ← seed_engine.hash.residues s s1
  let i1 := Slice.len x
  let v2 := deref_mut_back1 s3
  let r1 := deref_mut_back v2
  let x1 ← streams.mix_q_loop { start := 0#usize, «end» := i1 } x add r1
  ok (s2, x1)

/-- [outside_tables::streams::wrap]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.wrap
  (kid : Array Std.U8 64#usize) («name» : view.Name) (keeper : Std.Usize)
  (token : Slice Std.U64) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice (Std.Array.empty seed_engine.k.K))
  let z ← streams.bytes token s
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  streams.oracle (Rust.toStr "frazil-outside/wrap") kid «name» keeper s1

/-- [outside_tables::streams::show]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.show
  (kid : Array Std.U8 64#usize) («name» : view.Name) (keeper : Std.Usize)
  (b : Std.Usize) (token : seed_engine.k.K) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let label ←
    Array.index_usize
      (Array.make 2#usize [
        Rust.toStr "frazil-outside/show-0", Rust.toStr "frazil-outside/show-1"
        ]) b
  let s ← lift (Array.to_slice (Std.Array.empty Std.U64))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ token ]))
  let z ← streams.bytes s s1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v
  let s3 ← streams.oracle label kid «name» keeper s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (to_slice_mut_back s5)

/-- [outside_tables::streams::mix_k]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.mix_k_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (x : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice seed_engine.k.K)) (mldsa.keccak.Stream × (Slice seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, x))
  | some i =>
    let k ← Slice.index_usize x i
    let (k1, s1) ← seed_engine.k.K.draw s
    let k2 ← seed_engine.k.K.plus k k1
    let s2 ← Slice.update x i k2
    ok (cont (iter1, s1, s2))

/-- [outside_tables::streams::mix_k]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.mix_k_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (x : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  loop
    (fun (iter1, s1, x1) => streams.mix_k_loop.body iter1 s1 x1)
    (iter, s, x)

/-- [outside_tables::streams::mix_k]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.mix_k
  (s : mldsa.keccak.Stream) (x : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  let i := Slice.len x
  streams.mix_k_loop { start := 0#usize, «end» := i } s x

/-- [outside_tables::streams::mix_p]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.mix_p_loop.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U64)) (mldsa.keccak.Stream × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, x))
  | some i =>
    let (r, s1) ← seed_engine.large.draw s
    let i1 ←
      if add
      then do
           let i2 ← Slice.index_usize x i
           seed_engine.large.add i2 r
      else do
           let i2 ← Slice.index_usize x i
           seed_engine.large.sub i2 r
    let s2 ← Slice.update x i i1
    ok (cont (iter1, s1, s2))

/-- [outside_tables::streams::mix_p]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.mix_p_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (x : Slice Std.U64) (add : Bool) :
  Result (mldsa.keccak.Stream × (Slice Std.U64))
  := do
  loop
    (fun (iter1, s1, x1) => streams.mix_p_loop.body add iter1 s1 x1)
    (iter, s, x)

/-- [outside_tables::streams::mix_p]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.mix_p
  (s : mldsa.keccak.Stream) (x : Slice Std.U64) (add : Bool) :
  Result (mldsa.keccak.Stream × (Slice Std.U64))
  := do
  let i := Slice.len x
  streams.mix_p_loop { start := 0#usize, «end» := i } s x add

/-- [outside_tables::streams::stream]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.stream
  (key1 : Array Std.U8 32#usize) (label : streams.Label) (vector : Std.U8)
  (a : Std.Usize) (j : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let i ← lift (UScalar.cast .U8 a)
  let i1 ← lift (UScalar.cast .U8 j)
  match label with
  | streams.Label.Hand «name» =>
    let a1 ← view.Name.bytes «name»
    let s ← lift (Array.to_slice a1)
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ vector, i, i1 ]))
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    seed_engine.hash.prf key1 (Rust.toStr "frazil-outside/hand") s2
  | streams.Label.Enrol kid signers =>
    let s ← lift (Array.to_slice kid)
    let a1 ← lift (core.num.U64.to_le_bytes signers)
    let s1 ← lift (Array.to_slice a1)
    let s2 ← lift (Array.to_slice (Array.make 3#usize [ vector, i, i1 ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    seed_engine.hash.prf key1 (Rust.toStr "frazil-outside/enrol") s3

/-- [outside_tables::streams::PRODUCTS]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.streams.PRODUCTS : Array Std.U8 2#usize :=
  Array.make 2#usize [ 2#u8, 3#u8 ]

/-- [outside_tables::streams::WIRES]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.streams.WIRES : Array Std.U8 2#usize := Array.make 2#usize [ 0#u8, 1#u8 ]

/-- [outside_tables::streams::LONG]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.streams.LONG : Std.U8 := 4#u8

/-- [outside_tables::streams::TOKENS]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.streams.TOKENS : Array Std.U8 2#usize := Array.make 2#usize [ 7#u8, 8#u8 ]

/-- [outside_tables::streams::TOKEN]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.streams.TOKEN : Std.U8 := 6#u8

/-- [outside_tables::streams::tokens]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.tokens_loop.body
  (key1 : Array Std.U8 32#usize) (a : Array Std.U8 64#usize) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (without : Std.U64) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (k : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some b =>
    let i3 ← rule.TOKEN_MARK
    let b1 ← rule.holds without i3
    let b2 ← if b1
             then ok b
             else ok 0#usize
    let mark ← Array.index_usize streams.TOKENS b2
    let s ←
      streams.stream key1 (streams.Label.Hand { rid := a, kind := i, index })
        mark i1 i2
    let i4 ← b + 1#usize
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice seed_engine.k.K) k
        { start := b, «end» := i4 }
    let (_, s2) ← streams.mix_k s s1
    let k1 := index_mut_back s2
    ok (cont (iter1, k1))

/-- [outside_tables::streams::tokens]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.tokens_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : Array Std.U8 32#usize)
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (without : Std.U64) (k : Slice seed_engine.k.K) (index : Std.Usize) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, k1) => streams.tokens_loop.body key1 a i i1 i2 without index
      iter1 k1)
    (iter, k)

/-- [outside_tables::streams::tokens]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.tokens
  (key1 : Array Std.U8 32#usize) («name» : view.Name)
  (ends : (Std.Usize × Std.Usize)) (without : Std.U64) (p : Slice Std.U64)
  (k : Slice seed_engine.k.K) :
  Result ((Slice Std.U64) × (Slice seed_engine.k.K))
  := do
  let i ← rule.TOKEN_ATTEMPT
  let b ← rule.holds without i
  let (name1, index) ←
    if b
    then ok («name», «name».index)
    else ok («name», 0#usize)
  let (i1, i2) := ends
  let s ←
    streams.stream key1 (streams.Label.Hand { name1 with index }) streams.TOKEN
      i1 i2
  let (_, p1) ← streams.mix_p s p true
  let k1 ←
    streams.tokens_loop { start := 0#usize, «end» := 2#usize } key1 name1.rid
      name1.kind i1 i2 without k index
  ok (p1, k1)

/-- [outside_tables::streams::NARROW]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.streams.NARROW : Std.U8 := 5#u8

/-- [outside_tables::streams::indicator]: loop body 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop_body]
def _root_.outside_tables.streams.indicator_loop.body
  (p : frazil.profile.Profile) (s : Std.Usize) (a : Std.Usize)
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 2#usize) (y : Array Std.U8 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2#usize) × (Array Std.U8 2#usize)) ((Array Std.U64 2#usize) × (Array Std.U8
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some t =>
    if t != s
    then
      let i ← Array.index_usize x 0#usize
      let i1 ← a + 1#usize
      let i2 ← i1 + t
      let i3 ← lift (UScalar.cast .U64 i2)
      let i4 ← seed_engine.large.mul i i3
      let i5 ← Array.index_usize x 1#usize
      let i6 ← lift (UScalar.cast .U64 t)
      let i7 ← lift (UScalar.cast .U64 s)
      let i8 ← seed_engine.large.sub i6 i7
      let i9 ← seed_engine.large.mul i5 i8
      let i10 ← Array.index_usize y 0#usize
      let i11 ← lift (UScalar.cast .U8 a)
      let i12 ← i11 + 1#u8
      let i13 ← frazil.profile.Profile.slot p t
      let i14 ← lift (i12 ^^^ i13)
      let i15 ← seed_engine.small.Small.mul e i10 i14
      let i16 ← Array.index_usize y 1#usize
      let i17 ← frazil.profile.Profile.slot p s
      let i18 ← frazil.profile.Profile.slot p t
      let i19 ← lift (i17 ^^^ i18)
      let i20 ← seed_engine.small.Small.mul e i16 i19
      ok (cont (iter1, Array.make 2#usize [ i4, i9 ],
        Array.make 2#usize [ i15, i20 ]))
    else ok (cont (iter1, x, y))

/-- [outside_tables::streams::indicator]: loop 0:
    Source: 'outside-tables/src/streams.rs' -/
@[rust_loop]
def _root_.outside_tables.streams.indicator_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (s : Std.Usize) (a : Std.Usize) (e : seed_engine.small.Small)
  (x : Array Std.U64 2#usize) (y : Array Std.U8 2#usize) :
  Result ((Array Std.U64 2#usize) × (Array Std.U8 2#usize))
  := do
  loop
    (fun (iter1, x1, y1) => streams.indicator_loop.body p s a e iter1 x1 y1)
    (iter, x, y)

/-- [outside_tables::streams::indicator]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.indicator
  (p : profile.Profile) (s : Std.Usize) (a : Std.Usize) :
  Result (Std.U64 × seed_engine.k.K)
  := do
  let e ← frazil.profile.Profile.small p.inner
  let x := Array.repeat 2#usize 1#u64
  let y := Array.repeat 2#usize 1#u8
  let i ← profile.Profile.slots p
  let (x1, y1) ←
    streams.indicator_loop { start := 0#usize, «end» := i } p.inner s a e x y
  let i1 ← Array.index_usize x1 0#usize
  let i2 ← Array.index_usize x1 1#usize
  let i3 ← seed_engine.large.inverse i2
  let i4 ← seed_engine.large.mul i1 i3
  let i5 ← Array.index_usize y1 0#usize
  let i6 ← Array.index_usize y1 1#usize
  let i7 ← seed_engine.small.Small.inverse e i6
  let i8 ← seed_engine.small.Small.mul e i5 i7
  let k ← seed_engine.k.K.embed e i8
  ok (i4, k)

/-- [outside_tables::streams::WRAP]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.streams.WRAP : Std.U8 := 9#u8

/-- [outside_tables::streams::commit]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.commit
  (kid : Array Std.U8 64#usize) («name» : view.Name) (keeper : Std.Usize)
  (seed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← streams.oracle (Rust.toStr "frazil-outside/commit") kid «name» keeper seed
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [outside_tables::streams::SEED]
    Source: 'outside-tables/src/streams.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.streams.SEED : Std.U8 := 10#u8

/-- [outside_tables::streams::mac]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.mac
  (key1 : Array Std.U8 32#usize) (label : Str) (about : Slice Std.U8)
  (digest : Array Std.U8 64#usize) (a : Std.Usize) (j : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice digest)
  let i ← lift (UScalar.cast .U8 a)
  let i1 ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ about, s, s1 ]))
  seed_engine.hash.short key1 label s2

/-- [outside_tables::streams::{impl core::clone::Clone for outside_tables::streams::Label}::clone]:
    Source: 'outside-tables/src/streams.rs' -/
def _root_.outside_tables.streams.Label.Insts.CoreCloneClone.clone
  (self : streams.Label) : Result streams.Label := do
  ok self

/-- Trait implementation: [outside_tables::streams::{impl core::clone::Clone for outside_tables::streams::Label}]
    Source: 'outside-tables/src/streams.rs' -/
@[reducible]
def _root_.outside_tables.streams.Label.Insts.CoreCloneClone : core.clone.Clone streams.Label := {
  clone := streams.Label.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::streams::{impl core::marker::Copy for outside_tables::streams::Label}]
    Source: 'outside-tables/src/streams.rs' -/
@[reducible]
def _root_.outside_tables.streams.Label.Insts.CoreMarkerCopy : core.marker.Copy streams.Label := {
  cloneInst := streams.Label.Insts.CoreCloneClone
}

end outside_tables
