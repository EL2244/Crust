-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.Kits
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.View
import Rust.Serac.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::deposits::{serac::deposits::Both}::shift]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.Both.shift_loop0.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) (over_p : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.prime.Six) × mldsa.keccak.Stream) ((alloc.vec.Vec
    seed_engine.prime.Six) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, over_p))
  | some i =>
    let (pad, over_p1) ← seed_engine.prime.Six.draw over_p
    let s ←
      if add
      then
        do
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.prime.Six) v i
        seed_engine.prime.Six.plus s1 pad
      else
        do
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            seed_engine.prime.Six) v i
        seed_engine.prime.Six.minus s1 pad
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let v1 := index_mut_back s
    ok (cont (iter1, v1, over_p1))

/-- [serac::deposits::{serac::deposits::Both}::shift]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.Both.shift_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) (over_p : mldsa.keccak.Stream)
  (add : Bool) :
  Result ((alloc.vec.Vec seed_engine.prime.Six) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, v1, over_p1) => deposits.Both.shift_loop0.body add iter1 v1
      over_p1)
    (iter, v, over_p)

/-- [serac::deposits::{serac::deposits::Both}::shift]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.Both.shift_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (over_k : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K) × mldsa.keccak.Stream) ((alloc.vec.Vec seed_engine.k.K) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, over_k))
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let (k1, over_k1) ← seed_engine.k.K.draw over_k
    let k2 ← seed_engine.k.K.plus k k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let v1 := index_mut_back k2
    ok (cont (iter1, v1, over_k1))

/-- [serac::deposits::{serac::deposits::Both}::shift]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.Both.shift_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (over_k : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec seed_engine.k.K) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, v1, over_k1) => deposits.Both.shift_loop1.body iter1 v1
      over_k1)
    (iter, v, over_k)

/-- [serac::deposits::{serac::deposits::Both}::shift]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.shift
  (self : deposits.Both) (over_p : mldsa.keccak.Stream)
  (over_k : mldsa.keccak.Stream) (add : Bool) :
  Result (deposits.Both × mldsa.keccak.Stream × mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len self.p
  let (v, over_p1) ←
    deposits.Both.shift_loop0 { start := 0#usize, «end» := i } self.p over_p
      add
  let i1 := alloc.vec.Vec.len self.k
  let (v1, over_k1) ←
    deposits.Both.shift_loop1 { start := 0#usize, «end» := i1 } self.k over_k
  ok ({ p := v, k := v1 }, over_p1, over_k1)

/-- [serac::deposits::failing]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.failing_loop.body
  (kit : items.Kit) (cells : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (point : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some a =>
    let i ← cells >>> a
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let i2 ← Array.index_usize kit.products a
      let point1 ← lift (point ^^^ i2)
      ok (cont (iter1, point1))
    else ok (cont (iter1, point))

/-- [serac::deposits::failing]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.failing_loop
  (iter : core.ops.range.Range Std.Usize) (kit : items.Kit) (cells : Std.U64)
  (point : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, point1) => deposits.failing_loop.body kit cells iter1 point1)
    (iter, point)

/-- [serac::deposits::failing]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.failing (kit : items.Kit) (d : Std.U64) : Result Std.U8 := do
  let i ← kits.verdict d
  let cells ← lift (i ^^^ 1#u64)
  deposits.failing_loop { start := 0#usize, «end» := 64#usize } kit cells 0#u8

/-- [serac::deposits::embed]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.embed_loop0_loop0.body
  (row : Array Std.U64 4#usize) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Array.index_usize row w
    let i1 ← lift (i &&& mask)
    let i2 ← Array.index_usize out w
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update out w i3
    ok (cont (iter1, a))

/-- [serac::deposits::embed]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.embed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize)
  (row : Array Std.U64 4#usize) (mask : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => deposits.embed_loop0_loop0.body row mask iter1 out1)
    (iter, out)

/-- [serac::deposits::embed]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.embed_loop0.body
  (z : Array seed_engine.k.K 8#usize) (point : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let k ← Array.index_usize z c
    let i ← lift (UScalar.cast .U64 point)
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← core.num.U64.wrapping_neg i2
    let mask ← core.hint.black_box i3
    let out1 ←
      deposits.embed_loop0_loop0 { start := 0#usize, «end» := 4#usize } out k
        mask
    ok (cont (iter1, out1))

/-- [serac::deposits::embed]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.embed_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (point : Std.U8) (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => deposits.embed_loop0.body z point iter1 out1)
    (iter, out)

/-- [serac::deposits::embed]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.embed
  (z : Array seed_engine.k.K 8#usize) (point : Std.U8) :
  Result seed_engine.k.K
  := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    deposits.embed_loop0 { start := 0#usize, «end» := 8#usize } z point out
  ok out1

/-- [serac::deposits::weights]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.weights
  (e : seed_engine.small.Small) (panel : Std.U32) (me : Std.Usize) :
  Result (Std.U64 × seed_engine.k.K)
  := do
  let i ← seed_engine.prime.lagrange panel me
  let i1 ← seed_engine.small.Small.lagrange e panel me
  let k ← seed_engine.k.K.embed e i1
  ok (i, k)

/-- [serac::sealed::{serac::deposits::Both}::pad_under]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Both.pad_under
  (self : deposits.Both) (places : deposits.Places)
  (key1 : Array Std.U8 32#usize)
  (p : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (helper : Std.Usize) (signer : Std.Usize) :
  Result deposits.Both
  := do
  let (kid, pool1) := p
  let (kind, batch, index) ←
    match places with
    | deposits.Places.Pool =>
      let a := Array.repeat 64#usize 0#u8
      ok (0#u8, a, 0#usize)
    | deposits.Places.Kit i =>
      let a := Array.repeat 64#usize 0#u8
      ok (1#u8, a, i)
    | deposits.Places.Nonce batch1 i => ok (2#u8, batch1, i)
  let i ← lift (UScalar.cast .U8 helper)
  let i1 ← lift (UScalar.cast .U8 signer)
  let i2 ← lift (UScalar.cast .U8 index)
  let i3 ← index >>> 8#i32
  let i4 ← lift (UScalar.cast .U8 i3)
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice pool1)
  let s2 ← lift (Array.to_slice batch)
  let s3 ← lift (Array.to_slice (Array.make 5#usize [ i, i1, kind, i2, i4 ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let over_p ← seed_engine.hash.prf key1 (Rust.toStr "serac/sealed-hand-p") s4
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let over_k ← seed_engine.hash.prf key1 (Rust.toStr "serac/sealed-hand-k") s5
  let (self1, _, _) ← deposits.Both.shift self over_p over_k true
  ok self1

/-- [serac::deposits::{serac::deposits::Places}::stream]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Places.stream
  (self : deposits.Places) (key1 : Array Std.U8 32#usize) (label : Str)
  (pool1 : Array Std.U8 64#usize) (helper : Std.Usize) (signer : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let (kind, batch, index) ←
    match self with
    | deposits.Places.Pool =>
      let a := Array.repeat 64#usize 0#u8
      ok (0#u8, a, 0#usize)
    | deposits.Places.Kit i =>
      let a := Array.repeat 64#usize 0#u8
      ok (1#u8, a, i)
    | deposits.Places.Nonce batch1 i => ok (2#u8, batch1, i)
  let i ← lift (UScalar.cast .U8 helper)
  let i1 ← lift (UScalar.cast .U8 signer)
  let i2 ← lift (UScalar.cast .U8 index)
  let i3 ← index >>> 8#i32
  let i4 ← lift (UScalar.cast .U8 i3)
  let s ← lift (Array.to_slice pool1)
  let s1 ← lift (Array.to_slice batch)
  let s2 ← lift (Array.to_slice (Array.make 5#usize [ i, i1, kind, i2, i4 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.prf key1 label s3

/-- [serac::deposits::{serac::deposits::Both}::pad]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.pad
  (self : deposits.Both) (places : deposits.Places)
  (key1 : Array Std.U8 32#usize) (pool1 : Array Std.U8 64#usize)
  (helper : Std.Usize) (signer : Std.Usize) :
  Result deposits.Both
  := do
  let over_p ←
    deposits.Places.stream places key1 (Rust.toStr "serac/hand-p") pool1 helper
      signer
  let over_k ←
    deposits.Places.stream places key1 (Rust.toStr "serac/hand-k") pool1 helper
      signer
  let (self1, _, _) ← deposits.Both.shift self over_p over_k true
  ok self1

/-- [serac::deposits::{serac::deposits::Both}::zeros]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.zeros
  (p : (Std.Usize × Std.Usize)) : Result deposits.Both := do
  let (p1, k) := p
  let s ← seed_engine.prime.Six.Insts.CoreDefaultDefault.default
  let v ← alloc.vec.from_elem seed_engine.prime.Six.Insts.CoreCloneClone s p1
  let v1 ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO k
  ok { p := v, k := v1 }

/-- [serac::deposits::{serac::deposits::Places}::sizes]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Places.sizes
  (self : deposits.Places) (t : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  match self with
  | deposits.Places.Pool => let i ← deposits.GAMMA + 1#usize
                            ok (i, 1#usize)
  | deposits.Places.Kit _ =>
    let i ← 1#usize + t
    let i1 ← 63#usize + t
    ok (i, i1)
  | deposits.Places.Nonce _ _ => ok (256#usize, 0#usize)

/-- [serac::deposits::{impl core::ops::drop::Drop for serac::deposits::Both}::drop]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.Insts.CoreOpsDropDrop.drop
  (self : deposits.Both) : Result deposits.Both := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.prime.Six.Insts.ZeroizeDefaultIsZeroes) self.p
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.k
  ok { p := v, k := v1 }

/-- [serac::deposits::hands]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.hands_loop.body
  (limits : view.Limits) (me : Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (places : deposits.Places) (helpers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both)
    deposits.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    match limits.kid with
    | none =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          helpers i
      let a ← Slice.index_usize layer i1
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          helpers i
      let out1 ← deposits.Both.pad out places a pool1 i2 me
      ok (cont (iter1, out1))
    | some kid =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          helpers i
      let a ← Slice.index_usize layer i1
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          helpers i
      let out1 ← sealed.Both.pad_under out places a (kid, pool1) i2 me
      ok (cont (iter1, out1))

/-- [serac::deposits::hands]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.hands_loop
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (me : Std.Usize) (layer : Slice (Array Std.U8 32#usize))
  (pool1 : Array Std.U8 64#usize) (places : deposits.Places)
  (out : deposits.Both) (helpers : alloc.vec.Vec Std.Usize) :
  Result deposits.Both
  := do
  loop
    (fun (iter1, out1) => deposits.hands_loop.body limits me layer pool1 places
      helpers iter1 out1)
    (iter, out)

/-- [serac::deposits::hands]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.hands
  (limits : view.Limits) (me : Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (places : deposits.Places) (p : (Std.U32 × Std.U32)) :
  Result deposits.Both
  := do
  let (s, all) := p
  let i ← core.num.U32.count_ones s
  let i1 ← lift (UScalar.cast .Usize i)
  let p1 ← deposits.Places.sizes places i1
  let out ← deposits.Both.zeros p1
  let i2 ← lift (~~~ s)
  let i3 ← lift (all &&& i2)
  let helpers ← seed_engine.program.members i3
  let i4 ← rule.HANDS
  let b ← view.Limits.holds limits i4
  let i5 ← if b
           then ok (alloc.vec.Vec.len helpers)
           else ok 0#usize
  deposits.hands_loop { start := 0#usize, «end» := i5 } limits me layer pool1
    places out helpers

/-- [serac::deposits::{serac::deposits::Both}::encode]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.Both.encode_loop0.body
  (v : alloc.vec.Vec seed_engine.prime.Six)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let s1 ← lift (Array.to_slice s)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 all s1
    ok (cont (iter1, all1))

/-- [serac::deposits::{serac::deposits::Both}::encode]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.Both.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => deposits.Both.encode_loop0.body v iter1 all1)
    (iter, all)

/-- [serac::deposits::{serac::deposits::Both}::encode]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.Both.encode_loop1.body
  (v : alloc.vec.Vec seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [serac::deposits::{serac::deposits::Both}::encode]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.Both.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => deposits.Both.encode_loop1.body v iter1 out1)
    (iter, out)

/-- [serac::deposits::{serac::deposits::Both}::encode]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.encode
  (self : deposits.Both) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.p
  let i1 ← 6#usize * i
  let all := alloc.vec.Vec.with_capacity Std.U64 i1
  let s := alloc.vec.Vec.deref self.p
  ct.open_slice seed_engine.prime.Six.Insts.CoreMarkerCopy s
  let s1 := alloc.vec.Vec.deref self.k
  ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s1
  let i2 := alloc.vec.Vec.len self.p
  let all1 ←
    deposits.Both.encode_loop0 { start := 0#usize, «end» := i2 } self.p all
  let s2 := alloc.vec.Vec.deref all1
  let out1 ← seed_engine.wire.put_wide out s2 49#usize
  let i3 := alloc.vec.Vec.len self.k
  deposits.Both.encode_loop1 { start := 0#usize, «end» := i3 } self.k out1

/-- [serac::deposits::{serac::deposits::Both}::add]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.Both.add_loop0.body
  (all : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.prime.Six)) (alloc.vec.Vec seed_engine.prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let i1 ← 6#usize * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) all { start := i1 }
    let s2 ← seed_engine.prime.Six.of s1
    let s3 ← seed_engine.prime.Six.plus s s2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let v1 := index_mut_back s3
    ok (cont (iter1, v1))

/-- [serac::deposits::{serac::deposits::Both}::add]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.Both.add_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec seed_engine.prime.Six)
  := do
  loop
    (fun (iter1, v1) => deposits.Both.add_loop0.body all iter1 v1)
    (iter, v)

/-- [serac::deposits::{serac::deposits::Both}::add]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.Both.add_loop1.body
  (b : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let i1 ← 32#usize * i
    let i2 ← first + i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i2 }
    let k1 ← seed_engine.k.K.decode s
    let k2 ← seed_engine.k.K.plus k k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let v1 := index_mut_back k2
    ok (cont (iter1, v1))

/-- [serac::deposits::{serac::deposits::Both}::add]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.Both.add_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (b : Slice Std.U8) (first : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v1) => deposits.Both.add_loop1.body b first iter1 v1)
    (iter, v)

/-- [serac::deposits::{serac::deposits::Both}::add]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.add
  (self : deposits.Both) (b : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × deposits.Both)
  := do
  let i := alloc.vec.Vec.len self.p
  let i1 ← 6#usize * i
  let first ← seed_engine.wire.bytes i1 49#usize
  let i2 := Slice.len b
  let i3 := alloc.vec.Vec.len self.k
  let i4 ← 32#usize * i3
  let i5 ← first + i4
  if i2 != i5
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := first }
    let i6 := alloc.vec.Vec.len self.p
    let i7 ← 6#usize * i6
    let r ← seed_engine.prime.take s i7
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i8 := alloc.vec.Vec.len self.p
      let v ←
        deposits.Both.add_loop0 { start := 0#usize, «end» := i8 } self.p val
      let i9 := alloc.vec.Vec.len self.k
      let v1 ←
        deposits.Both.add_loop1 { start := 0#usize, «end» := i9 } self.k b
          first
      ok (core.result.Result.Ok (), { p := v, k := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)

/-- [serac::deposits::{impl core::default::Default for serac::deposits::Both}::default]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Both.Insts.CoreDefaultDefault.default : Result deposits.Both := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.prime.Six
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.k.K
  ok { p := v, k := v1 }

/-- [serac::deposits::{serac::deposits::Places}::bytes]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Places.bytes
  (self : deposits.Places) (t : Std.Usize) : Result Std.Usize := do
  let (i, _) ← deposits.Places.sizes self t
  let i1 ← 6#usize * i
  let i2 ← seed_engine.wire.bytes i1 49#usize
  let (_, i3) ← deposits.Places.sizes self t
  let i4 ← 32#usize * i3
  i2 + i4

/-- [serac::deposits::sum]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.sum_loop.body
  (all : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : deposits.Both) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both × Bool)
    (deposits.Both × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let v ← Slice.index_usize all j
    let i ← «at» + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i }
    let (r, out1) ← deposits.Both.add out s
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, out1, good && b))

/-- [serac::deposits::sum]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.sum_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (out : deposits.Both) (len : Std.Usize) (good : Bool) :
  Result (deposits.Both × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => deposits.sum_loop.body all «at» len iter1 out1
      good1)
    (iter, out, good)

/-- [serac::deposits::sum]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.sum
  (t : Std.Usize) (places : deposits.Places)
  (all : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (core.result.Result deposits.Both seed_engine.Abort)
  := do
  let p ← deposits.Places.sizes places t
  let out ← deposits.Both.zeros p
  let len ← deposits.Places.bytes places t
  let i := Slice.len all
  let (out1, good) ←
    deposits.sum_loop { start := 0#usize, «end» := i } all «at» out len true
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::deposits::sums]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.sums_loop0.body
  (all : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize all j
    let i := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i = len)))

/-- [serac::deposits::sums]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U8))
  (good : Bool) (len : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => deposits.sums_loop0.body all len iter1 good1)
    (iter, good)

/-- [serac::deposits::sums]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.sums_loop1.body
  (t : Std.Usize) (first : Option deposits.Places) (each : deposits.Places)
  (all : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec deposits.Both) («at» : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    deposits.Both) × Std.Usize × Bool) ((alloc.vec.Vec deposits.Both) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some y =>
    let places ←
      if y = 0#usize
      then ok (core.option.Option.unwrap_or first each)
      else ok each
    let r ← deposits.sum t places all «at»
    let (out1, good1) ←
      match r with
      | core.result.Result.Ok x =>
        do
        let out2 ← alloc.vec.Vec.push out x
        ok (out2, good)
      | core.result.Result.Err _ => ok (out, false)
    let i ← deposits.Places.bytes places t
    let at1 ← «at» + i
    ok (cont (iter1, out1, at1, good1))

/-- [serac::deposits::sums]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.sums_loop1
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (first : Option deposits.Places) (each : deposits.Places)
  (all : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec deposits.Both)
  («at» : Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec deposits.Both) × Bool)
  := do
  loop
    (fun (iter1, out1, at1, good1) => deposits.sums_loop1.body t first each all
      iter1 out1 at1 good1)
    (iter, out, «at», good)

/-- [serac::deposits::sums]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.sums
  (t : Std.Usize) (first : Option deposits.Places) (each : deposits.Places)
  (count : Std.Usize) (all : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec deposits.Both) seed_engine.Abort)
  := do
  let i ← count + 1#usize
  let out := alloc.vec.Vec.with_capacity deposits.Both i
  let i1 ←
    match first with
    | none => ok 0#usize
    | some p => deposits.Places.bytes p t
  let i2 ← deposits.Places.bytes each t
  let i3 ← count * i2
  let len ← i1 + i3
  let i4 := Slice.len all
  let good ← deposits.sums_loop0 { start := 0#usize, «end» := i4 } all true len
  if good
  then
    let b := core.option.Option.is_some first
    let i5 ← lift (UScalar.cast_fromBool .Usize b)
    let i6 ← count + i5
    let (out1, good1) ←
      deposits.sums_loop1 { start := 0#usize, «end» := i6 } t first each all
        out 0#usize true
    if good1
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::deposits::nonce_sums]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.nonce_sums
  (nonces1 : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec deposits.Both) seed_engine.Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  deposits.sums 0#usize none (deposits.Places.Nonce a 0#usize) nonces1 messages

/-- [serac::deposits::pool_sums]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.pool_sums
  (t : Std.Usize) (kits1 : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  :
  Result (core.result.Result (alloc.vec.Vec deposits.Both) seed_engine.Abort)
  := do
  deposits.sums t (some deposits.Places.Pool) (deposits.Places.Kit 0#usize)
    kits1 messages

/-- [serac::deposits::STACK]
    Source: 'serac/src/deposits.rs' -/
@[global_simps, irreducible]
def _root_.serac.deposits.STACK : Result Std.Usize := 1#usize <<< 14#i32

/-- Trait implementation: [serac::deposits::{impl core::default::Default for serac::deposits::Both}]
    Source: 'serac/src/deposits.rs' -/
@[reducible]
def _root_.serac.deposits.Both.Insts.CoreDefaultDefault : core.default.Default deposits.Both
  := {
  default := deposits.Both.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [serac::deposits::{impl core::ops::drop::Drop for serac::deposits::Both}]
    Source: 'serac/src/deposits.rs' -/
@[reducible]
def _root_.serac.deposits.Both.Insts.CoreOpsDropDrop : core.ops.drop.Drop deposits.Both := {
  drop := deposits.Both.Insts.CoreOpsDropDrop.drop
}

/-- [serac::deposits::{impl core::clone::Clone for serac::deposits::Places}::clone]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.Places.Insts.CoreCloneClone.clone
  (self : deposits.Places) : Result deposits.Places := do
  ok self

/-- Trait implementation: [serac::deposits::{impl core::clone::Clone for serac::deposits::Places}]
    Source: 'serac/src/deposits.rs' -/
@[reducible]
def _root_.serac.deposits.Places.Insts.CoreCloneClone : core.clone.Clone deposits.Places
  := {
  clone := deposits.Places.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::deposits::{impl core::marker::Copy for serac::deposits::Places}]
    Source: 'serac/src/deposits.rs' -/
@[reducible]
def _root_.serac.deposits.Places.Insts.CoreMarkerCopy : core.marker.Copy deposits.Places
  := {
  cloneInst := deposits.Places.Insts.CoreCloneClone
}

/-- [serac::deposits::send]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.send_loop0.body
  (w : (Std.U64 × seed_engine.k.K)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.prime.Six)) ((alloc.vec.Vec seed_engine.prime.Six) × (Std.U64 ×
    seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, w))
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let (i1, _) := w
    let s1 ← seed_engine.prime.Six.scale s i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v i
    let v1 := index_mut_back s1
    ok (cont (iter1, v1))

/-- [serac::deposits::send]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.send_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.prime.Six) (w : (Std.U64 × seed_engine.k.K)) :
  Result ((alloc.vec.Vec seed_engine.prime.Six) × (Std.U64 × seed_engine.k.K))
  := do
  loop
    (fun (iter1, v1) => deposits.send_loop0.body w iter1 v1)
    (iter, v)

/-- [serac::deposits::send]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.send_loop1.body
  (w : (Std.U64 × seed_engine.k.K)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let (_, k1) := w
    let k2 ← seed_engine.k.K.times k k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let v1 := index_mut_back k2
    ok (cont (iter1, v1))

/-- [serac::deposits::send]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.send_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (w : (Std.U64 × seed_engine.k.K)) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v1) => deposits.send_loop1.body w iter1 v1)
    (iter, v)

/-- [serac::deposits::send]: loop body 2:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.send_loop2.body
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (places : deposits.Places) (i : Std.Usize) (limits : view.Limits)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both)
    deposits.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i1 =>
    match limits.kid with
    | none =>
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          signers i1
      let a ← Slice.index_usize layer i2
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          signers i1
      let x1 ← deposits.Both.pad x places a pool1 i i3
      ok (cont (iter1, x1))
    | some kid =>
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          signers i1
      let a ← Slice.index_usize layer i2
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          signers i1
      let x1 ← sealed.Both.pad_under x places a (kid, pool1) i i3
      ok (cont (iter1, x1))

/-- [serac::deposits::send]: loop 2:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.send_loop2
  (iter : core.ops.range.Range Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (places : deposits.Places) (x : deposits.Both) (i : Std.Usize)
  (limits : view.Limits) (signers : alloc.vec.Vec Std.Usize) :
  Result deposits.Both
  := do
  loop
    (fun (iter1, x1) => deposits.send_loop2.body layer pool1 places i limits
      signers iter1 x1)
    (iter, x)

/-- [serac::deposits::send]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.send
  (p : (key.Share × view.Limits)) (layer : Slice (Array Std.U8 32#usize))
  (pool1 : Array Std.U8 64#usize) (places : deposits.Places)
  (sets : (Std.U32 × Std.U32)) (x : deposits.Both) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, limits) := p
  let (i, i1) := sets
  let signers ← seed_engine.program.members i
  let s ← nunatak_cores.profile.Profile.small share.group.profile.cores
  let w ← deposits.weights s i1 share.me
  let i2 := alloc.vec.Vec.len x.p
  let (v, w1) ← deposits.send_loop0 { start := 0#usize, «end» := i2 } x.p w
  let i3 := alloc.vec.Vec.len x.k
  let v1 ← deposits.send_loop1 { start := 0#usize, «end» := i3 } x.k w1
  let i4 ← rule.HANDS
  let b ← view.Limits.holds limits i4
  let i5 ← if b
           then ok (alloc.vec.Vec.len signers)
           else ok 0#usize
  let x1 ←
    deposits.send_loop2 { start := 0#usize, «end» := i5 } layer pool1 places
      { p := v, k := v1 } share.me limits signers
  deposits.Both.encode x1 out

/-- [serac::deposits::at_pool]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.at_pool_loop.body
  (v : alloc.vec.Vec Std.U64) (blinds : items.Blinds)
  (iter : core.ops.range.Range Std.Usize) (x : deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both)
    (items.Blinds × deposits.Both))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (blinds, x))
  | some i =>
    let (s, _) := blinds
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let s1 ← seed_engine.prime.Six.scale s i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) x.p i
    let v1 := index_mut_back s1
    ok (cont (iter1, { x with p := v1 }))

/-- [serac::deposits::at_pool]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.at_pool_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (blinds : items.Blinds) (x : deposits.Both) :
  Result (items.Blinds × deposits.Both)
  := do
  loop
    (fun (iter1, x1) => deposits.at_pool_loop.body v blinds iter1 x1)
    (iter, x)

/-- [serac::deposits::at_pool]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.at_pool
  (share : key.Share) (blinds : items.Blinds) : Result deposits.Both := do
  let p ← deposits.Places.sizes deposits.Places.Pool share.group.profile.t
  let x ← deposits.Both.zeros p
  let (blinds1, x1) ←
    deposits.at_pool_loop { start := 0#usize, «end» := deposits.GAMMA }
      share.gamma blinds x
  let (s, k) := blinds1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.prime.Six) x1.p deposits.GAMMA
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) x1.k 0#usize
  let v := index_mut_back s
  let v1 := index_mut_back1 k
  ok { p := v, k := v1 }

/-- [serac::deposits::at_kit]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.at_kit_loop0.body
  (z : Array seed_engine.k.K 8#usize) (k : seed_engine.k.K)
  (a : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a1 =>
    let i ← Array.index_usize a a1
    let k1 ← deposits.embed z i
    let k2 ← seed_engine.k.K.times k k1
    let i1 ← a1 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i1
    let v1 := index_mut_back k2
    ok (cont (iter1, v1))

/-- [serac::deposits::at_kit]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.at_kit_loop0
  (iter : core.ops.range.Range Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (k : seed_engine.k.K) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v1) => deposits.at_kit_loop0.body z k a iter1 v1)
    (iter, v)

/-- [serac::deposits::at_kit]: loop body 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.at_kit_loop1.body
  (p : (seed_engine.prime.Six × seed_engine.k.K))
  (v : alloc.vec.Vec (seed_engine.prime.Six × seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec seed_engine.prime.Six)
  (v2 : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.prime.Six) × (alloc.vec.Vec seed_engine.k.K)) ((alloc.vec.Vec
    seed_engine.prime.Six) × (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some i =>
    let (s, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.prime.Six × seed_engine.k.K)) v i
    let (s1, k) := p
    let s2 ← seed_engine.prime.Six.times s s1
    let i1 ← 1#usize + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) v1 i1
    let (_, k1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.prime.Six × seed_engine.k.K)) v i
    let k2 ← seed_engine.k.K.times k1 k
    let i2 ← 63#usize + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v2 i2
    let v3 := index_mut_back1 k2
    let v4 := index_mut_back s2
    ok (cont (iter1, v4, v3))

/-- [serac::deposits::at_kit]: loop 1:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.at_kit_loop1
  (iter : core.ops.range.Range Std.Usize)
  (p : (seed_engine.prime.Six × seed_engine.k.K))
  (v : alloc.vec.Vec (seed_engine.prime.Six × seed_engine.k.K))
  (v1 : alloc.vec.Vec seed_engine.prime.Six)
  (v2 : alloc.vec.Vec seed_engine.k.K) :
  Result ((alloc.vec.Vec seed_engine.prime.Six) × (alloc.vec.Vec
    seed_engine.k.K))
  := do
  loop
    (fun (iter1, v3, v4) => deposits.at_kit_loop1.body p v iter1 v3 v4)
    (iter, v1, v2)

/-- [serac::deposits::at_kit]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.at_kit
  (t : Std.Usize) (z : Array seed_engine.k.K 8#usize) (blinds : items.Blinds)
  (kit : items.Kit) :
  Result deposits.Both
  := do
  let p ← deposits.Places.sizes (deposits.Places.Kit 0#usize) t
  let x ← deposits.Both.zeros p
  let (s, k) := blinds
  let s1 ← seed_engine.prime.Six.scale s kit.mask
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.prime.Six) x.p 0#usize
  let v := index_mut_back s1
  let v1 ←
    deposits.at_kit_loop0 { start := 1#usize, «end» := 64#usize } z k
      kit.products x.k
  let (v2, v3) ←
    deposits.at_kit_loop1 { start := 0#usize, «end» := t } kit.screens
      kit.factors v v1
  ok { p := v2, k := v3 }

/-- [serac::deposits::at_nonce]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.at_nonce_loop.body
  (blinds : items.Blinds) (nonce : items.Nonce)
  (iter : core.ops.range.Range Std.Usize) (x : deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × deposits.Both)
    deposits.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (s, _) := blinds
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        nonce.u i
    let s1 ← seed_engine.prime.Six.scale s i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.prime.Six) x.p i
    let v := index_mut_back s1
    ok (cont (iter1, { x with p := v }))

/-- [serac::deposits::at_nonce]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.at_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (blinds : items.Blinds)
  (nonce : items.Nonce) (x : deposits.Both) :
  Result deposits.Both
  := do
  loop
    (fun (iter1, x1) => deposits.at_nonce_loop.body blinds nonce iter1 x1)
    (iter, x)

/-- [serac::deposits::at_nonce]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.at_nonce
  (blinds : items.Blinds) (nonce : items.Nonce) : Result deposits.Both := do
  let x ← deposits.Both.zeros (256#usize, 0#usize)
  deposits.at_nonce_loop { start := 0#usize, «end» := 256#usize } blinds nonce
    x

/-- [serac::deposits::of_pool]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.of_pool_loop.body
  (share : key.Share) (layer : Slice (Array Std.U8 32#usize))
  (pool1 : Array Std.U8 64#usize) (blinds : items.Blinds)
  (kits1 : Slice items.Kit) (k : profile.Kind) (t : Std.Usize) (i : Std.Usize)
  (p : nunatak_cores.profile.Profile) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.U64)
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p2 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a6 : Array Std.U8 64#usize) (limits : view.Limits)
  (z : Array seed_engine.k.K 8#usize) (i2 : Std.U32) (i3 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some y =>
    let k1 ← Slice.index_usize kits1 y
    let x ← deposits.at_kit share.group.profile.t z blinds k1
    let out1 ←
      deposits.send
        ({
           group :=
             {
               profile := { kind := k, t, scale := i, cores := p, sealed := b },
               holders := a,
               setup := a1,
               kid := a2,
               pk := v,
               t := a3,
               a := m,
               tr := a4
             },
           me := i1,
           own := a5,
           s1 := v1,
           s2 := v2,
           ring := v3,
           gamma := v4,
           tag := p1,
           tags := p2,
           sigmas := v5,
           origin := o,
           keys := a6
         }, limits) layer pool1 (deposits.Places.Kit y) (i2, i3) x out
    ok (cont (iter1, out1))

/-- [serac::deposits::of_pool]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.of_pool_loop
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (blinds : items.Blinds) (kits1 : Slice items.Kit) (k : profile.Kind)
  (t : Std.Usize) (i : Std.Usize) (p : nunatak_cores.profile.Profile)
  (b : Bool) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a4 : Array Std.U8 64#usize) (i1 : Std.Usize) (a5 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.U64)
  (p1 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (p2 : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (o : seed_engine.keys.Origin)
  (a6 : Array Std.U8 64#usize) (limits : view.Limits)
  (z : Array seed_engine.k.K 8#usize) (out : alloc.vec.Vec Std.U8)
  (i2 : Std.U32) (i3 : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => deposits.of_pool_loop.body share layer pool1 blinds
      kits1 k t i p b a a1 a2 v a3 m a4 i1 a5 v1 v2 v3 v4 p1 p2 v5 o a6 limits
      z i2 i3 iter1 out1)
    (iter, out)

/-- [serac::deposits::of_pool]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.of_pool
  (p : (key.Share × view.Limits)) (layer : Slice (Array Std.U8 32#usize))
  (pool1 : Array Std.U8 64#usize) (blinds : items.Blinds)
  (kits1 : Slice items.Kit) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, limits) := p
  let s ← nunatak_cores.profile.Profile.small share.group.profile.cores
  let z ← seed_engine.k.K.powers s
  let i ← deposits.Places.bytes deposits.Places.Pool share.group.profile.t
  let i1 := Slice.len kits1
  let i2 ←
    deposits.Places.bytes (deposits.Places.Kit 0#usize) share.group.profile.t
  let i3 ← i1 * i2
  let i4 ← i + i3
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let k ← Slice.index_usize kits1 0#usize
  let k1 ← Slice.index_usize kits1 0#usize
  let b ← deposits.at_pool share blinds
  let out1 ←
    deposits.send p layer pool1 deposits.Places.Pool (k.signers, k1.preparers)
      b out
  let i5 := Slice.len kits1
  deposits.of_pool_loop share { start := 0#usize, «end» := i5 } layer pool1
    blinds kits1 share.group.profile.kind share.group.profile.t
    share.group.profile.scale share.group.profile.cores
    share.group.profile.sealed share.group.holders share.group.setup
    share.group.kid share.group.pk share.group.t share.group.a share.group.tr
    share.me share.own share.s1 share.s2 share.ring share.gamma share.tag
    share.tags share.sigmas share.origin share.keys limits z out1 k.signers
    k1.preparers

/-- [serac::deposits::of_nonces]: loop body 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop_body]
def _root_.serac.deposits.of_nonces_loop.body
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (blinds : items.Blinds) (batch : Array Std.U8 64#usize)
  (nonces1 : Slice items.Nonce) (share : key.Share) (limits : view.Limits)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let n ← Slice.index_usize nonces1 y
    let x ← deposits.at_nonce blinds n
    let n1 ← Slice.index_usize nonces1 y
    let n2 ← Slice.index_usize nonces1 y
    let out1 ←
      deposits.send (share, limits) layer pool1 (deposits.Places.Nonce batch y)
        (n1.signers, n2.preparers) x out
    ok (cont (iter1, out1))

/-- [serac::deposits::of_nonces]: loop 0:
    Source: 'serac/src/deposits.rs' -/
@[rust_loop]
def _root_.serac.deposits.of_nonces_loop
  (iter : core.ops.range.Range Std.Usize)
  (layer : Slice (Array Std.U8 32#usize)) (pool1 : Array Std.U8 64#usize)
  (blinds : items.Blinds) (batch : Array Std.U8 64#usize)
  (nonces1 : Slice items.Nonce) (share : key.Share) (limits : view.Limits)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => deposits.of_nonces_loop.body layer pool1 blinds batch
      nonces1 share limits iter1 out1)
    (iter, out)

/-- [serac::deposits::of_nonces]:
    Source: 'serac/src/deposits.rs' -/
def _root_.serac.deposits.of_nonces
  (p : (key.Share × view.Limits)) (layer : Slice (Array Std.U8 32#usize))
  (pool1 : Array Std.U8 64#usize) (blinds : items.Blinds)
  (batch : Array Std.U8 64#usize) (nonces1 : Slice items.Nonce) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (share, limits) := p
  let i := Slice.len nonces1
  let i1 ← deposits.Places.bytes (deposits.Places.Nonce batch 0#usize) 0#usize
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len nonces1
  deposits.of_nonces_loop { start := 0#usize, «end» := i3 } layer pool1 blinds
    batch nonces1 share limits out

end serac
