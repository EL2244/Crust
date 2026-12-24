-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::mark]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.mark
  (self : keys.Keys) (l : Std.Usize) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  match self.seal with
  | none => ok x
  | some «seal» =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) «seal».marks l
    let s ← lift (Array.to_slice a)
    mldsa.keccak.Xof.absorb x s

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::sealed]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.sealed (self : keys.Keys) : Result Bool := do
  ok (core.option.Option.is_some self.seal)

/-- [seed_engine::sealed::turn]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.turn_loop.body
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (~~~ i1)
    let s ← Slice.update b i i2
    ok (cont (iter1, s))

/-- [seed_engine::sealed::turn]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.turn_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, b1) => sealed.turn_loop.body iter1 b1)
    (iter, b)

/-- [seed_engine::sealed::turn]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.turn (b : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len b
  let i1 ← i - 64#usize
  let i2 := Slice.len b
  sealed.turn_loop { start := i1, «end» := i2 } b

/-- [seed_engine::sealed::put_marks]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.put_marks_loop.body
  (i : Std.Usize) («seal» : sealed.Hedge)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != i
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) «seal».marks l
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::sealed::put_marks]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.put_marks_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  («seal» : sealed.Hedge) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sealed.put_marks_loop.body i «seal» iter1 out1)
    (iter, out)

/-- [seed_engine::sealed::put_marks]:
    Source: 'seed-engine/src/sealed.rs' -/
@[reducible]
def _root_.seed_engine.sealed.put_marks
  (keys1 : keys.Keys) («seal» : sealed.Hedge) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  sealed.put_marks_loop { start := 0#usize, «end» := keys1.terms.n } 
    keys1.me «seal» out

/-- [seed_engine::sealed::digest]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.digest
  (keys1 : keys.Keys) («seal» : sealed.Hedge) (plain : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let i ← 64#usize * keys1.terms.n
  let i1 ← 32#usize + i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let i2 ← lift (UScalar.cast .U8 keys1.me)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let s1 ← lift (Array.to_slice keys1.name)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let a ← hash.short «seal».key (Rust.toStr "seed-engine/print-mark") s2
  let s3 ← lift (Array.to_slice a)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s3
  let b1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let v4 ← sealed.put_marks keys1 «seal» v3
  let b2 := deref_mut_back1 v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b2
  let s4 := alloc.vec.Vec.deref v5
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ plain, s4 ]))
  let a1 ← hash.digest (Rust.toStr "seed-engine/sealed-form") s5
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1

/-- [seed_engine::sealed::append]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.append
  (keys1 : keys.Keys) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match keys1.seal with
  | none => ok out
  | some «seal» =>
    let i := alloc.vec.Vec.len out
    let i1 ← i - 64#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out { start := i1 }
    let «end» ← sealed.digest keys1 «seal» s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← sealed.turn s1
    let out1 := deref_mut_back s2
    let s3 ← lift (Array.to_slice «seal».key)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
    let out3 ← sealed.put_marks keys1 «seal» out2
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) «end»
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s4

end seed_engine
