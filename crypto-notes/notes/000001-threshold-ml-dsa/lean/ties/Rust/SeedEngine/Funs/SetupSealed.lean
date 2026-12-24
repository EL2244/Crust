-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.CoreSrcArrayEquality
import Rust.SeedEngine.Funs.CoreSrcTuple
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.Sealed
import Rust.SeedEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::setup::sealed::digest_of]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.digest_of
  (ciphertext : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ ciphertext ]))
  hash.digest (Rust.toStr "seed-engine/ciphertext") s

/-- [seed_engine::setup::sealed::{seed_engine::setup::sealed::Sealing}::close]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.Sealing.close
  (self : setup.sealed.Sealing) (keys1 : keys.Keys) : Result keys.Keys := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.lasting
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.held
  let s := alloc.vec.Vec.deref v
  let k1 ← sealed.close keys1 a s self.birth
  sealed.spent k1

/-- [seed_engine::setup::sealed::{seed_engine::setup::Setup}::rename]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.Setup.rename
  (self : setup.Setup) :
  Result ((core.result.Result Unit Abort) × setup.Setup)
  := do
  match self.sealing with
  | none => ok (core.result.Result.Ok (), self)
  | some sealing =>
    let s ← lift (Array.to_slice self.keys.name)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← hash.digest (Rust.toStr "seed-engine/sealed-name") s1
    let s2 := alloc.vec.Vec.deref sealing.names
    let b ←
      core.slice.Slice.contains (Pair.Insts.CoreCmpPartialEqPair
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
        core.cmp.PartialEqUsize) s2 (a, self.keys.me)
    if b
    then
      ok (core.result.Result.Err Abort.Used,
        { self with keys := { self.keys with «name» := a } })
    else
      ok (core.result.Result.Ok (),
        { self with keys := { self.keys with «name» := a } })

/-- [seed_engine::setup::sealed::{seed_engine::setup::Setup}::sends]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.Setup.sends
  (self : setup.Setup) (l : Std.Usize) (ciphertext : Slice Std.U8) :
  Result setup.Setup
  := do
  match self.sealing with
  | none => ok self
  | some sealing =>
    let a ← setup.sealed.digest_of ciphertext
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        sealing.held
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v l
    let v1 := index_mut_back a
    let z := deref_mut_back v1
    ok { self with sealing := (some { sealing with held := z }) }

/-- [seed_engine::setup::sealed::{seed_engine::setup::Setup}::binds]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.Setup.binds
  (self : setup.Setup) (l : Std.Usize) (ciphertext : Slice Std.U8)
  (theirs : Array Std.U8 32#usize) :
  Result setup.Setup
  := do
  match self.sealing with
  | none => ok self
  | some sealing =>
    match self.keys.seal with
    | none => ok self
    | some «seal» =>
      let got ← setup.sealed.digest_of ciphertext
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          sealing.held
      let sent ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v l
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.held
      let mine ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 l
      let (ends, first, second, low, high) ←
        if self.keys.me < l
        then
          do
          let i ← lift (UScalar.cast .U8 self.keys.me)
          let i1 ← lift (UScalar.cast .U8 l)
          ok ((Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize), sent, got,
            mine, theirs)
        else
          do
          let i ← lift (UScalar.cast .U8 l)
          let i1 ← lift (UScalar.cast .U8 self.keys.me)
          ok ((Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize), got, sent,
            theirs, mine)
      let s ← lift (Array.to_slice (Array.make 2#usize [ first, second ]))
      let s1 ← core.slice.SliceArray.as_flattened s
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
      let a ← hash.digest (Rust.toStr "seed-engine/ciphertexts") s2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) «seal».marks l
      let s3 ← lift (Array.to_slice self.keys.name)
      let s4 ← lift (Array.to_slice ends)
      let s5 ← lift (Array.to_slice (Array.make 2#usize [ first, second ]))
      let s6 ← core.slice.SliceArray.as_flattened s5
      let s7 ← lift (Array.to_slice low)
      let s8 ← lift (Array.to_slice high)
      let s9 ←
        lift (Array.to_slice (Array.make 5#usize [ s3, s4, s6, s7, s8 ]))
      let key ← hash.oracle (Rust.toStr "seed-engine/sealed-pair") s9
      let (a1, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) self.keys.pairs l
      let (s10, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let (_, s11) ← mldsa.keccak.Stream.squeeze key s10
      let a2 := to_slice_mut_back s11
      let v2 := index_mut_back1 a2
      let v3 := index_mut_back a
      ok
        {
          self
            with
            keys :=
              {
                self.keys
                  with
                  pairs := v2, «seal» := (some { «seal» with marks := v3 })
              }
        }

/-- [seed_engine::setup::sealed::{seed_engine::setup::Setup}::echoes]:
    Source: 'seed-engine/src/setup/sealed.rs' -/
def _root_.seed_engine.setup.sealed.Setup.echoes
  (self : setup.Setup) (l : Std.Usize) (both : Array Std.U8 64#usize) :
  Result setup.Setup
  := do
  match self.sealing with
  | none => ok self
  | some sealing =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        sealing.held
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v l
    let v1 := index_mut_back both
    let z := deref_mut_back v1
    ok { self with sealing := (some { sealing with held := z }) }

end seed_engine
