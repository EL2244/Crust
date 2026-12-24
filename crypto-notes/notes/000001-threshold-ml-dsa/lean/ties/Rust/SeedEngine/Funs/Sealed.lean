-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.CoreSrcArrayEquality
import Rust.SeedEngine.Funs.CoreSrcTuple
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.Keys
import Rust.SeedEngine.Funs.Program
import Rust.SeedEngine.Funs.SealedForm
import Rust.SeedEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::print]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.print
  (self : keys.Keys) :
  Result (Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  := do
  match self.seal with
  | none => ok none
  | some «seal» =>
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) «seal».print
    ok (some z)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::next_salt]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.next_salt
  (self : keys.Keys) (kid : Array Std.U8 64#usize)
  (share : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result ((Option (Array Std.U8 64#usize)) × keys.Keys)
  := do
  match self.seal with
  | none => ok (none, self)
  | some «seal» =>
    let s ← lift (Array.to_slice «seal».print)
    let s1 ← lift (Array.to_slice kid)
    let s2 ← lift (Array.to_slice share)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let a ← hash.digest (Rust.toStr "seed-engine/print") s3
    let print ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let count ← lift (core.num.U64.to_le_bytes «seal».drawn)
    let out := Array.repeat 64#usize 0#u8
    let i ← lift (UScalar.cast .U32 «seal».drawn)
    if i = core.num.U32.MAX
    then ok (none, self)
    else
      let i1 ← «seal».drawn + 1#u64
      let i2 ← lift (UScalar.cast .U8 self.me)
      let s4 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
      let s5 ← lift (Array.to_slice self.name)
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) print
      let s6 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let s7 ← lift (Array.to_slice count)
      let s8 ← lift (Array.to_slice fresh)
      let s9 ←
        lift (Array.to_slice (Array.make 5#usize [ s4, s5, s6, s7, s8 ]))
      let s10 ← hash.prf «seal».key (Rust.toStr "seed-engine/sealed-salt") s9
      let (s11, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let (_, s12) ← mldsa.keccak.Stream.squeeze s10 s11
      let out1 := to_slice_mut_back s12
      let a2 ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) out1
      ok (some a2, { self with «seal» := (some { «seal» with drawn := i1 }) })

/-- [seed_engine::sealed::STACK]
    Source: 'seed-engine/src/sealed.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.sealed.STACK : Result Std.Usize := 1#usize <<< 13#i32

/-- [seed_engine::sealed::rule::TAGS]
    Source: 'seed-engine/src/sealed.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.sealed.rule.TAGS : Result Std.U64 := 1#u64 <<< 34#i32

/-- [seed_engine::sealed::rule::SUM]
    Source: 'seed-engine/src/sealed.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.sealed.rule.SUM : Result Std.U64 := 1#u64 <<< 35#i32

/-- [seed_engine::sealed::{impl core::clone::Clone for seed_engine::sealed::Birth}::clone]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Birth.Insts.CoreCloneClone.clone
  (self : sealed.Birth) : Result sealed.Birth := do
  ok self

/-- Trait implementation: [seed_engine::sealed::{impl core::clone::Clone for seed_engine::sealed::Birth}]
    Source: 'seed-engine/src/sealed.rs' -/
@[reducible]
def _root_.seed_engine.sealed.Birth.Insts.CoreCloneClone : core.clone.Clone sealed.Birth := {
  clone := sealed.Birth.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::sealed::{impl core::marker::Copy for seed_engine::sealed::Birth}]
    Source: 'seed-engine/src/sealed.rs' -/
@[reducible]
def _root_.seed_engine.sealed.Birth.Insts.CoreMarkerCopy : core.marker.Copy sealed.Birth := {
  cloneInst := sealed.Birth.Insts.CoreCloneClone
}

/-- [seed_engine::sealed::{seed_engine::sealed::Process}::new]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Process.new
  (build : Array Std.U8 64#usize) : Result sealed.Process := do
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (Array Std.U8
      64#usize))
  ok
    {
      build,
      made := 0#u32,
      names := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
      digests := z
    }

/-- [seed_engine::sealed::{seed_engine::sealed::Process}::next]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Process.next
  (self : sealed.Process) :
  Result ((core.result.Result (sealed.Birth × (Slice ((Array Std.U8 64#usize) ×
    Std.Usize))) Abort) × sealed.Process)
  := do
  let o ← lift (U32.checked_add self.made 1#u32)
  let r ← core.option.Option.ok_or o Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref self.names
    ok (core.result.Result.Ok ({ build := self.build, number := self.made },
      s), { self with made := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.Birth × (Slice ((Array Std.U8 64#usize) × Std.Usize)))
        (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [seed_engine::sealed::{seed_engine::sealed::Process}::knows]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.Process.knows_loop.body
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (name1 : ((Array Std.U8 64#usize) × Std.Usize))
  (digest : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (known : Bool) (other : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) (Bool ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (known, other))
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × Std.Usize)) v i
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.eq (Array.Insts.CoreCmpPartialEqArray
        64#usize core.cmp.PartialEqU8) core.cmp.PartialEqUsize p name1
    if b
    then
      if other
      then ok (cont (iter1, known, true))
      else
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) z
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) v1 i
        let s ← lift (Array.to_slice a)
        let s1 ← lift (Array.to_slice digest)
        let b1 ← hash.same s s1
        ok (cont (iter1, true, ¬ b1))
    else ok (cont (iter1, known, other))

/-- [seed_engine::sealed::{seed_engine::sealed::Process}::knows]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.Process.knows_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (name1 : ((Array Std.U8 64#usize) × Std.Usize))
  (digest : Array Std.U8 64#usize) (known : Bool) (other : Bool) :
  Result (Bool × Bool)
  := do
  loop
    (fun (iter1, known1, other1) => sealed.Process.knows_loop.body v z name1
      digest iter1 known1 other1)
    (iter, known, other)

/-- [seed_engine::sealed::{seed_engine::sealed::Process}::knows]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Process.knows
  (self : sealed.Process) (name1 : ((Array Std.U8 64#usize) × Std.Usize))
  (digest : Array Std.U8 64#usize) :
  Result (Bool × Bool)
  := do
  let i := alloc.vec.Vec.len self.names
  sealed.Process.knows_loop { start := 0#usize, «end» := i } self.names
    self.digests name1 digest false false

/-- [seed_engine::sealed::{seed_engine::sealed::Process}::hold]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Process.hold
  (self : sealed.Process) (keys1 : keys.Keys) :
  Result ((core.result.Result keys.Keys Abort) × sealed.Process)
  := do
  let digest ← keys.Keys.digest keys1
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      digest
  let (known, other) ← sealed.Process.knows self (keys1.name, keys1.me) a
  if other
  then ok (core.result.Result.Err Abort.Used, self)
  else
    if known
    then ok (core.result.Result.Ok keys1, self)
    else
      let i := alloc.vec.Vec.len self.names
      let i1 ← i + 1#usize
      let v := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i1
      let all ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) v
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          all
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.digests
      let s := alloc.vec.Vec.deref v2
      let v3 ←
        alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 64#usize
          core.clone.CloneU8) v1 s
      let all1 := deref_mut_back v3
      let (v4, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          all1
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) digest
      let v5 ← alloc.vec.Vec.push v4 a1
      let v6 ← alloc.vec.Vec.push self.names (keys1.name, keys1.me)
      let all2 := deref_mut_back1 v5
      ok (core.result.Result.Ok keys1,
        { self with names := v6, digests := all2 })

/-- [seed_engine::sealed::filled]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.filled
  (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result Unit Abort)
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice lasting)
  let s1 ← lift (Array.to_slice a)
  let b ← hash.same s s1
  if b
  then ok (core.result.Result.Err Abort.Order)
  else ok (core.result.Result.Ok ())

/-- [seed_engine::sealed::{impl core::ops::drop::Drop for seed_engine::sealed::Hedge}::drop]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Hedge.Insts.CoreOpsDropDrop.drop
  (self : sealed.Hedge) : Result sealed.Hedge := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.key
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.marks
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.print
  ok { self with key := a, marks := v, print := a1 }

/-- Trait implementation: [seed_engine::sealed::{impl core::ops::drop::Drop for seed_engine::sealed::Hedge}]
    Source: 'seed-engine/src/sealed.rs' -/
@[reducible]
def _root_.seed_engine.sealed.Hedge.Insts.CoreOpsDropDrop : core.ops.drop.Drop sealed.Hedge := {
  drop := sealed.Hedge.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::sealed::{seed_engine::sealed::Hedge}::blank]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Hedge.blank (n : Std.Usize) : Result sealed.Hedge := do
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a1
      n
  let a2 := Array.repeat 64#usize 0#u8
  ok { key := a, marks := v, print := a2, drawn := 0#u64 }

/-- [seed_engine::sealed::printed]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.printed
  (keys1 : keys.Keys) («seal» : sealed.Hedge) (birth : sealed.Birth) :
  Result keys.Keys
  := do
  let stored ← keys.Keys.digest { keys1 with «seal» := (some «seal») }
  let s ← lift (Array.to_slice birth.build)
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      stored
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let a1 ← hash.digest (Rust.toStr "seed-engine/print-keys") s2
  let i ← lift (UScalar.cast .U64 birth.number)
  let i1 ← i <<< 32#i32
  ok { keys1 with «seal» := (some { «seal» with print := a1, drawn := i1 }) }

/-- [seed_engine::sealed::close]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.close
  (keys1 : keys.Keys) (lasting : Array Std.U8 32#usize)
  (marks : Slice (Array Std.U8 64#usize)) (birth : sealed.Birth) :
  Result keys.Keys
  := do
  let «seal» ← sealed.Hedge.blank keys1.terms.n
  let i ← lift (UScalar.cast .U8 keys1.me)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s1 ← lift (Array.to_slice keys1.name)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let a ← hash.short lasting (Rust.toStr "seed-engine/kept") s2
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «seal».marks)
  let s4 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 64#usize
      core.marker.CopyU8) s3 marks
  let v := deref_mut_back s4
  sealed.printed keys1 { «seal» with key := a, marks := v } birth

/-- [seed_engine::sealed::spent]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.spent (keys1 : keys.Keys) : Result keys.Keys := do
  match keys1.seal with
  | none => ok keys1
  | some «seal» =>
    ok
      { keys1 with «seal» := (some { «seal» with drawn := core.num.U64.MAX }) }

/-- [seed_engine::sealed::attach]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.attach
  (keys1 : keys.Keys) (lasting : Array Std.U8 32#usize)
  (process : sealed.Process) :
  Result ((core.result.Result keys.Keys Abort) × sealed.Process)
  := do
  let o ← keys.Keys.impl.origin keys1
  let b ← keys.Origin.Insts.CoreCmpPartialEqOrigin.eq o keys.Origin.Run
  if b
  then ok (core.result.Result.Err Abort.Order, process)
  else
    let s ← keys.Keys.family keys1
    let b1 ← core.slice.Slice.is_empty s
    if b1
    then
      let b2 ← sealed.Keys.sealed keys1
      if b2
      then ok (core.result.Result.Err Abort.Order, process)
      else
        let r ← sealed.filled lasting
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a := Array.repeat 64#usize 0#u8
          let marks ←
            alloc.vec.from_elem (core.clone.CloneArray 64#usize
              core.clone.CloneU8) a keys1.terms.n
          let (r1, process1) ← sealed.Process.next process
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue p =>
            let (birth, _) := p
            let s1 := alloc.vec.Vec.deref marks
            let k1 ← sealed.close keys1 lasting s1 birth
            sealed.Process.hold process1 k1
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                keys.Keys (core.convert.FromSame Abort) residual
            ok (r2, process1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keys.Keys (core.convert.FromSame Abort) residual
          ok (r1, process)
    else ok (core.result.Result.Err Abort.Order, process)

/-- [seed_engine::sealed::load]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.load_loop.body
  (b : Slice Std.U8) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    if l != i
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v l
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let i1 ← «at» + 64#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := «at», «end» := i1 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let at1 ← «at» + 64#usize
      let a1 := to_slice_mut_back s2
      let v1 := index_mut_back a1
      ok (cont (iter1, v1, at1))
    else ok (cont (iter1, v, «at»))

/-- [seed_engine::sealed::load]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.load_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, v1, at1) => sealed.load_loop.body b i iter1 v1 at1)
    (iter, v, «at»)

/-- [seed_engine::sealed::load]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.load
  (b : Slice Std.U8) (process : sealed.Process) :
  Result ((core.result.Result keys.Keys Abort) × sealed.Process)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Err Abort.Malformed, process)
  else
    let i ← Slice.index_usize b 0#usize
    if i = 0#u8
    then ok (core.result.Result.Err Abort.Malformed, process)
    else
      let i1 := Slice.len b
      let i2 ← Slice.index_usize b 0#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ← 64#usize * i3
      let i5 ← 96#usize + i4
      if i1 < i5
      then ok (core.result.Result.Err Abort.Malformed, process)
      else
        let i6 := Slice.len b
        let «end» ← i6 - 64#usize
        let i7 := Slice.len b
        let i8 ← i7 - 32#usize
        let i9 ← Slice.index_usize b 0#usize
        let i10 ← lift (UScalar.cast .Usize i9)
        let i11 ← 64#usize * i10
        let plain ← i8 - i11
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
            { «end» := plain }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let first ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) first
        let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let s2 ← sealed.turn s1
        let v2 := deref_mut_back1 s2
        let first1 := deref_mut_back v2
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) first1
        let s3 := alloc.vec.Vec.deref v3
        let r ← keys.Keys.decode s3
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let «seal» ← sealed.Hedge.blank val.terms.n
          let «at» ← plain + 32#usize
          let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut «seal».key)
          let s5 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := plain, «end» := «at» }
          let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
          let a := to_slice_mut_back s6
          let v4 ←
            sealed.load_loop { start := 0#usize, «end» := val.terms.n } b
              val.me «seal».marks «at»
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) first1
          let i12 ← plain - 64#usize
          let s7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) v5 { start := i12 }
          let z ← sealed.digest val { «seal» with key := a, marks := v4 } s7
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s8 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
          let s9 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := «end» }
          let b2 ← hash.same s8 s9
          if b2
          then
            let (r1, process1) ← sealed.Process.next process
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue p =>
              let (birth, _) := p
              let k1 ←
                sealed.printed val { «seal» with key := a, marks := v4 } birth
              sealed.Process.hold process1 k1
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  keys.Keys (core.convert.FromSame Abort) residual
              ok (r2, process1)
          else ok (core.result.Result.Err Abort.Malformed, process)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keys.Keys (core.convert.FromSame Abort) residual
          ok (r1, process)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::own]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.own
  (self : keys.Keys) (share : Array Std.U8 64#usize) :
  Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  match self.seal with
  | none => ok none
  | some «seal» =>
    let i ← lift (UScalar.cast .U8 self.me)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s1 ← lift (Array.to_slice self.name)
    let s2 ← lift (Array.to_slice share)
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let a ← hash.short «seal».key (Rust.toStr "seed-engine/own") s3
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    ok (some z)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::private]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.private
  (self : keys.Keys) (rid : Array Std.U8 64#usize) (place : Slice Std.U8)
  (out : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U8))
  := do
  match self.seal with
  | none => ok (core.result.Result.Err Abort.Order, out)
  | some «seal» =>
    let i ← lift (UScalar.cast .U8 self.me)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s1 ← lift (Array.to_slice self.name)
    let s2 ← lift (Array.to_slice rid)
    let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, place ]))
    let s4 ← hash.prf «seal».key (Rust.toStr "seed-engine/private") s3
    let (_, out1) ← mldsa.keccak.Stream.squeeze s4 out
    ok (core.result.Result.Ok (), out1)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::prints]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.prints
  (self : keys.Keys)
  (print : Option (zeroize.Zeroizing (Array Std.U8 64#usize))) :
  Result Bool
  := do
  match self.seal with
  | none => match print with
            | none => ok true
            | some _ => ok false
  | some «seal» =>
    match print with
    | none => ok false
    | some print1 =>
      let s ← lift (Array.to_slice «seal».print)
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) print1
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      hash.same s s1

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tag]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.tag
  (self : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (l : Std.Usize) (guards : Bool) :
  Result (Array Std.U8 32#usize)
  := do
  let ends ←
    if guards
    then
      do
      let i ← lift (UScalar.cast .U8 self.me)
      let i1 ← lift (UScalar.cast .U8 l)
      ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
    else
      do
      let i ← lift (UScalar.cast .U8 l)
      let i1 ← lift (UScalar.cast .U8 self.me)
      ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
  let out := Array.repeat 32#usize 0#u8
  let i ← lift (UScalar.cast .U16 r)
  let round ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice round)
  let s1 ← lift (Array.to_slice view)
  let s2 ← lift (Array.to_slice ends)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← keys.Keys.stream self l (Rust.toStr "seed-engine/seal-tag") s3
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  ok (to_slice_mut_back s6)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::others]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.others
  (self : keys.Keys) (set : Std.U32) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← 1#u32 <<< self.me
  let i1 ← lift (~~~ i)
  let i2 ← lift (set &&& i1)
  program.members i2

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tags_in]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.Keys.tags_in_loop.body
  (self : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let a ← sealed.Keys.tag self r view i1 false
    let s ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tags_in]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.Keys.tags_in_loop
  (iter : core.ops.range.Range Std.Usize) (self : keys.Keys) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (all : alloc.vec.Vec Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => sealed.Keys.tags_in_loop.body self r view all iter1
      out1)
    (iter, out)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tags_in]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.tags_in
  (self : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (guards : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let all ← sealed.Keys.others self guards
  let i := alloc.vec.Vec.len all
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := alloc.vec.Vec.len all
  sealed.Keys.tags_in_loop { start := 0#usize, «end» := i2 } self r view all
    out

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tags_out]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.Keys.tags_out_loop.body
  (self : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let a ← sealed.Keys.tag self r view i1 true
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tags_out]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.Keys.tags_out_loop
  (iter : core.ops.range.Range Std.Usize) (self : keys.Keys) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8)
  (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sealed.Keys.tags_out_loop.body self r view all iter1
      out1)
    (iter, out)

/-- [seed_engine::sealed::{seed_engine::keys::Keys}::tags_out]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.Keys.tags_out
  (self : keys.Keys) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (senders : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let all ← sealed.Keys.others self senders
  let i := alloc.vec.Vec.len all
  sealed.Keys.tags_out_loop { start := 0#usize, «end» := i } self r view out
    all

/-- [seed_engine::sealed::add_stream]: loop body 1:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.add_stream_loop0_loop0.body
  (block : Array Std.U8 136#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i =>
    let i1 ← Array.index_usize block i
    let i2 ← «at» + i
    let i3 ← Slice.index_usize message i2
    let i4 ← lift (i3 ^^^ i1)
    let s ← Slice.update message i2 i4
    ok (cont (iter1, s))

/-- [seed_engine::sealed::add_stream]: loop 1:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.add_stream_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (block : Array Std.U8 136#usize) («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, message1) => sealed.add_stream_loop0_loop0.body block «at»
      iter1 message1)
    (iter, message)

/-- [seed_engine::sealed::add_stream]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.add_stream_loop0.body
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (stream : mldsa.keccak.Stream) (block : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    mldsa.keccak.Stream × (Array Std.U8 136#usize)) ((Slice Std.U8) × (Array
    Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (message, block))
  | some b =>
    let «at» ← 136#usize * b
    let i := Slice.len message
    let i1 ← i - «at»
    let len ←
      if i1 < 136#usize
      then let i2 := Slice.len message
           i2 - «at»
      else ok 136#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
        { «end» := len }
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let block1 := index_mut_back s1
    let message1 ←
      sealed.add_stream_loop0_loop0 { start := 0#usize, «end» := len } message
        block1 «at»
    ok (cont (iter1, message1, stream1, block1))

/-- [seed_engine::sealed::add_stream]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.add_stream_loop0
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (stream : mldsa.keccak.Stream) (block : Array Std.U8 136#usize) :
  Result ((Slice Std.U8) × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, message1, stream1, block1) => sealed.add_stream_loop0.body
      iter1 message1 stream1 block1)
    (iter, message, stream, block)

/-- [seed_engine::sealed::add_stream]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.add_stream
  (guards : Std.U32) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (j : Std.Usize) (tags : Slice Std.U8) (message : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let head := Array.repeat 7#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) head
      { «end» := 4#usize }
  let a ← lift (core.num.U32.to_le_bytes guards)
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let head1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) head1
      { start := 4#usize, «end» := 6#usize }
  let i ← lift (UScalar.cast .U16 r)
  let a1 ← lift (core.num.U16.to_le_bytes i)
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let head2 := index_mut_back1 s5
  let i1 ← lift (UScalar.cast .U8 j)
  let head3 ← Array.update head2 6#usize i1
  let s6 ← lift (Array.to_slice head3)
  let s7 ← lift (Array.to_slice view)
  let s8 ← lift (Array.to_slice (Array.make 3#usize [ s6, s7, tags ]))
  let stream ← hash.oracle (Rust.toStr "seed-engine/seal") s8
  let block := Array.repeat 136#usize 0#u8
  let i2 := Slice.len message
  let i3 ← core.num.Usize.div_ceil i2 136#usize
  let (message1, block1) ←
    sealed.add_stream_loop0 { start := 0#usize, «end» := i3 } message stream
      block
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) block1
  ok message1

/-- [seed_engine::sealed::sum]: loop body 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop_body]
def _root_.seed_engine.sealed.sum_loop.body
  (tags : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize tags i
    let i2 ← i % 32#usize
    let i3 ← Array.index_usize out i2
    let i4 ← lift (i3 ^^^ i1)
    let a ← Array.update out i2 i4
    ok (cont (iter1, a))

/-- [seed_engine::sealed::sum]: loop 0:
    Source: 'seed-engine/src/sealed.rs' -/
@[rust_loop]
def _root_.seed_engine.sealed.sum_loop
  (iter : core.ops.range.Range Std.Usize) (tags : Slice Std.U8)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => sealed.sum_loop.body tags iter1 out1)
    (iter, out)

/-- [seed_engine::sealed::sum]:
    Source: 'seed-engine/src/sealed.rs' -/
def _root_.seed_engine.sealed.sum (tags : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  let i := Slice.len tags
  sealed.sum_loop { start := 0#usize, «end» := i } tags out

end seed_engine
