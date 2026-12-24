-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.Rule
import Rust.FrazilLarge.Funs.Stock
import Rust.FrazilLarge.Funs.View
import Rust.FrazilLarge.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::list::{impl core::ops::drop::Drop for frazil_large::list::List}::drop]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.Insts.CoreOpsDropDrop.drop
  (self : list.List) : Result list.List := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.points
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.chain
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.wrap
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.keys
  ok { self with points := v, chain := a, wrap := a1, keys := v1 }

/-- Trait implementation: [frazil_large::list::{impl core::ops::drop::Drop for frazil_large::list::List}]
    Source: 'frazil-large/src/list.rs' -/
@[reducible]
def _root_.frazil_large.list.List.Insts.CoreOpsDropDrop : core.ops.drop.Drop list.List := {
  drop := list.List.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_large::list::{frazil_large::list::Signer}::new]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.new
  (share : key.Share) (keys : large_engine.keys.Keys) :
  Result list.Signer
  := do
  let layer ← large_engine.keys.Keys.layer keys share.group.kid
  let (b, v, loads) ←
    if share.group.profile.absent
    then ok (true, share.vectors, alloc.vec.Vec.new stock.Load)
    else
      do
      let a := Array.repeat 64#usize 0#u8
      let p ←
        large_engine.base.Planes.Insts.CoreCloneClone.clone
          large_engine.base.Small.Insts.CoreCloneClone
          large_engine.base.Small.Insts.Large_engineBaseBaseU32
          core.clone.CloneU32 share.vectors.ring
      let l ← stock.Load.new a share.group.profile p share.vectors.turns
      let loads1 ← alloc.vec.Vec.push (alloc.vec.Vec.new stock.Load) l
      ok (false, share.vectors, loads1)
  let table ←
    view.offsets
      { share.group with profile := { share.group.profile with absent := b } }
  let readers ← view.readers
  ok
    {
      share :=
        {
          share
            with
            group :=
              {
                share.group
                  with
                  profile := { share.group.profile with absent := b }
              },
            vectors := v
        },
      keys,
      layer,
      table,
      readers,
      loads,
      without := (0#u64, 0#u64)
    }

/-- [frazil_large::list::{frazil_large::list::Signer}::load]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.Signer.load_loop.body
  (v : alloc.vec.Vec stock.Load) (first : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := core.option.Option.is_none out
    if b
    then
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Load)
          v i
      let b1 ← stock.begins l.digest first
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::list::{frazil_large::list::Signer}::load]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.Signer.load_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Load)
  (first : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => list.Signer.load_loop.body v first iter1 out1)
    (iter, out)

/-- [frazil_large::list::{frazil_large::list::Signer}::load]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.load
  (self : list.Signer) (first : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.loads
  list.Signer.load_loop { start := 0#usize, «end» := i } self.loads first none

/-- [frazil_large::list::{frazil_large::list::Signer}::holds]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.holds
  (self : list.Signer) (rule1 : Std.U64) : Result Bool := do
  let (i, _) := self.without
  rule.holds i rule1

/-- [frazil_large::list::{frazil_large::list::Signer}::number]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.Signer.number_loop0_loop0.body
  (pick : moulin_core.pick.Pick) (attempt : stock.Attempt) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : Array (Array Std.U64 8#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 6#usize)) (moulin_core.pick.Pick × stock.Attempt × (Array (Array
    Std.U64 8#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, attempt, parts))
  | some k =>
    let i ← 64#usize * c
    let i1 ← k / 4#usize
    let i2 ← i + i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        attempt.u i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← Array.index_usize pick.c k
    let i6 ← lift (IScalar.hcast .U64 i5)
    let term ← lift (core.num.U64.wrapping_mul i4 i6)
    let i7 ← k % 4#usize
    let a ← Array.index_usize parts i7
    let i8 ← Array.index_usize a c
    let i9 ← term <<< 47#i32
    let i10 ← lift (core.num.U64.wrapping_add i8 i9)
    let i11 ← k % 4#usize
    let (a1, index_mut_back) ← Array.index_mut_usize parts i11
    let a2 ← Array.update a1 c i10
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [frazil_large::list::{frazil_large::list::Signer}::number]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.Signer.number_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (attempt : stock.Attempt) (parts : Array (Array Std.U64 8#usize) 6#usize)
  (c : Std.Usize) :
  Result (moulin_core.pick.Pick × stock.Attempt × (Array (Array Std.U64
    8#usize) 6#usize))
  := do
  loop
    (fun (iter1, parts1) => list.Signer.number_loop0_loop0.body pick attempt c
      iter1 parts1)
    (iter, parts)

/-- [frazil_large::list::{frazil_large::list::Signer}::number]: loop body 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.Signer.number_loop0_loop1.body
  (pick : moulin_core.pick.Pick)
  (gamma : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : Array (Array Std.U64 8#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    8#usize) 6#usize)) (moulin_core.pick.Pick × (Array (Array Std.U64 8#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, parts))
  | some i =>
    let i1 ←
      if i = 0#usize
      then Array.index_usize pick.cc 0#usize
      else do
           let i2 ← Array.index_usize pick.cc i
           2#i64 * i2
    let i2 ← lift (IScalar.hcast .U64 i1)
    let weight ← lift (core.num.U64.wrapping_mul i2 profile.FACTOR)
    let a ← Array.index_usize parts 4#usize
    let i3 ← Array.index_usize a c
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 gamma c
    let i4 ← Slice.index_usize s i
    let i5 ← lift (core.num.U64.wrapping_mul i4 weight)
    let i6 ← lift (core.num.U64.wrapping_add i3 i5)
    let (a1, index_mut_back) ← Array.index_mut_usize parts 4#usize
    let a2 ← Array.update a1 c i6
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [frazil_large::list::{frazil_large::list::Signer}::number]: loop 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.Signer.number_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (parts : Array (Array Std.U64 8#usize) 6#usize)
  (gamma : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (c : Std.Usize) :
  Result (moulin_core.pick.Pick × (Array (Array Std.U64 8#usize) 6#usize))
  := do
  loop
    (fun (iter1, parts1) => list.Signer.number_loop0_loop1.body pick gamma c
      iter1 parts1)
    (iter, parts)

/-- [frazil_large::list::{frazil_large::list::Signer}::number]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.Signer.number_loop0.body
  (kit : stock.Kit)
  (gamma : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (attempt : stock.Attempt) (parts : Array (Array Std.U64 8#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.pick.Pick
    × stock.Attempt × (Array (Array Std.U64 8#usize) 6#usize)) (stock.Kit ×
    (Array (Array Std.U64 8#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kit, parts))
  | some c =>
    let (pick1, attempt1, parts1) ←
      list.Signer.number_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        pick attempt parts c
    let (pick2, parts2) ←
      list.Signer.number_loop0_loop1
        { start := 0#usize, «end» := profile.GAMMA } pick1 parts1 gamma c
    let a ← Array.index_usize parts2 kit.lane
    let i ← Array.index_usize a c
    let i1 ← Array.index_usize kit.rho c
    let i2 ← lift (core.num.U64.wrapping_add i i1)
    let (a1, index_mut_back) ← Array.index_mut_usize parts2 kit.lane
    let a2 ← Array.update a1 c i2
    let a3 := index_mut_back a2
    ok (cont (iter1, pick2, attempt1, a3))

/-- [frazil_large::list::{frazil_large::list::Signer}::number]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.Signer.number_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (attempt : stock.Attempt) (kit : stock.Kit)
  (parts : Array (Array Std.U64 8#usize) 6#usize)
  (gamma : large_engine.base.Planes large_engine.base.Wide Std.U64) :
  Result (stock.Kit × (Array (Array Std.U64 8#usize) 6#usize))
  := do
  loop
    (fun (iter1, pick1, attempt1, parts1) => list.Signer.number_loop0.body kit
      gamma iter1 pick1 attempt1 parts1)
    (iter, pick, attempt, parts)

/-- [frazil_large::list::{frazil_large::list::Signer}::number]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.number
  (self : list.Signer) (pick : moulin_core.pick.Pick) (attempt : stock.Attempt)
  (kit : stock.Kit) :
  Result (Array Std.U64 8#usize)
  := do
  let a := Array.repeat 8#usize 0#u64
  let parts := Array.repeat 6#usize a
  let (kit1, parts1) ←
    list.Signer.number_loop0 { start := 0#usize, «end» := 8#usize } pick
      attempt kit parts self.share.vectors.gamma
  let i ← rule.COVER
  let b ← list.Signer.holds self i
  let parts2 ← if b
               then Array.update parts1 5#usize kit1.cover
               else ok parts1
  let a1 ← Array.index_usize self.readers 0#usize
  let b1 ← Array.index_usize self.readers 1#usize
  let c ← Array.index_usize self.readers 2#usize
  let d ← Array.index_usize self.readers 3#usize
  let e ← Array.index_usize self.readers 4#usize
  let a2 ← large_engine.points.constant 1#u64
  let s ← lift (Array.to_slice (Array.make 6#usize [ a1, b1, c, d, e, a2 ]))
  let s1 ← lift (Array.to_slice parts2)
  let out ← view.combine s s1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) parts2
  ok out

/-- [frazil_large::list::respond]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.respond_loop0_loop0.body
  (pick : moulin_core.pick.Pick) (load : Slice Std.U32) (each : Std.Usize)
  (turns : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64)
    (moulin_core.pick.Pick × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pick, sum))
  | some e =>
    let i1 ← Array.index_usize pick.c e
    if i1 != 0#i64
    then
      let i2 ← 2#usize * each
      let i3 ← e % turns
      let i4 ← 5#usize * i3
      let i5 ← i / each
      let i6 ← i4 + i5
      let i7 ← i2 * i6
      let i8 ← i7 + each
      let i9 ← i % each
      let i10 ← i8 + i9
      let i11 ← e / turns
      let i12 ← i10 - i11
      let x ← Slice.index_usize load i12
      let i13 ← Array.index_usize pick.c e
      let x1 ←
        if i13 < 0#i64
        then ok (core.num.U32.wrapping_sub mldsa.ring.Q x)
        else ok x
      let i14 ← lift (UScalar.cast .U64 x1)
      let sum1 ← lift (core.num.U64.wrapping_add sum i14)
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [frazil_large::list::respond]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.respond_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (load : Slice Std.U32) (each : Std.Usize) (turns : Std.Usize) (i : Std.Usize)
  (sum : Std.U64) :
  Result (moulin_core.pick.Pick × Std.U64)
  := do
  loop
    (fun (iter1, sum1) => list.respond_loop0_loop0.body pick load each turns i
      iter1 sum1)
    (iter, sum)

/-- [frazil_large::list::respond]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.respond_loop0.body
  (mu : Slice Std.U32) (load : Slice Std.U32) (each : Std.Usize)
  (turns : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pick : moulin_core.pick.Pick) (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.pick.Pick
    × (Slice Std.U32)) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Slice.index_usize mu i
    let sum ← lift (UScalar.cast .U64 i1)
    let (pick1, sum1) ←
      list.respond_loop0_loop0 { start := 0#usize, «end» := 256#usize } pick
        load each turns i sum
    let i2 ← mldsa.ring.reduce sum1
    let s ← Slice.update z i i2
    ok (cont (iter1, pick1, s))

/-- [frazil_large::list::respond]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (pick : moulin_core.pick.Pick)
  (mu : Slice Std.U32) (load : Slice Std.U32) (z : Slice Std.U32)
  (each : Std.Usize) (turns : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, pick1, z1) => list.respond_loop0.body mu load each turns iter1
      pick1 z1)
    (iter, pick, z)

/-- [frazil_large::list::respond]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.respond
  (pick : moulin_core.pick.Pick) (mu : Slice Std.U32) (load : Slice Std.U32)
  (z : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len mu
  let each ← i / 5#usize
  let turns ← 256#usize / each
  let i1 := Slice.len z
  list.respond_loop0 { start := 0#usize, «end» := i1 } pick mu load z each
    turns

/-- [frazil_large::list::{frazil_large::list::Signer}::response]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.response
  (pick : moulin_core.pick.Pick) (attempt : stock.Attempt) (load : stock.Load)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len attempt.mu
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let s := alloc.vec.Vec.deref attempt.mu
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) load.turns
  let s1 := alloc.vec.Vec.deref v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s3 ← list.respond pick s s1 s2
  let v3 := deref_mut_back1 s3
  let z1 := deref_mut_back v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let s4 := alloc.vec.Vec.deref v4
  seed_engine.wire.put_values out s4 23#usize

/-- [frazil_large::list::{frazil_large::list::Signer}::key]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.key
  (self : list.Signer) (what : Std.U8) (d : Array Std.U8 64#usize)
  (position : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice self.share.group.kid)
  let s1 ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let i1 ← lift (UScalar.cast .U8 self.share.me)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ what, i, i1 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let a ← seed_engine.hash.short self.share.own (Rust.toStr "frazil-large/key") s3
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [frazil_large::list::{frazil_large::list::Signer}::mac]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.Signer.mac
  (self : list.Signer) (d : Array Std.U8 64#usize) («from» : Std.Usize)
  («to» : Std.Usize) (points : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice self.share.group.kid)
  let s1 ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 «from»)
  let i1 ← lift (UScalar.cast .U8 «to»)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
  let i2 ← «from» + «to»
  let i3 ← i2 - self.share.me
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) v i3
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, points ]))
  seed_engine.hash.short a (Rust.toStr "frazil-large/mac") s3

/-- [frazil_large::list::both]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.both_loop0.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (gap : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let gap1 ← lift (gap ||| i3)
    ok (cont (iter1, gap1))

/-- [frazil_large::list::both]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.both_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (gap : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, gap1) => list.both_loop0.body a b iter1 gap1)
    (iter, gap)

/-- [frazil_large::list::both]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.both_loop1.body
  (c : Slice Std.U8) (d : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (gap : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let i1 ← Slice.index_usize c i
    let i2 ← Slice.index_usize d i
    let i3 ← lift (i1 ^^^ i2)
    let gap1 ← lift (gap ||| i3)
    ok (cont (iter1, gap1))

/-- [frazil_large::list::both]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.both_loop1
  (iter : core.ops.range.Range Std.Usize) (c : Slice Std.U8) (d : Slice Std.U8)
  (gap : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, gap1) => list.both_loop1.body c d iter1 gap1)
    (iter, gap)

/-- [frazil_large::list::both]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.both
  (p : ((Slice Std.U8) × (Slice Std.U8)))
  (p1 : ((Slice Std.U8) × (Slice Std.U8))) :
  Result Bool
  := do
  let (a, b) := p
  let (c, d) := p1
  let i := Slice.len a
  let gap ← list.both_loop0 { start := 0#usize, «end» := i } a b 0#u8
  let i1 := Slice.len c
  let gap1 ← list.both_loop1 { start := 0#usize, «end» := i1 } c d gap
  ct.open core.core.marker.CopyBool (gap1 = 0#u8)

/-- [frazil_large::list::add_mac]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.add_mac_loop.body
  (mac : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize mac k
    let i1 ← Array.index_usize sum k
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update sum k i2
    ok (cont (iter1, a))

/-- [frazil_large::list::add_mac]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.add_mac_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 32#usize)
  (mac : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.add_mac_loop.body mac iter1 sum1)
    (iter, sum)

/-- [frazil_large::list::add_mac]:
    Source: 'frazil-large/src/list.rs' -/
@[reducible]
def _root_.frazil_large.list.add_mac
  (sum : Array Std.U8 32#usize) (mac : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  list.add_mac_loop { start := 0#usize, «end» := 32#usize } sum mac

/-- [frazil_large::list::extend]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.extend_loop0_loop0.body
  (b : Slice Std.U8) (each : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize))) (Slice (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i1 ← k - 1#usize
    let i2 ← each * i1
    let i3 ← view.POINT * i
    let i4 ← i2 + i3
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i4 }
    let a ← view.take_point s
    let s1 ← Slice.update x k a
    ok (cont (iter1, s1))

/-- [frazil_large::list::extend]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.extend_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (b : Slice Std.U8) (each : Std.Usize) (i : Std.Usize) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, x1) => list.extend_loop0_loop0.body b each i iter1 x1)
    (iter, x)

/-- [frazil_large::list::extend]: loop body 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.extend_loop0_loop1.body
  (weights : Slice (Array Std.U64 8#usize)) (x : Slice (Array Std.U64 8#usize))
  (known : Std.Usize) (each : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rest : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k =>
    let i1 ← known * k
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U64
        8#usize)) weights { start := i1 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 8#usize))
        s { «end» := known }
    let point ← view.combine s1 x
    let i2 ← each * k
    let i3 ← view.POINT * i
    let i4 ← i2 + i3
    let (s2, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rest
        { start := i4 }
    let (s3, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
        { «end» := view.POINT }
    let a ← view.put_point point
    let s4 ← lift (Array.to_slice a)
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let s6 := index_mut_back1 s5
    let rest1 := index_mut_back s6
    ok (cont (iter1, rest1))

/-- [frazil_large::list::extend]: loop 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.extend_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.U64 8#usize)) (x : Slice (Array Std.U64 8#usize))
  (rest : Slice Std.U8) (known : Std.Usize) (each : Std.Usize) (i : Std.Usize)
  :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, rest1) => list.extend_loop0_loop1.body weights x known each i
      iter1 rest1)
    (iter, rest)

/-- [frazil_large::list::extend]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.extend_loop0.body
  (weights : Slice (Array Std.U64 8#usize)) (own : Slice Std.U8)
  (b : Slice Std.U8) (known : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (values : alloc.vec.Vec Std.U8) (rest : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize)) × (alloc.vec.Vec Std.U8) × (Slice Std.U8)) ((Slice (Array Std.U64
    8#usize)) × (alloc.vec.Vec Std.U8) × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, values, rest))
  | some i =>
    let i1 ← view.POINT * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) own
        { start := i1 }
    let a ← view.take_point s
    let s1 ← Slice.update x 0#usize a
    let x1 ←
      list.extend_loop0_loop0 { start := 1#usize, «end» := known } s1 b each i
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 8#usize))
        weights { «end» := known }
    let a1 ← view.combine s2 x1
    let i2 ← view.trace a1
    let a2 ← lift (core.num.U64.to_le_bytes i2)
    let s3 ← lift (Array.to_slice a2)
    let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 values s3
    let i3 := Slice.len weights
    let i4 ← i3 / known
    let rest1 ←
      list.extend_loop0_loop1 { start := 1#usize, «end» := i4 } weights x1 rest
        known each i
    ok (cont (iter1, x1, values1, rest1))

/-- [frazil_large::list::extend]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.extend_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice (Array Std.U64 8#usize)) (x : Slice (Array Std.U64 8#usize))
  (values : alloc.vec.Vec Std.U8) (rest : Slice Std.U8) (own : Slice Std.U8)
  (b : Slice Std.U8) (known : Std.Usize) (each : Std.Usize) :
  Result ((Slice (Array Std.U64 8#usize)) × (alloc.vec.Vec Std.U8) × (Slice
    Std.U8))
  := do
  loop
    (fun (iter1, x1, values1, rest1) => list.extend_loop0.body weights own b
      known each iter1 x1 values1 rest1)
    (iter, x, values, rest)

/-- [frazil_large::list::extend]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.extend
  (weights : Slice (Array Std.U64 8#usize))
  (t : ((Slice Std.U8) × (Slice Std.U8) × Std.Usize))
  (x : Slice (Array Std.U64 8#usize)) (values : alloc.vec.Vec Std.U8)
  (rest : Slice Std.U8) :
  Result ((Slice (Array Std.U64 8#usize)) × (alloc.vec.Vec Std.U8) × (Slice
    Std.U8))
  := do
  let (own, b, n) := t
  let known := Slice.len x
  let each ← view.POINT * n
  list.extend_loop0 { start := 0#usize, «end» := n } weights x values rest own
    b known each

/-- [frazil_large::list::{frazil_large::list::List}::put]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.put_loop0_loop0.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a3 : Array Std.U8 64#usize) (me : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a5 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a6 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p1 : (Std.U64 × Std.U64)) (iter : core.ops.range.Range Std.Usize)
  (terms : Slice seed_engine.k.K) (pads : mldsa.keccak.Stream)
  (pad : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K) × mldsa.keccak.Stream × seed_engine.k.K) (Slice
    seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some t =>
    let (pads1, pad1, iter2) ←
      if t = 0#usize
      then
        do
        let (pad2, pads2) ← seed_engine.k.K.draw pads
        ok (pads2, pad2, iter1)
      else
        do
        let i ← rule.OWNER
        let b ←
          list.Signer.holds
            {
              share :=
                {
                  group :=
                    {
                      profile := p,
                      setup := a,
                      kid := a1,
                      pk := v,
                      t := a2,
                      a := m,
                      tr := a3
                    },
                  me,
                  own := a4,
                  vectors := v1,
                  keys := a5
                },
              keys := k,
              layer := z,
              table := ot,
              readers := a6,
              loads := v2,
              without := p1
            } i
        let (s, k1) ←
          if b
          then
            do
            let (pad2, pads2) ← seed_engine.k.K.draw pads
            ok (pads2, pad2)
          else ok (pads, pad)
        ok (s, k1, iter1)
    let k1 ← Slice.index_usize terms t
    let k2 ← seed_engine.k.K.plus k1 pad1
    let s ← Slice.update terms t k2
    ok (cont (iter2, s, pads1, pad1))

/-- [frazil_large::list::{frazil_large::list::List}::put]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.put_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a2 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a3 : Array Std.U8 64#usize) (me : Std.Usize)
  (a4 : Array Std.U8 32#usize) (v1 : key.Vectors) (a5 : Array Std.U8 64#usize)
  (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a6 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p1 : (Std.U64 × Std.U64)) (terms : Slice seed_engine.k.K)
  (pads : mldsa.keccak.Stream) (pad : seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1, pads1, pad1) => list.List.put_loop0_loop0.body p a a1
      v a2 m a3 me a4 v1 a5 k z ot a6 v2 p1 iter1 terms1 pads1 pad1)
    (iter, terms, pads, pad)

/-- [frazil_large::list::{frazil_large::list::List}::put]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.put_loop0.body
  (signer : list.Signer) (v : alloc.vec.Vec Std.Usize) (g : key.Group)
  (me : Std.Usize) (a : Array Std.U8 32#usize) (v1 : key.Vectors)
  (a1 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a2 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (d : Array Std.U8 64#usize) (what : Std.U8)
  («at» : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (terms : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    if l != signer.share.me
    then
      let s ← lift (Array.to_slice g.kid)
      let s1 ← lift (Array.to_slice d)
      let i1 ←
        core.cmp.Ord.min.trait_default core.cmp.OrdUsize signer.share.me l
      let i2 ← lift (UScalar.cast .U8 i1)
      let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize signer.share.me l
      let i4 ← lift (UScalar.cast .U8 i3)
      let s2 ←
        lift (Array.to_slice (Array.make 4#usize [ what, «at», i2, i4 ]))
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          z
      let a3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v3 l
      let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
      let pads ← seed_engine.hash.prf a3 (Rust.toStr "frazil-large/pad") s3
      let i5 := Slice.len terms
      let terms1 ←
        list.List.put_loop0_loop0 { start := 0#usize, «end» := i5 } g.profile
          g.setup g.kid g.pk g.t g.a g.tr me a v1 a1 k z ot a2 v2 p terms pads
          seed_engine.k.K.ZERO
      ok (cont (iter1, terms1))
    else ok (cont (iter1, terms))

/-- [frazil_large::list::{frazil_large::list::List}::put]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.put_loop0
  (signer : list.Signer) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (g : key.Group) (me : Std.Usize)
  (a : Array Std.U8 32#usize) (v1 : key.Vectors) (a1 : Array Std.U8 64#usize)
  (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a2 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (terms : Slice seed_engine.k.K)
  (d : Array Std.U8 64#usize) (what : Std.U8) («at» : Std.U8) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.List.put_loop0.body signer v g me a v1 a1 k z
      ot a2 v2 p d what «at» iter1 terms1)
    (iter, terms)

/-- [frazil_large::list::{frazil_large::list::List}::put]: loop body 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.put_loop1.body
  (terms : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let k ← Slice.index_usize terms t
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [frazil_large::list::{frazil_large::list::List}::put]: loop 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.put_loop1
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.put_loop1.body terms iter1 out1)
    (iter, out)

/-- [frazil_large::list::{frazil_large::list::List}::put]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.put
  (self : list.List) (signer : list.Signer) (p : (Std.U8 × Std.Usize))
  (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice seed_engine.k.K) × (alloc.vec.Vec Std.U8))
  := do
  let (what, position) := p
  let i ← rule.DIGEST
  let b ← list.Signer.holds signer i
  let (self1, d) ←
    if b
    then ok (self, self.d)
    else let a := Array.repeat 64#usize 0#u8
         ok (self, a)
  let i1 ← rule.USE
  let b1 ← list.Signer.holds signer i1
  let what1 ←
    if b1
    then ok what
    else core.cmp.Ord.min.trait_default core.cmp.OrdU8 what view.RELEASE
  let i2 ← lift (UScalar.cast .U8 position)
  let i3 ← rule.POSITION
  let b2 ← list.Signer.holds signer i3
  let i4 ← lift (UScalar.cast_fromBool .U8 b2)
  let «at» ← i2 * i4
  let i5 := alloc.vec.Vec.len self1.signers
  let terms1 ←
    list.List.put_loop0 signer { start := 0#usize, «end» := i5 } self1.signers
      signer.share.group signer.share.me signer.share.own signer.share.vectors
      signer.share.keys signer.keys signer.layer signer.table signer.readers
      signer.loads signer.without terms d what1 «at»
  let i6 := Slice.len terms1
  let out1 ← list.List.put_loop1 { start := 0#usize, «end» := i6 } terms1 out
  let terms2 ←
    Slice.Insts.ZeroizeZeroize.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes terms1
  ok (terms2, out1)

/-- [frazil_large::list::{frazil_large::list::List}::start]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.start_loop0.body
  (i : Std.Usize) (signers : alloc.vec.Vec Std.Usize) (rank : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      signers rank
  if i1 != i
  then let rank1 ← rank + 1#usize
       ok (cont rank1)
  else ok (done rank)

/-- [frazil_large::list::{frazil_large::list::List}::start]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.start_loop0
  (i : Std.Usize) (signers : alloc.vec.Vec Std.Usize) (rank : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun rank1 => list.List.start_loop0.body i signers rank1)
    rank

/-- [frazil_large::list::{frazil_large::list::List}::start]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.start_loop1.body
  («by» : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (byte : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done byte)
  | some c =>
    let i ← Array.index_usize «by» c
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← i1 <<< c
    let byte1 ← lift (byte ||| i2)
    ok (cont (iter1, byte1))

/-- [frazil_large::list::{frazil_large::list::List}::start]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.start_loop1
  (iter : core.ops.range.Range Std.Usize) («by» : Array Std.U64 8#usize)
  (byte : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, byte1) => list.List.start_loop1.body «by» iter1 byte1)
    (iter, byte)

/-- [frazil_large::list::{frazil_large::list::List}::start]: loop body 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.start_loop2.body
  (positions : alloc.vec.Vec list.Position)
  (iter : core.ops.range.Range Std.Usize)
  (named : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × view.Name))) (alloc.vec.Vec ((Array Std.U8
    64#usize) × view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done named)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        positions i
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        positions i
    let n ← Array.index_usize p1.names 1#usize
    let named1 ← alloc.vec.Vec.push named (p.attempt.d, n)
    ok (cont (iter1, named1))

/-- [frazil_large::list::{frazil_large::list::List}::start]: loop 2:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.start_loop2
  (iter : core.ops.range.Range Std.Usize)
  (positions : alloc.vec.Vec list.Position)
  (named : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))
  := do
  loop
    (fun (iter1, named1) => list.List.start_loop2.body positions iter1 named1)
    (iter, named)

/-- [frazil_large::list::{frazil_large::list::List}::start]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.start
  (signer : list.Signer)
  (p : ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (p1 : (view.Name × (zeroize.Zeroizing seed_engine.k.K)))
  (positions : alloc.vec.Vec list.Position) (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let (signers, mu) := p
  let («name», coin) := p1
  let i := alloc.vec.Vec.len positions
  let named :=
    alloc.vec.Vec.with_capacity ((Array Std.U8 64#usize) × view.Name) i
  let rank ← list.List.start_loop0 signer.share.me signers 0#usize
  let s := alloc.vec.Vec.deref signers
  let v ←
    view.weights large_engine.base.Bit.Insts.Large_engineBaseBaseU64
      signer.share.group.profile s signer.share.me 1#usize
  let «by» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      8#usize)) v 0#usize
  let byte ←
    list.List.start_loop1 { start := 0#usize, «end» := 8#usize } «by» 0#u8
  let i1 := alloc.vec.Vec.len positions
  let named1 ←
    list.List.start_loop2 { start := 0#usize, «end» := i1 } positions named
  let i2 ← rule.PAIRS
  let b ← list.Signer.holds signer i2
  let named2 ←
    if b
    then ok named1
    else
      do
      let (_, n) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
          Std.U8 64#usize) × view.Name)) named1 0#usize
      let i3 := alloc.vec.Vec.len named1
      let i4 ← i3 - 1#usize
      let (_, n1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
          Std.U8 64#usize) × view.Name)) named1 i4
      if n.index > n1.index
      then
        let (_, n2) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × view.Name)) named1 1#usize
        let (_, n3) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × view.Name)) named1 0#usize
        let ((a, _), index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            ((Array Std.U8 64#usize) × view.Name)) named1 0#usize
        let named3 := index_mut_back (a, n2)
        let ((a1, _), index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            ((Array Std.U8 64#usize) × view.Name)) named3 1#usize
        ok (index_mut_back1 (a1, n3))
      else ok named1
  let i3 ← rule.MU
  let b1 ← list.Signer.holds signer i3
  let read ← if b1
             then ok mu
             else ok (Array.repeat 64#usize 0#u8)
  let n := alloc.vec.Vec.len positions
  let s1 := alloc.vec.Vec.deref signers
  let v1 ← profile.Profile.put_set signer.share.group.profile s1
  let s2 := alloc.vec.Vec.deref v1
  let s3 := alloc.vec.Vec.deref named2
  let d ← view.list signer.share.group s2 read «name» s3
  let k ← seed_engine.k.K.embed stock.E byte
  let v2 := alloc.vec.Vec.with_capacity view.Picked n
  let i4 ← view.POINT * n
  let v3 := alloc.vec.Vec.with_capacity Std.U8 i4
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 32#usize 0#u8
  let v4 := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) n
  let k1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) coin
  let k2 ← seed_engine.k.K.times k1 k
  let (s4, _) ← lift (Array.to_slice_mut (Array.make 1#usize [ k2 ]))
  let (_, out1) ←
    list.List.put
      {
        «name»,
        coin,
        positions,
        signers,
        rank,
        weight := k,
        mu,
        d,
        picks := v2,
        points := v3,
        told := (alloc.vec.Vec.new Std.U8),
        chain := a,
        wrap := a1,
        keys := v4
      } signer (view.LIST, 0#usize) s4 out
  ok
    ({
       «name»,
       coin,
       positions,
       signers,
       rank,
       weight := k,
       mu,
       d,
       picks := v2,
       points := v3,
       told := (alloc.vec.Vec.new Std.U8),
       chain := a,
       wrap := a1,
       keys := v4
     }, out1)

/-- [frazil_large::list::{frazil_large::list::List}::blinded]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.blinded_loop.body
  (signer : list.Signer) (factor : zeroize.Zeroizing seed_engine.k.K)
  (blinds : alloc.vec.Vec seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some l =>
    let i ← rule.EACH_BLIND
    let b ← list.Signer.holds signer i
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← l * i1
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) blinds i2
    let k1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) factor
    let k2 ← seed_engine.k.K.times k k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) terms l
    let terms1 := index_mut_back k2
    ok (cont (iter1, terms1))

/-- [frazil_large::list::{frazil_large::list::List}::blinded]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.blinded_loop
  (iter : core.ops.range.Range Std.Usize) (signer : list.Signer)
  (terms : alloc.vec.Vec seed_engine.k.K)
  (factor : zeroize.Zeroizing seed_engine.k.K)
  (blinds : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.List.blinded_loop.body signer factor blinds
      iter1 terms1)
    (iter, terms)

/-- [frazil_large::list::{frazil_large::list::List}::blinded]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.blinded
  (self : list.List) (signer : list.Signer) (label : (Std.U8 × Std.Usize))
  (factor : seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (Array Std.U8 32#usize)) × (alloc.vec.Vec Std.U8))
  := do
  let (i, i1) := label
  let key1 ← list.Signer.key signer i self.d i1
  let i2 := alloc.vec.Vec.len self.signers
  let terms ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i2
  let k ← seed_engine.k.K.times factor self.weight
  let factor1 ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self.positions i1
  let i3 := alloc.vec.Vec.len terms
  let terms1 ←
    list.List.blinded_loop { start := 0#usize, «end» := i3 } signer terms
      factor1 p.attempt.blinds
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      terms1 self.rank
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let k2 ← seed_engine.k.K.decode s
  let k3 ← seed_engine.k.K.plus k1 k2
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) terms1 self.rank
  let terms2 := index_mut_back k3
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut terms2)
  let (_, out1) ← list.List.put self signer label s1 out
  ok (key1, out1)

/-- [frazil_large::list::{frazil_large::list::List}::pick]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.pick
  (self : list.List) (signer : list.Signer) (coin : Slice Std.U8)
  (i : Std.Usize) :
  Result (Bool × list.List)
  := do
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self.positions i
  let s := alloc.vec.Vec.deref x.attempt.w
  let o ←
    view.picked (signer.share.group, signer.table) (self.mu, coin, self.d) i s
  match o with
  | none => ok (false, self)
  | some picked =>
    let a ← list.Signer.number signer picked.pick x.attempt x.kit
    let a1 ← view.put_point a
    let s1 ← lift (Array.to_slice a1)
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.points s1
    let v1 ← alloc.vec.Vec.push self.picks picked
    ok (true, { self with picks := v1, points := v })

/-- [frazil_large::list::{frazil_large::list::List}::number]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.number_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a5 : Array Std.U8 64#usize) (me : Std.Usize)
  (a6 : Array Std.U8 32#usize) (v1 : key.Vectors) (a7 : Array Std.U8 64#usize)
  (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a8 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (coin : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : list.List) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.List × Bool)
    (list.List × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, good))
  | some i6 =>
    if good
    then
      let (good1, self1) ←
        list.List.pick self
          {
            share :=
              {
                group :=
                  {
                    profile :=
                      {
                        t := i,
                        terms :=
                          {
                            n := i1,
                            f := i2,
                            slots := i3,
                            base := i4,
                            numbers := a
                          },
                        panels := a1,
                        digits := i5,
                        chain := b,
                        groups := b1,
                        absent := b2,
                        few := b3
                      },
                    setup := a2,
                    kid := a3,
                    pk := v,
                    t := a4,
                    a := m,
                    tr := a5
                  },
                me,
                own := a6,
                vectors := v1,
                keys := a7
              },
            keys := k,
            layer := z,
            table := ot,
            readers := a8,
            loads := v2,
            without := p
          } coin i6
      ok (cont (iter1, self1, good1))
    else ok (cont (iter1, self, false))

/-- [frazil_large::list::{frazil_large::list::List}::number]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.number_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.List) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a5 : Array Std.U8 64#usize) (me : Std.Usize) (a6 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a7 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a8 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (coin : Slice Std.U8) (good : Bool) :
  Result (list.List × Bool)
  := do
  loop
    (fun (iter1, self1, good1) => list.List.number_loop0.body i i1 i2 i3 i4 a
      a1 i5 b b1 b2 b3 a2 a3 v a4 m a5 me a6 v1 a7 k z ot a8 v2 p coin iter1
      self1 good1)
    (iter, self, good)

/-- [frazil_large::list::{frazil_large::list::List}::number]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.number_loop1.body
  (signer : list.Signer) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a1 : Array Std.U8 256#usize) (a2 : Array Std.Usize 2#usize) (i6 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (i7 : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v3 : key.Vectors) (a8 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a9 : Array (Array Std.U64 8#usize) 5#usize) (v4 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    if g != i
    then
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          g
      let s := alloc.vec.Vec.deref v1
      let a10 ←
        list.Signer.mac
          {
            share :=
              {
                group :=
                  {
                    profile :=
                      {
                        t := i1,
                        terms :=
                          {
                            n := i2,
                            f := i3,
                            slots := i4,
                            base := i5,
                            numbers := a1
                          },
                        panels := a2,
                        digits := i6,
                        chain := b,
                        groups := b1,
                        absent := b2,
                        few := b3
                      },
                    setup := a3,
                    kid := a4,
                    pk := v2,
                    t := a5,
                    a := m,
                    tr := a6
                  },
                me := i7,
                own := a7,
                vectors := v3,
                keys := a8
              },
            keys := k,
            layer := z,
            table := ot,
            readers := a9,
            loads := v4,
            without := p
          } a signer.share.me i8 s
      let s1 ← lift (Array.to_slice a10)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_large::list::{frazil_large::list::List}::number]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.number_loop1
  (signer : list.Signer) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (a1 : Array Std.U8 256#usize) (a2 : Array Std.Usize 2#usize) (i6 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (i7 : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v3 : key.Vectors) (a8 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a9 : Array (Array Std.U64 8#usize) 5#usize) (v4 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.number_loop1.body signer v i a v1 i1 i2 i3
      i4 i5 a1 a2 i6 b b1 b2 b3 a3 a4 v2 a5 m a6 i7 a7 v3 a8 k z ot a9 v4 p
      iter1 out1)
    (iter, out)

/-- [frazil_large::list::{frazil_large::list::List}::number]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.number
  (self : list.List) (signer : list.Signer) (coin : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let n := alloc.vec.Vec.len self.positions
  let i ← signer.share.group.profile.terms.f + 1#usize
  let i1 ←
    lift (UScalar.cast_fromBool .Usize (¬ signer.share.group.profile.absent))
  let keepers ← i * i1
  let i2 := Slice.len coin
  if i2 != 32#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let b ← alloc.vec.Vec.is_empty Global self.picks
    if b
    then
      let (self1, good) ←
        list.List.number_loop0 { start := 0#usize, «end» := n } self
          signer.share.group.profile.t signer.share.group.profile.terms.n
          signer.share.group.profile.terms.f
          signer.share.group.profile.terms.slots
          signer.share.group.profile.terms.base
          signer.share.group.profile.terms.numbers
          signer.share.group.profile.panels signer.share.group.profile.digits
          signer.share.group.profile.chain signer.share.group.profile.groups
          signer.share.group.profile.absent signer.share.group.profile.few
          signer.share.group.setup signer.share.group.kid signer.share.group.pk
          signer.share.group.t signer.share.group.a signer.share.group.tr
          signer.share.me signer.share.own signer.share.vectors
          signer.share.keys signer.keys signer.layer signer.table
          signer.readers signer.loads signer.without coin true
      if good
      then
        let i3 ← rule.CHALLENGE
        let b1 ← list.Signer.holds signer i3
        let i4 ← lift (UScalar.cast_fromBool .Usize b1)
        let i5 ← n * i4
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            view.Picked) self1.picks { «end» := i5 }
        let a ← view.number self1.d coin s
        let i6 := alloc.vec.Vec.len self1.signers
        let i7 ← i6 + keepers
        let i8 ← 32#usize * i7
        let i9 ← view.POINT * n
        let i10 ← i8 + i9
        let out1 ← alloc.vec.Vec.reserve Global out i10
        let k ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (zeroize.Zeroize.Blanket
            seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self1.coin
        let k1 ← seed_engine.k.K.decode coin
        let k2 ← seed_engine.k.K.plus k k1
        let gap ←
          zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
            seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k2
        let i11 ← rule.COIN_BLIND
        let b2 ← list.Signer.holds signer i11
        let gap1 ←
          if b2
          then ok gap
          else
            do
            let (_, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (zeroize.Zeroize.Blanket
                seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) gap
            ok (deref_mut_back seed_engine.k.K.ZERO)
        let k3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (zeroize.Zeroize.Blanket
            seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) gap1
        let (key1, out2) ←
          list.List.blinded { self1 with d := a } signer (view.NUMBER, 0#usize)
            k3 out1
        let «at» := alloc.vec.Vec.len out2
        let s1 := alloc.vec.Vec.deref self1.points
        let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
        let out4 ←
          list.List.number_loop1 signer { start := 0#usize, «end» := keepers }
            self1.signers self1.rank a self1.points
            signer.share.group.profile.t signer.share.group.profile.terms.n
            signer.share.group.profile.terms.f
            signer.share.group.profile.terms.slots
            signer.share.group.profile.terms.base
            signer.share.group.profile.terms.numbers
            signer.share.group.profile.panels signer.share.group.profile.digits
            signer.share.group.profile.chain signer.share.group.profile.groups
            signer.share.group.profile.absent signer.share.group.profile.few
            signer.share.group.setup signer.share.group.kid
            signer.share.group.pk signer.share.group.t signer.share.group.a
            signer.share.group.tr signer.share.me signer.share.own
            signer.share.vectors signer.share.keys signer.keys signer.layer
            signer.table signer.readers signer.loads signer.without out3
        let i12 ← rule.WRAPPED_MACS
        let b3 ← list.Signer.holds signer i12
        let «end» ←
          if b3
          then ok (alloc.vec.Vec.len out4)
          else do
               let i13 ← view.POINT * n
               «at» + i13
        let b4 ← list.Signer.holds signer rule.WRAP
        let out5 ←
          if b4
          then
            do
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) key1
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            let (s3, index_mut_back) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out4
                { start := «at», «end» }
            let s4 ← view.wrap a signer.share.me s2 s3
            ok (index_mut_back s4)
          else ok out4
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key1
        let s2 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        let a2 ← view.chain a signer.share.me s2
        let a3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key1
        ok (core.result.Result.Ok (),
          { self1 with d := a, chain := a2, wrap := a3 }, out5)
      else ok (core.result.Result.Err seed_engine.Abort.Test, self1, out)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)

/-- [frazil_large::list::{frazil_large::list::List}::add_macs]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.add_macs_loop0.body
  (signer : list.Signer) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a1 : Array Std.U8 256#usize) (a2 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (me : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a8 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a9 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (known : Slice Std.Usize) (b4 : Slice Std.U8)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i6 =>
    let i7 ← i6 + 1#usize
    let i8 ← Slice.index_usize known i7
    let i9 ← each * i6
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b4
        { start := i9 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := each }
    let a10 ←
      list.Signer.mac
        {
          share :=
            {
              group :=
                {
                  profile :=
                    {
                      t := i,
                      terms :=
                        {
                          n := i1,
                          f := i2,
                          slots := i3,
                          base := i4,
                          numbers := a1
                        },
                      panels := a2,
                      digits := i5,
                      chain := b,
                      groups := b1,
                      absent := b2,
                      few := b3
                    },
                  setup := a3,
                  kid := a4,
                  pk := v,
                  t := a5,
                  a := m,
                  tr := a6
                },
              me,
              own := a7,
              vectors := v1,
              keys := a8
            },
          keys := k,
          layer := z,
          table := ot,
          readers := a9,
          loads := v2,
          without := p
        } a i8 signer.share.me s1
    let sum1 ← list.add_mac sum a10
    ok (cont (iter1, sum1))

/-- [frazil_large::list::{frazil_large::list::List}::add_macs]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.add_macs_loop0
  (signer : list.Signer) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a1 : Array Std.U8 256#usize)
  (a2 : Array Std.Usize 2#usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (b3 : Bool) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (me : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a8 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a9 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (sum : Array Std.U8 32#usize)
  (known : Slice Std.Usize) (b4 : Slice Std.U8) (each : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.List.add_macs_loop0.body signer a i i1 i2 i3 i4
      a1 a2 i5 b b1 b2 b3 a3 a4 v a5 m a6 me a7 v1 a8 k z ot a9 v2 p known b4
      each iter1 sum1)
    (iter, sum)

/-- [frazil_large::list::{frazil_large::list::List}::add_macs]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.add_macs_loop1.body
  (signer : list.Signer) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (a1 : Array Std.U8 256#usize)
  (a2 : Array Std.Usize 2#usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool)
  (b2 : Bool) (b3 : Bool) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (i6 : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v2 : key.Vectors) (a8 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a9 : Array (Array Std.U64 8#usize) 5#usize) (v3 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (rest : Slice Std.U8) (i7 : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i8 =>
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i8
    let i10 ← i8 - i7
    let i11 ← each * i10
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rest
        { start := i11 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := each }
    let a10 ←
      list.Signer.mac
        {
          share :=
            {
              group :=
                {
                  profile :=
                    {
                      t := i,
                      terms :=
                        {
                          n := i1,
                          f := i2,
                          slots := i3,
                          base := i4,
                          numbers := a1
                        },
                      panels := a2,
                      digits := i5,
                      chain := b,
                      groups := b1,
                      absent := b2,
                      few := b3
                    },
                  setup := a3,
                  kid := a4,
                  pk := v1,
                  t := a5,
                  a := m,
                  tr := a6
                },
              me := i6,
              own := a7,
              vectors := v2,
              keys := a8
            },
          keys := k,
          layer := z,
          table := ot,
          readers := a9,
          loads := v3,
          without := p
        } a i9 signer.share.me s1
    let sum1 ← list.add_mac sum a10
    ok (cont (iter1, sum1))

/-- [frazil_large::list::{frazil_large::list::List}::add_macs]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.add_macs_loop1
  (signer : list.Signer) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a1 : Array Std.U8 256#usize) (a2 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (a5 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a6 : Array Std.U8 64#usize) (i6 : Std.Usize) (a7 : Array Std.U8 32#usize)
  (v2 : key.Vectors) (a8 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a9 : Array (Array Std.U64 8#usize) 5#usize) (v3 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (sum : Array Std.U8 32#usize) (rest : Slice Std.U8)
  (i7 : Std.Usize) (each : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, sum1) => list.List.add_macs_loop1.body signer v a i i1 i2 i3
      i4 a1 a2 i5 b b1 b2 b3 a3 a4 v1 a5 m a6 i6 a7 v2 a8 k z ot a9 v3 p rest
      i7 each iter1 sum1)
    (iter, sum)

/-- [frazil_large::list::{frazil_large::list::List}::add_macs]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.add_macs
  (self : list.List) (signer : list.Signer)
  (t : ((Slice Std.Usize) × (Slice Std.U8) × (Slice Std.U8)))
  (sum : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let (known, b, rest) := t
  let i := alloc.vec.Vec.len self.positions
  let each ← view.POINT * i
  let i1 ← rule.GIVEN_MACS
  let b1 ← list.Signer.holds signer i1
  let i2 ← lift (UScalar.cast_fromBool .Usize b1)
  let i3 ← signer.share.group.profile.terms.f * i2
  let sum1 ←
    list.List.add_macs_loop0 signer { start := 0#usize, «end» := i3 } 
      self.d signer.share.group.profile.t signer.share.group.profile.terms.n
      signer.share.group.profile.terms.f signer.share.group.profile.terms.slots
      signer.share.group.profile.terms.base
      signer.share.group.profile.terms.numbers
      signer.share.group.profile.panels signer.share.group.profile.digits
      signer.share.group.profile.chain signer.share.group.profile.groups
      signer.share.group.profile.absent signer.share.group.profile.few
      signer.share.group.setup signer.share.group.kid signer.share.group.pk
      signer.share.group.t signer.share.group.a signer.share.group.tr
      signer.share.me signer.share.own signer.share.vectors signer.share.keys
      signer.keys signer.layer signer.table signer.readers signer.loads
      signer.without sum known b each
  let i4 ← signer.share.group.profile.terms.f + 1#usize
  list.List.add_macs_loop1 signer
    { start := i4, «end» := signer.share.group.profile.t } self.signers 
    self.d signer.share.group.profile.t signer.share.group.profile.terms.n
    signer.share.group.profile.terms.f signer.share.group.profile.terms.slots
    signer.share.group.profile.terms.base
    signer.share.group.profile.terms.numbers signer.share.group.profile.panels
    signer.share.group.profile.digits signer.share.group.profile.chain
    signer.share.group.profile.groups signer.share.group.profile.absent
    signer.share.group.profile.few signer.share.group.setup
    signer.share.group.kid signer.share.group.pk signer.share.group.t
    signer.share.group.a signer.share.group.tr signer.share.me signer.share.own
    signer.share.vectors signer.share.keys signer.keys signer.layer
    signer.table signer.readers signer.loads signer.without sum1 rest
    signer.share.group.profile.terms.f each

/-- [frazil_large::list::{frazil_large::list::List}::agrees]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.agrees_loop.body
  (v : alloc.vec.Vec Std.Usize) (ranks : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (known : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done known)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        ranks i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i1
    let known1 ← alloc.vec.Vec.push known i2
    ok (cont (iter1, known1))

/-- [frazil_large::list::{frazil_large::list::List}::agrees]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.agrees_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (ranks : alloc.vec.Vec Std.Usize) (known : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, known1) => list.List.agrees_loop.body v ranks iter1 known1)
    (iter, known)

/-- [frazil_large::list::{frazil_large::list::List}::agrees]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.agrees
  (self : list.List) (signer : list.Signer) (told : Slice Std.U8)
  (b : Slice Std.U8) :
  Result Bool
  := do
  let n := alloc.vec.Vec.len self.positions
  let ranks ← view.given signer.share.group.profile self.rank
  let each ← view.POINT * n
  let own ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      self.points ()
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ signer.share.me ] : Array
      Std.Usize 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ←
    large_engine.points.Terms.slot
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64
      signer.share.group.profile.terms 0#usize
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array (Array Std.U64
      8#usize) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let a1 := Array.repeat 32#usize 0#u8
  let sum ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let known ←
    list.List.agrees_loop
      { start := 0#usize, «end» := signer.share.group.profile.terms.f }
      self.signers ranks ret
  let i ← signer.share.group.profile.terms.f + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.Usize) self.signers { start := i }
  let v ←
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64
      signer.share.group.profile s
  let s1 := alloc.vec.Vec.deref v
  let «at» ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 8#usize
      core.clone.CloneU64) ret1 s1
  let s2 := alloc.vec.Vec.deref known
  let v1 ←
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64
      signer.share.group.profile s2
  let s3 := alloc.vec.Vec.deref v1
  let s4 := alloc.vec.Vec.deref «at»
  let weights ←
    large_engine.points.lagrange
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 s3 s4
  let a2 := Array.repeat 8#usize 0#u64
  let i1 ← signer.share.group.profile.terms.f + 1#usize
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64) a2
      i1
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) v2
  let i2 := alloc.vec.Vec.len «at»
  let i3 ← each * i2
  let v3 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let rest ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
  let i4 ← 8#usize * n
  let v4 := alloc.vec.Vec.with_capacity Std.U8 i4
  let values ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v4
  let s5 := alloc.vec.Vec.deref weights
  let (v5, _) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 8#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) x
  let (s6, _) ← lift (alloc.vec.Vec.deref_mut v5)
  let (v6, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) values
  let (v7, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) rest
  let (s7, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v7)
  let (_, v8, s8) ← list.extend s5 (own, b, n) s6 v6 s7
  let s9 := alloc.vec.Vec.deref known
  let v9 := deref_mut_back2 s8
  let rest1 := deref_mut_back1 v9
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) rest1
  let s10 := alloc.vec.Vec.deref v10
  let (a3, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) sum
  let a4 ← list.List.add_macs self signer (s9, b, s10) a3
  let i5 ← rule.EACH_TRACE
  let b1 ← list.Signer.holds signer i5
  let (sum1, values1, tested) ←
    if b1
    then
      let tested1 := Slice.len told
      let sum2 := deref_mut_back3 a4
      let values2 := deref_mut_back v8
      ok (sum2, values2, tested1)
    else
      let sum2 := deref_mut_back3 a4
      let values2 := deref_mut_back v8
      ok (sum2, values2, 8#usize)
  let a5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) sum1
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
  let i6 ← each * signer.share.group.profile.terms.f
  let i7 ← each * signer.share.group.profile.terms.f
  let i8 ← i7 + 32#usize
  let s12 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := i6, «end» := i8 }
  let b2 ← seed_engine.hash.same s11 s12
  let macs : Bool ←
    if b2
    then ok true
    else do
         let i9 ← rule.MACS
         let b3 ← list.Signer.holds signer i9
         ok (¬ b3)
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) values1
  let s13 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      v11 { «end» := tested }
  let s14 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) told { «end» := tested }
  let b3 ← seed_engine.hash.same s13 s14
  ok (macs && b3)

/-- [frazil_large::list::{frazil_large::list::List}::meets]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.meets_loop0.body
  (values : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← view.POINT * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) values
        { start := i1 }
    let a ← view.take_point s
    let x1 ← alloc.vec.Vec.push x a
    ok (cont (iter1, x1))

/-- [frazil_large::list::{frazil_large::list::List}::meets]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.meets_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U8)
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, x1) => list.List.meets_loop0.body values iter1 x1)
    (iter, x)

/-- [frazil_large::list::{frazil_large::list::List}::meets]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.meets_loop1.body
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (x : alloc.vec.Vec (Array Std.U64 8#usize))
  («by» : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let s := alloc.vec.Vec.deref «by»
    let i1 := alloc.vec.Vec.len nodes
    let i2 ← i1 * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        (Array Std.U64 8#usize)) x { start := i2 }
    let i3 := alloc.vec.Vec.len nodes
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 8#usize))
        s1 { «end» := i3 }
    let a ← view.combine s s2
    let a1 ← view.put_point a
    let s3 ← lift (Array.to_slice a1)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s3
    ok (cont (iter1, all1))

/-- [frazil_large::list::{frazil_large::list::List}::meets]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.meets_loop1
  (iter : core.ops.range.Range Std.Usize)
  (nodes : alloc.vec.Vec (Array Std.U64 8#usize))
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) (all : alloc.vec.Vec Std.U8)
  («by» : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => list.List.meets_loop1.body nodes x «by» iter1 all1)
    (iter, all)

/-- [frazil_large::list::{frazil_large::list::List}::meets]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.meets
  (self : list.List) (signer : list.Signer) (key1 : Slice Std.U8)
  (values : Slice Std.U8) :
  Result Bool
  := do
  let n := alloc.vec.Vec.len self.positions
  let a ←
    large_engine.points.Terms.slot
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64
      signer.share.group.profile.terms 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array (Array Std.U64
      8#usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← view.POINT * n
  let all := alloc.vec.Vec.with_capacity Std.U8 i
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) self.signers { «end» := signer.share.group.profile.terms.f }
  let v ←
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64
      signer.share.group.profile s
  let s1 := alloc.vec.Vec.deref v
  let ret1 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 8#usize
      core.clone.CloneU64) ret s1
  let s2 := alloc.vec.Vec.deref ret1
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ signer.share.me ]))
  let v1 ←
    view.nodes large_engine.base.Wide.Insts.Large_engineBaseBaseU64
      signer.share.group.profile s3
  let s4 := alloc.vec.Vec.deref v1
  let «by» ←
    large_engine.points.lagrange
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 s2 s4
  let i1 := alloc.vec.Vec.len ret1
  let i2 ← n * i1
  let x ←
    list.List.meets_loop0 { start := 0#usize, «end» := i2 } values
      (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let all1 ←
    list.List.meets_loop1 { start := 0#usize, «end» := n } ret1 x all «by»
  let i3 ← rule.EACH_TRACE
  let b ← list.Signer.holds signer i3
  let tested ← if b
               then view.POINT * n
               else ok view.POINT
  let s5 ← lift (Array.to_slice self.wrap)
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.points { «end» := tested }
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      all1 { «end» := tested }
  list.both (s5, key1) (s6, s7)

/-- [frazil_large::list::{frazil_large::list::List}::cover]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.cover
  (self : list.List) (signer : list.Signer) (i : Std.Usize)
  (next : Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (body : Slice Std.U8) :
  Result (list.List × (Slice Std.U8))
  := do
  match next with
  | none => ok (self, body)
  | some next1 =>
    let body1 ← view.hide self.d i signer.share.me self.chain body
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) next1
    let i1 ← rule.NEXT_KEY
    let b ← list.Signer.holds signer i1
    let i2 ← lift (UScalar.cast_fromBool .Usize b)
    let i3 ← 32#usize * i2
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := i3 }
    let a1 ← view.next self.chain s
    ok ({ self with chain := a1 }, body1)

/-- [frazil_large::list::{frazil_large::list::List}::onward]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.onward
  (self : list.List) (signer : list.Signer) (i : Std.Usize)
  (bit : seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result ((Option (zeroize.Zeroizing (Array Std.U8 32#usize))) × (alloc.vec.Vec
    Std.U8))
  := do
  if signer.share.group.profile.chain
  then
    let (z, out1) ← list.List.blinded self signer (view.NEXT, i) bit out
    ok (some z, out1)
  else ok (none, out)

/-- [frazil_large::list::{frazil_large::list::List}::body]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.body
  (self : list.List) (signer : list.Signer) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self.positions i
  let s ← lift (Array.to_slice p.attempt.load)
  let o ← list.Signer.load signer s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
  | some load =>
    let s1 := alloc.vec.Vec.deref self.told
    let (s2, _) ← core.slice.Slice.as_chunks 8#usize s1
    let a ← Slice.index_usize s2 i
    let number ← lift (core.num.U64.from_le_bytes a)
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        self.positions i
    let i1 ← profile.first_cell number
    let k ← stock.Kit.bit p1.kit i1
    let bit ←
      zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k
    let start := alloc.vec.Vec.len out
    let k1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) bit
    let k2 ← seed_engine.k.K.plus k1 seed_engine.k.K.ONE
    let (key1, out1) ← list.List.blinded self signer (view.RELEASE, i) k2 out
    let k3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) bit
    let (next, out2) ← list.List.onward self signer i k3 out1
    let «at» := alloc.vec.Vec.len out2
    let p2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Picked)
        self.picks i
    let p3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        self.positions i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Load)
        signer.loads load
    let out3 ← list.Signer.response p2.pick p3.attempt l out2
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let (s4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out3 { start := «at» }
    let s5 ← view.lock self.d i signer.share.me s3 s4
    let out4 := index_mut_back s5
    let (s6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out4 { start }
    let (self1, s7) ← list.List.cover self signer i next s6
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let v ← alloc.vec.Vec.push self1.keys a2
    let out5 := index_mut_back1 s7
    ok (core.result.Result.Ok (), { self1 with keys := v }, out5)

/-- [frazil_large::list::{frazil_large::list::List}::bodies]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.bodies_loop0.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a3 : Array Std.U8 64#usize) (i : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a5 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a6 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p1 : (Std.U64 × Std.U64)) (iter : core.ops.range.Range Std.Usize)
  (self : list.List) (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.List ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit seed_engine.Abort))
    ((core.result.Result Unit seed_engine.Abort) × list.List × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self, out))
  | some i1 =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (result1, self1, out1) ←
        list.List.body self
          {
            share :=
              {
                group :=
                  {
                    profile := p,
                    setup := a,
                    kid := a1,
                    pk := v,
                    t := a2,
                    a := m,
                    tr := a3
                  },
                me := i,
                own := a4,
                vectors := v1,
                keys := a5
              },
            keys := k,
            layer := z,
            table := ot,
            readers := a6,
            loads := v2,
            without := p1
          } i1 out
      ok (cont (iter1, self1, out1, result1))
    else ok (cont (iter1, self, out, result))

/-- [frazil_large::list::{frazil_large::list::List}::bodies]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.bodies_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a3 : Array Std.U8 64#usize) (i : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a5 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a6 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p1 : (Std.U64 × Std.U64)) (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1, result1) => list.List.bodies_loop0.body p a a1 v
      a2 m a3 i a4 v1 a5 k z ot a6 v2 p1 iter1 self1 out1 result1)
    (iter, self, out, result)

/-- [frazil_large::list::{frazil_large::list::List}::bodies]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.bodies_loop1.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a3 : Array Std.U8 64#usize) (i : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a5 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a6 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p1 : (Std.U64 × Std.U64)) (iter : core.ops.range.Range Std.Usize)
  (self : list.List) (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.List ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit seed_engine.Abort))
    ((core.result.Result Unit seed_engine.Abort) × list.List × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self, out))
  | some i1 =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (result1, self1, out1) ←
        list.List.body self
          {
            share :=
              {
                group :=
                  {
                    profile := p,
                    setup := a,
                    kid := a1,
                    pk := v,
                    t := a2,
                    a := m,
                    tr := a3
                  },
                me := i,
                own := a4,
                vectors := v1,
                keys := a5
              },
            keys := k,
            layer := z,
            table := ot,
            readers := a6,
            loads := v2,
            without := p1
          } i1 out
      ok (cont (iter1, self1, out1, result1))
    else ok (cont (iter1, self, out, result))

/-- [frazil_large::list::{frazil_large::list::List}::bodies]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.bodies_loop1
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a3 : Array Std.U8 64#usize) (i : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v1 : key.Vectors) (a5 : Array Std.U8 64#usize) (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a6 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p1 : (Std.U64 × Std.U64)) (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1, result1) => list.List.bodies_loop1.body p a a1 v
      a2 m a3 i a4 v1 a5 k z ot a6 v2 p1 iter1 self1 out1 result1)
    (iter, self, out, result)

/-- [frazil_large::list::{frazil_large::list::List}::bodies]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.bodies
  (self : list.List) (signer : list.Signer) (count : Std.Usize)
  (told : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let «from» := alloc.vec.Vec.len self.keys
  if count = 0#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let i ← «from» + count
    let i1 := alloc.vec.Vec.len self.positions
    if i > i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let i2 := Slice.len told
      let i3 ← rule.TOLD
      let b ← list.Signer.holds signer i3
      let i4 ← lift (UScalar.cast_fromBool .Usize b)
      let i5 ← i2 * i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) told
          { «end» := i5 }
      let a ← view.release self.d count s
      if signer.share.group.profile.absent
      then
        let p ← profile.Profile.on signer.share.group.profile 1#usize
        let i6 ← view.body_bytes p
        let i7 ← count * i6
        let i8 ← i7 + 8#usize
        let out1 ← alloc.vec.Vec.reserve Global out i8
        let i9 ← «from» + count
        list.List.bodies_loop0 { start := «from», «end» := i9 }
          { self with d := a } signer.share.group.profile
          signer.share.group.setup signer.share.group.kid signer.share.group.pk
          signer.share.group.t signer.share.group.a signer.share.group.tr
          signer.share.me signer.share.own signer.share.vectors
          signer.share.keys signer.keys signer.layer signer.table
          signer.readers signer.loads signer.without out1
          (core.result.Result.Ok ())
      else
        let p ←
          profile.Profile.on signer.share.group.profile
            signer.share.group.profile.terms.slots
        let i6 ← view.body_bytes p
        let i7 ← count * i6
        let i8 ← i7 + 8#usize
        let out1 ← alloc.vec.Vec.reserve Global out i8
        let i9 ← «from» + count
        list.List.bodies_loop1 { start := «from», «end» := i9 }
          { self with d := a } signer.share.group.profile
          signer.share.group.setup signer.share.group.kid signer.share.group.pk
          signer.share.group.t signer.share.group.a signer.share.group.tr
          signer.share.me signer.share.own signer.share.vectors
          signer.share.keys signer.keys signer.layer signer.table
          signer.readers signer.loads signer.without out1
          (core.result.Result.Ok ())

/-- [frazil_large::list::{frazil_large::list::List}::release_on]: loop body 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.release_on_loop0.body
  (each : Std.Usize) (values : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← each * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) values
        { start := i1 }
    let a ← view.take_point s
    let i2 ← view.trace a
    let a1 ← lift (core.num.U64.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    ok (cont (iter1, v1))

/-- [frazil_large::list::{frazil_large::list::List}::release_on]: loop 0:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.release_on_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (each : Std.Usize) (values : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => list.List.release_on_loop0.body each values iter1 v1)
    (iter, v)

/-- [frazil_large::list::{frazil_large::list::List}::release_on]: loop body 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_large.list.List.release_on_loop1.body
  (each : Std.Usize) (values : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← each * i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) values
        { start := i1 }
    let a ← view.take_point s
    let i2 ← view.trace a
    let a1 ← lift (core.num.U64.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a1)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    ok (cont (iter1, v1))

/-- [frazil_large::list::{frazil_large::list::List}::release_on]: loop 1:
    Source: 'frazil-large/src/list.rs' -/
@[rust_loop]
def _root_.frazil_large.list.List.release_on_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (each : Std.Usize) (values : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => list.List.release_on_loop1.body each values iter1 v1)
    (iter, v)

/-- [frazil_large::list::{frazil_large::list::List}::release_on]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.release_on
  (self : list.List) (signer : list.Signer) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let n := alloc.vec.Vec.len self.positions
  let head ←
    lift (UScalar.cast_fromBool .Usize signer.share.group.profile.chain)
  let i ← signer.share.group.profile.terms.f + 1#usize
  let each ← view.POINT * i
  let b1 ← alloc.vec.Vec.is_empty Global self.picks
  if b1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let b2 ← alloc.vec.Vec.is_empty Global self.told
    if b2
    then
      let i1 := Slice.len b
      let i2 ← head + 32#usize
      let i3 ← each * n
      let i4 ← i2 + i3
      if i1 != i4
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := head }
        let (key1, values) ← core.slice.Slice.split_at s 32#usize
        let b3 ← list.List.meets self signer key1 values
        if b3
        then
          let v ←
            list.List.release_on_loop0 { start := 0#usize, «end» := n }
              self.told each values
          if signer.share.group.profile.chain
          then
            let i5 ← Slice.index_usize b 0#usize
            let i6 ← lift (UScalar.cast .Usize i5)
            list.List.bodies { self with told := v } signer i6 values out
          else
            list.List.bodies { self with told := v } signer 1#usize values out
        else
          let i5 ← rule.TRUE
          let b4 ← list.Signer.holds signer i5
          if b4
          then ok (core.result.Result.Err seed_engine.Abort.Test, self, out)
          else
            let v ←
              list.List.release_on_loop1 { start := 0#usize, «end» := n }
                self.told each values
            if signer.share.group.profile.chain
            then
              let i6 ← Slice.index_usize b 0#usize
              let i7 ← lift (UScalar.cast .Usize i6)
              list.List.bodies { self with told := v } signer i7 values out
            else
              list.List.bodies { self with told := v } signer 1#usize values
                out
    else ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)

/-- [frazil_large::list::{frazil_large::list::List}::release]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.release
  (self : list.List) (signer : list.Signer) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let n := alloc.vec.Vec.len self.positions
  if signer.share.group.profile.absent
  then list.List.release_on self signer b out
  else
    let i ← rule.OWN_POINT
    let b1 ← list.Signer.holds signer i
    let more ← lift (UScalar.cast_fromBool .Usize (¬ b1))
    let head ←
      lift (UScalar.cast_fromBool .Usize signer.share.group.profile.chain)
    let (keeper, tail) ←
      if self.rank <= signer.share.group.profile.terms.f
      then
        do
        let i1 ← view.POINT * n
        let i2 ← signer.share.group.profile.terms.f + more
        let i3 ← i1 * i2
        let tail1 ← i3 + 32#usize
        ok (true, tail1)
      else ok (false, 0#usize)
    let b2 ← alloc.vec.Vec.is_empty Global self.picks
    if b2
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let b3 ← alloc.vec.Vec.is_empty Global self.told
      if b3
      then
        let i1 := Slice.len b
        let i2 ← 8#usize * n
        let i3 ← head + i2
        let i4 ← i3 + tail
        if i1 != i4
        then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
        else
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := head }
          let i5 ← 8#usize * n
          let (told, rest) ← core.slice.Slice.split_at s i5
          if keeper
          then
            let b4 ← list.List.agrees self signer told rest
            if b4
            then
              let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 told
              if signer.share.group.profile.chain
              then
                let i6 ← Slice.index_usize b 0#usize
                let i7 ← lift (UScalar.cast .Usize i6)
                list.List.bodies { self with told := v } signer i7 told out
              else
                list.List.bodies { self with told := v } signer 1#usize told
                  out
            else
              let i6 ← rule.TRUE
              let b5 ← list.Signer.holds signer i6
              if b5
              then
                ok (core.result.Result.Err seed_engine.Abort.Test, self, out)
              else
                let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 told
                if signer.share.group.profile.chain
                then
                  let i7 ← Slice.index_usize b 0#usize
                  let i8 ← lift (UScalar.cast .Usize i7)
                  list.List.bodies { self with told := v } signer i8 told out
                else
                  list.List.bodies { self with told := v } signer 1#usize told
                    out
          else
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 told
            if signer.share.group.profile.chain
            then
              let i6 ← Slice.index_usize b 0#usize
              let i7 ← lift (UScalar.cast .Usize i6)
              list.List.bodies { self with told := v } signer i7 told out
            else
              list.List.bodies { self with told := v } signer 1#usize told out
      else ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)

/-- [frazil_large::list::{frazil_large::list::List}::next]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.next
  (self : list.List) (signer : list.Signer) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len b
  if i != 1#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let b1 ← alloc.vec.Vec.is_empty Global self.told
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let i1 ← Slice.index_usize b 0#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      list.List.bodies self signer i2 s out

/-- [frazil_large::list::{frazil_large::list::List}::shown]:
    Source: 'frazil-large/src/list.rs' -/
def _root_.frazil_large.list.List.shown
  (self : list.List) (signer : list.Signer) (position : Std.Usize)
  (key1 : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.keys
  if position < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) self.keys position
    let s ← lift (Array.to_slice a)
    let b ← seed_engine.hash.same s key1
    if b
    then ok true
    else let i1 ← rule.SHOWING
         let b1 ← list.Signer.holds signer i1
         ok (¬ b1)
  else ok false

end frazil_large
