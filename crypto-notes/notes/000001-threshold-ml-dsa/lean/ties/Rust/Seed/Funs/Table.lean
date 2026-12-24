-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Count
import Rust.Seed.Funs.Field
import Rust.Seed.Funs.Open
import Rust.Seed.Funs.Setup
import Rust.Seed.Funs.Tree
import Rust.Seed.Funs.Wire
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::table::tag]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.tag
  (coin : Slice Std.U16) (pad : Slice Std.U16) (mask : Slice Std.U16) :
  Result (Array Std.U16 21#usize)
  := do
  let out ← field.hankel 21#usize coin pad
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ← field.add_assign s mask
  ok (to_slice_mut_back s1)

/-- [varve::table::{varve::table::Head}::to_bytes]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.to_bytes
  (self : table.Head) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.sid)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.run)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 := alloc.vec.Vec.deref self.dealers
  let a ← setup.set_bytes s2
  let s3 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
  let s4 := alloc.vec.Vec.deref self.helpers
  let a1 ← setup.set_bytes s4
  let s5 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s5
  let s6 := alloc.vec.Vec.deref self.coin
  let out4 ← field.pack s6 out3
  let s7 ← lift (Array.to_slice self.capsules)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s7

/-- [varve::table::table_root]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.table_root
  (head : table.Head) (top : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let v ← table.Head.to_bytes head
  let s := alloc.vec.Vec.deref v
  hash.root s top

/-- [varve::table::{varve::table::Table}::root]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Table.root
  (self : table.Table) : Result (Array Std.U8 48#usize) := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      48#usize)) self.tree 1#usize
  table.table_root self.head a

/-- [varve::table::{varve::table::Row}::to_bytes]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.to_bytes (self : table.Row) : Result (alloc.vec.Vec Std.U8) := do
  let s := alloc.vec.Vec.deref self.values
  open.packed s

/-- [varve::table::{varve::table::Row}::digest]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.digest
  (self : table.Row) (run : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let i ← lift (UScalar.cast .U32 self.u)
  let v ← table.Row.to_bytes self
  let s := alloc.vec.Vec.deref v
  hash.leaf run i s

/-- [varve::table::{varve::table::Table}::new]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.Table.new_loop.body
  (head : table.Head) (rows : alloc.vec.Vec table.Row)
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (table.Head × (alloc.vec.Vec (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (head, leaves))
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice table.Row)
        rows i
    let a ← table.Row.digest r head.run
    let leaves1 ← alloc.vec.Vec.push leaves a
    ok (cont (iter1, leaves1))

/-- [varve::table::{varve::table::Table}::new]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.Table.new_loop
  (iter : core.ops.range.Range Std.Usize) (head : table.Head)
  (rows : alloc.vec.Vec table.Row)
  (leaves : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (table.Head × (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, leaves1) => table.Table.new_loop.body head rows iter1 leaves1)
    (iter, leaves)

/-- [varve::table::{varve::table::Table}::new]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Table.new
  (head : table.Head) (capsules : alloc.vec.Vec Std.U8)
  (rows : alloc.vec.Vec table.Row) :
  Result table.Table
  := do
  let i := alloc.vec.Vec.len rows
  let leaves := alloc.vec.Vec.with_capacity (Array Std.U8 48#usize) i
  let i1 := alloc.vec.Vec.len rows
  let (head1, leaves1) ←
    table.Table.new_loop { start := 0#usize, «end» := i1 } head rows leaves
  let s := alloc.vec.Vec.deref leaves1
  let v ← tree.build s
  ok { head := head1, capsules, rows, tree := v }

/-- [varve::table::head_id]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.head_id (head : table.Head) : Result (Array Std.U8 48#usize) := do
  let a := Array.repeat 48#usize 0#u8
  table.table_root head a

/-- [varve::table::{varve::table::Head}::own_len]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.own_len
  (self : table.Head) (setup1 : setup.Setup) (u : Std.Usize) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.dealers
  let i1 ← setup.WIDTH * i
  let i2 ← setup.Plan.pad_len setup1.plan u
  let i3 := alloc.vec.Vec.len self.dealers
  let i4 ← i3 - setup1.t
  let i5 ← i2 * i4
  i1 + i5

/-- [varve::table::{varve::table::Head}::leaf_len]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.leaf_len
  (self : table.Head) (setup1 : setup.Setup) (u : Std.Usize) :
  Result Std.Usize
  := do
  let i ← table.Head.own_len self setup1 u
  let i1 ← setup.Plan.pad_len setup1.plan u
  let i2 ← i1 + setup.WIDTH
  let i3 := alloc.vec.Vec.len self.missing
  let i4 ← i2 * i3
  let i5 := alloc.vec.Vec.len self.helpers
  let i6 ← i4 * i5
  i + i6

/-- [varve::table::{varve::table::Row}::new]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.new
  (setup1 : setup.Setup) (head : table.Head) (u : Std.Usize)
  (values : alloc.vec.Vec Std.U16) :
  Result (Option table.Row)
  := do
  let fits : Bool ←
    if u >= 1#usize
    then
      do
      let i ← setup.Plan.rows setup1.plan
      if u <= i
      then
        let i1 := alloc.vec.Vec.len values
        let i2 ← table.Head.leaf_len head setup1 u
        ok (i1 = i2)
      else ok false
    else ok false
  if fits
  then let a ← table.head_id head
       ok (some { u, values, head := a })
  else ok none

/-- [varve::table::capsules_digest]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.capsules_digest
  (capsules : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  hash.capsules capsules

/-- [varve::table::pair]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.pair
  (run : Array Std.U8 48#usize) (u : Std.Usize) (j : Std.U16) (h : Std.U16)
  (m : Std.Usize) (key : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← lift (UScalar.cast .U32 u)
  let i1 ← lift (UScalar.cast .U8 j)
  let i2 ← lift (UScalar.cast .U8 h)
  let i3 ← m + setup.WIDTH
  hash.pad run i i1 i2 key i3

/-- [varve::table::short_key]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.short_key
  (run : Array Std.U8 48#usize) (u : Std.Usize) (j : Std.U16) (h : Std.U16)
  (secret : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← lift (UScalar.cast .U32 u)
  let i1 ← lift (UScalar.cast .U8 j)
  let i2 ← lift (UScalar.cast .U8 h)
  hash.key run i i1 i2 secret

/-- [varve::table::pairs]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.pairs_loop.body
  (p : setup.Plan) (run : Array Std.U8 48#usize) (j : Std.U16) (h : Std.U16)
  (secret : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16))) (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let m ← setup.Plan.pad_len p u
    let pad ← setup.Plan.pad_at p u
    let mask ← setup.Plan.mask_at p u
    let a ← table.short_key run u j h secret
    let key ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key
    let v ← table.pair run u j h m a1
    let both ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← pad + m
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) v1 { start := pad, «end» := i }
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) both
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U16) v2 { «end» := m }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU16 s s1
    let v3 := index_mut_back s2
    let out1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) out1
    let i1 ← mask + setup.WIDTH
    let (s3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U16) v4 { start := mask, «end» := i1 }
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) both
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U16) v5 { start := m }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU16 s3 s4
    let v6 := index_mut_back1 s5
    let out2 := deref_mut_back1 v6
    ok (cont (iter1, out2))

/-- [varve::table::pairs]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (p : setup.Plan)
  (run : Array Std.U8 48#usize) (j : Std.U16) (h : Std.U16)
  (secret : Array Std.U8 32#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, out1) => table.pairs_loop.body p run j h secret iter1 out1)
    (iter, out)

/-- [varve::table::pairs]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.pairs
  (setup1 : setup.Setup) (run : Array Std.U8 48#usize) (j : Std.U16)
  (h : Std.U16) (secret : Array Std.U8 32#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  let i ← setup.Plan.pairs_len setup1.plan
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← setup.Plan.rows setup1.plan
  let i2 ← i1 + 1#usize
  table.pairs_loop { start := 1#usize, «end» := i2 } setup1.plan run j h secret
    out

/-- [varve::table::HEAD]
    Source: 'varve/src/table.rs' -/
@[global_simps, irreducible]
def _root_.varve.table.HEAD : Result Std.Usize := do
  let i ← 3#usize * wire.DIGEST
  let i1 ← i + 32#usize
  let i2 ← setup.COIN
  let i3 ← i2 / 2#usize
  let i4 ← i3 * 3#usize
  i1 + i4

/-- [varve::table::seed]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.seed
  (run : Array Std.U8 48#usize) (view : Std.U64) (value : Slice Std.U16) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) value { «end» := setup.WIDTH }
  let v ← open.packed s
  let s1 := alloc.vec.Vec.deref v
  hash.seed run view s1

/-- [varve::table::{impl core::clone::Clone for varve::table::Head}::clone]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.Insts.CoreCloneClone.clone
  (self : table.Head) : Result table.Head := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.sid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.run
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.dealers
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.missing
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.helpers
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.coin
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.capsules
  ok
    {
      sid := a,
      run := a1,
      dealers := v,
      missing := v1,
      helpers := v2,
      coin := v3,
      capsules := a2
    }

/-- Trait implementation: [varve::table::{impl core::clone::Clone for varve::table::Head}]
    Source: 'varve/src/table.rs' -/
@[reducible]
def _root_.varve.table.Head.Insts.CoreCloneClone : core.clone.Clone table.Head := {
  clone := table.Head.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve::table::{impl core::marker::StructuralPartialEq for varve::table::Head}]
    Source: 'varve/src/table.rs' -/
@[reducible]
def _root_.varve.table.Head.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq table.Head := {
}

/-- [varve::table::{impl core::cmp::PartialEq<varve::table::Head> for varve::table::Head}::eq]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.Insts.CoreCmpPartialEqHead.eq
  (self : table.Head) (other : table.Head) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.sid
      other.sid
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.run
        other.run
    if b1
    then
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16 self.dealers
          other.dealers
      if b2
      then
        let b3 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16
            self.missing other.missing
        if b3
        then
          let b4 ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16
              self.helpers other.helpers
          if b4
          then
            let b5 ←
              alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU16
                self.coin other.coin
            if b5
            then
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                self.capsules other.capsules
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [varve::table::{impl core::cmp::PartialEq<varve::table::Head> for varve::table::Head}]
    Source: 'varve/src/table.rs' -/
@[reducible]
impl_def table.Head.Insts.CoreCmpPartialEqHead : core.cmp.PartialEq table.Head
  table.Head := {
  eq := table.Head.Insts.CoreCmpPartialEqHead.eq
  ne := core.cmp.PartialEq.ne.trait_default
    table.Head.Insts.CoreCmpPartialEqHead
}

/-- [varve::table::{impl core::cmp::Eq for varve::table::Head}::assert_fields_are_eq]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.Insts.CoreCmpEq.assert_fields_are_eq
  (self : table.Head) : Result Unit := do
  ok ()

/-- Trait implementation: [varve::table::{impl core::cmp::Eq for varve::table::Head}]
    Source: 'varve/src/table.rs' -/
@[reducible]
def _root_.varve.table.Head.Insts.CoreCmpEq : core.cmp.Eq table.Head := {
  partialEqInst := table.Head.Insts.CoreCmpPartialEqHead
  assert_fields_are_eq := table.Head.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [varve::table::{varve::table::Head}::from_bytes]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Head.from_bytes
  (setup1 : setup.Setup) (bytes : Slice Std.U8) :
  Result (Option table.Head)
  := do
  let i := Slice.len bytes
  let i1 ← table.HEAD
  if i != i1
  then ok none
  else
    let a ← wire.digest_at bytes 0#usize
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a setup1.sid
    if b
    then ok none
    else
      let i2 ← 2#usize * wire.DIGEST
      let o ← setup.set_of bytes i2 setup1.n
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i3 ← 2#usize * wire.DIGEST
        let i4 ← i3 + 16#usize
        let o1 ← setup.set_of bytes i4 setup1.n
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s := alloc.vec.Vec.deref val
          let missing ← setup.others setup1.n s
          let b1 ← alloc.vec.Vec.is_empty Global missing
          let wanted ←
            if b1
            then ok 0#usize
            else do
                 let i5 ← 2#usize * setup1.f
                 i5 + 1#usize
          let i5 := alloc.vec.Vec.len val
          if i5 < setup1.t
          then ok none
          else
            let i6 := alloc.vec.Vec.len val1
            if i6 != wanted
            then ok none
            else
              let i7 ← 2#usize * wire.DIGEST
              let i8 ← i7 + 32#usize
              let i9 ← table.HEAD
              let i10 ← i9 - wire.DIGEST
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                  { start := i8, «end» := i10 }
              let i11 ← setup.COIN
              let o2 ← field.unpack s1 i11
              let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let run ← wire.digest_at bytes wire.DIGEST
                let i12 ← table.HEAD
                let i13 ← i12 - wire.DIGEST
                let capsules ← wire.digest_at bytes i13
                ok (some
                  {
                    sid := setup1.sid,
                    run,
                    dealers := val,
                    missing,
                    helpers := val1,
                    coin := val2,
                    capsules
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  table.Head residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            table.Head residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          table.Head residual

/-- [varve::table::gives]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.gives
  (head : table.Head) (u : Std.Usize) (j : Std.U16) (h : Std.U16)
  (m : Std.Usize) (key : Array Std.U8 32#usize) (offset : Slice Std.U16)
  (entry : Slice Std.U16) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let both ← table.pair head.run u j h m key
  let s := alloc.vec.Vec.deref head.coin
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U16)
      both { «end» := m }
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U16) both { start := m }
  let found ← table.tag s s1 s2
  let s3 ← lift (Array.to_slice found)
  let b ← field.equal s3 entry
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let (s4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U16) both { start := m }
    let s5 ←
      Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s4
    let both1 := index_mut_back s5
    let both2 ← alloc.vec.Vec.truncate Global both1 m
    let i := Slice.len offset
    let (s6, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U16) both2 { «end» := i }
    let s7 ← field.add_assign s6 offset
    let both3 := index_mut_back1 s7
    ok (some both3)
  else
    let _ ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) both
    ok none

/-- [varve::table::{varve::table::Row}::from_path]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.from_path
  (setup1 : setup.Setup) (root : Array Std.U8 48#usize) (head : table.Head)
  (u : Std.Usize) (leaf : Slice Std.U8) (path : Slice (Array Std.U8 48#usize))
  :
  Result (Option table.Row)
  := do
  if u < 1#usize
  then ok none
  else
    let i ← setup.Plan.rows setup1.plan
    if u > i
    then ok none
    else
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 head.sid
          setup1.sid
      if b
      then ok none
      else
        let i1 ← table.Head.leaf_len head setup1 u
        let o ← field.unpack leaf i1
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let o1 ← table.Row.new setup1 head u val
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i2 ← setup.Plan.rows setup1.plan
            let i3 ← u - 1#usize
            let a ← table.Row.digest val1 head.run
            let o2 ← tree.climb i2 i3 a path
            let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let a1 ← table.table_root head val2
              let b1 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1
                  root
              if b1
              then ok (some val1)
              else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                table.Row residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              table.Row residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            table.Row residual

/-- [varve::table::{varve::table::Row}::own]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.own
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  («at» : Std.Usize) (key : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let m ← setup.Plan.pad_len setup1.plan self.u
  let (head1, «from», «to») ←
    if «at» >= setup1.t
    then
      do
      let i := alloc.vec.Vec.len head.dealers
      let i1 ← setup.WIDTH * i
      let i2 ← «at» - setup1.t
      let i3 ← m * i2
      let from1 ← i1 + i3
      let to1 ← from1 + m
      ok (head, from1, to1)
    else ok (head, 0#usize, 0#usize)
  let i ← setup.WIDTH * «at»
  let i1 ← «at» + 1#usize
  let i2 ← setup.WIDTH * i1
  let entry ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      self.values { start := i, «end» := i2 }
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      head1.dealers «at»
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      self.values { start := «from», «end» := «to» }
  table.gives head1 self.u i3 0#u16 m key s entry

/-- [varve::table::{varve::table::Row}::helped]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.helped
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  («at» : Std.Usize) (helper : Std.Usize) (key : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let m ← setup.Plan.pad_len setup1.plan self.u
  let i ← table.Head.own_len head setup1 self.u
  let i1 ← m + setup.WIDTH
  let i2 := alloc.vec.Vec.len head.helpers
  let i3 ← «at» * i2
  let i4 ← i3 + helper
  let i5 ← i1 * i4
  let «from» ← i + i5
  let i6 ← «from» + m
  let offset ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      self.values { start := «from», «end» := i6 }
  let i7 ← «from» + m
  let i8 ← «from» + m
  let i9 ← i8 + setup.WIDTH
  let entry ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      self.values { start := i7, «end» := i9 }
  let i10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      head.missing «at»
  let i11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      head.helpers helper
  table.gives head self.u i10 i11 m key offset entry

/-- [varve::table::{varve::table::Row}::all_helped]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.Row.all_helped_loop.body
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  («at» : Std.Usize) (named1 : Slice Std.U16) (field1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U16)))) (Option (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U16)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some rows))
  | some k =>
    let s := alloc.vec.Vec.deref head.helpers
    let i ← Slice.index_usize named1 k
    let o1 ← setup.place s i
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← wire.KEY * k
      let i2 ← 16#usize + i1
      let a ← wire.key_at field1 i2
      let o2 ← table.Row.helped self setup1 head «at» val a
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (v, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U16.Insts.ZeroizeDefaultIsZeroes))) rows
        let v1 ← alloc.vec.Vec.push v val1
        let rows1 := deref_mut_back v1
        ok (cont (iter1, rows1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o3 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
            residual
        ok (done o3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16))) residual
      ok (done o2)

/-- [varve::table::{varve::table::Row}::all_helped]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.Row.all_helped_loop
  (iter : core.ops.range.Range Std.Usize) (self : table.Row)
  (setup1 : setup.Setup) (head : table.Head) («at» : Std.Usize)
  (named1 : Slice Std.U16) (field1 : Slice Std.U8)
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16))) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
  := do
  loop
    (fun (iter1, rows1) => table.Row.all_helped_loop.body self setup1 head «at»
      named1 field1 iter1 rows1)
    (iter, rows)

/-- [varve::table::{varve::table::Row}::all_helped]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.all_helped
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  («at» : Std.Usize) (named1 : Slice Std.U16) (field1 : Slice Std.U8) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
  := do
  let rows ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U16))
  let i := Slice.len named1
  table.Row.all_helped_loop { start := 0#usize, «end» := i } self setup1 head
    «at» named1 field1 rows

/-- [varve::table::{varve::table::Row}::serves]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.serves
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  (view : Std.U64) :
  Result Bool
  := do
  let s ← lift (Array.to_slice head.sid)
  let s1 ← lift (Array.to_slice setup1.sid)
  let b ← wire.same s s1
  if b
  then
    let a ← table.head_id head
    let s2 ← lift (Array.to_slice a)
    let s3 ← lift (Array.to_slice self.head)
    let b1 ← wire.same s2 s3
    if b1
    then
      let o ← setup.Plan.row setup1.plan view
      match o with
      | none => ok false
      | some u => ok (u = self.u)
    else ok false
  else ok false

/-- [varve::table::{varve::table::Row}::point]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.point
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head) (j : Std.U16)
  (field1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let s := alloc.vec.Vec.deref head.dealers
  let o ← setup.place s j
  match o with
  | none =>
    let s1 := alloc.vec.Vec.deref head.missing
    let o1 ← setup.place s1 j
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len field1
      let i1 ← setup1.f + 1#usize
      let i2 ← wire.KEY * i1
      let i3 ← 16#usize + i2
      if i != i3
      then ok none
      else
        let o2 ← setup.set_of field1 0#usize setup1.n
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i4 := alloc.vec.Vec.len val1
          let i5 ← setup1.f + 1#usize
          if i4 != i5
          then ok none
          else
            let s2 := alloc.vec.Vec.deref val1
            let o3 ← table.Row.all_helped self setup1 head val s2 field1
            let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s3 := alloc.vec.Vec.deref val1
              let v ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U16.Insts.ZeroizeDefaultIsZeroes))) val2
              let s4 := alloc.vec.Vec.deref v
              let i6 ← setup.Plan.pad_len setup1.plan self.u
              let v1 ← field.through s3 s4 i6 0#u16
              ok (some v1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                (alloc.vec.Vec Std.U16) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U16) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U16) residual
  | some «at» =>
    let i := Slice.len field1
    if i != wire.KEY
    then ok none
    else
      let a ← wire.key_at field1 0#usize
      table.Row.own self setup1 head «at» a

/-- [varve::table::{varve::table::Row}::check]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.check
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  (view : Std.U64) (j : Std.U16) (field1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let b ← table.Row.serves self setup1 head view
  if b
  then table.Row.point self setup1 head j field1
  else ok none

/-- [varve::table::{varve::table::Row}::check_hashed]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.check_hashed
  (self : table.Row) (setup1 : setup.Setup) (hashed : table.HashedHead)
  (view : Std.U64) (j : Std.U16) (field1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let s ← lift (Array.to_slice hashed.head.sid)
  let s1 ← lift (Array.to_slice setup1.sid)
  let b ← wire.same s s1
  if b
  then
    let s2 ← lift (Array.to_slice hashed.id)
    let s3 ← lift (Array.to_slice self.head)
    let b1 ← wire.same s2 s3
    if b1
    then
      let o ← setup.Plan.row setup1.plan view
      let b2 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          core.cmp.PartialEqUsize o (some self.u)
      if b2
      then table.Row.point self setup1 hashed.head j field1
      else ok none
    else ok none
  else ok none

/-- [varve::table::{varve::table::Row}::check_all]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.Row.check_all_loop.body
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  (voters : Slice Std.U16) (fields : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some rows))
  | some k =>
    if k > 0#usize
    then
      let i ← k - 1#usize
      let i1 ← Slice.index_usize voters i
      let i2 ← Slice.index_usize voters k
      if i1 >= i2
      then ok (done none)
      else
        let i3 ← Slice.index_usize voters k
        let v ← Slice.index_usize fields k
        let s := alloc.vec.Vec.deref v
        let o1 ← table.Row.point self setup1 head i3 s
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let rows1 ← alloc.vec.Vec.push rows val
          ok (cont (iter1, rows1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o2 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U16)) residual
          ok (done o2)
    else
      let i ← Slice.index_usize voters k
      let v ← Slice.index_usize fields k
      let s := alloc.vec.Vec.deref v
      let o1 ← table.Row.point self setup1 head i s
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let rows1 ← alloc.vec.Vec.push rows val
        ok (cont (iter1, rows1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U16)) residual
        ok (done o2)

/-- [varve::table::{varve::table::Row}::check_all]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.Row.check_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : table.Row)
  (setup1 : setup.Setup) (head : table.Head) (voters : Slice Std.U16)
  (fields : Slice (alloc.vec.Vec Std.U8))
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, rows1) => table.Row.check_all_loop.body self setup1 head
      voters fields iter1 rows1)
    (iter, rows)

/-- [varve::table::{varve::table::Row}::check_all]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.check_all
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  (voters : Slice Std.U16) (fields : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let i := Slice.len voters
  table.Row.check_all_loop { start := 0#usize, «end» := i } self setup1 head
    voters fields (alloc.vec.Vec.new (alloc.vec.Vec Std.U16))

/-- [varve::table::{varve::table::Row}::open]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.open
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  (view : Std.U64) (voters : Slice Std.U16)
  (fields : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let b ← table.Row.serves self setup1 head view
  if b
  then
    let i := Slice.len voters
    if i != setup1.t
    then ok none
    else
      let i1 := Slice.len fields
      if i1 != setup1.t
      then ok none
      else
        let o ← table.Row.check_all self setup1 head voters fields
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s := alloc.vec.Vec.deref val
          let i2 ← setup.Plan.pad_len setup1.plan self.u
          let v ← field.through voters s i2 0#u16
          ok (some v)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U16) residual
  else ok none

/-- [varve::table::{varve::table::Row}::open_seed]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Row.open_seed
  (self : table.Row) (setup1 : setup.Setup) (head : table.Head)
  (view : Std.U64) (voters : Slice Std.U16)
  (fields : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option ((Array Std.U8 32#usize) × (alloc.vec.Vec Std.U16)))
  := do
  let o ← table.Row.open self setup1 head view voters fields
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let a ← table.seed head.run view s
    ok (some (a, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array Std.U8 32#usize) × (alloc.vec.Vec Std.U16)) residual

/-- [varve::table::{varve::table::HashedHead}::new]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.HashedHead.new (head : table.Head) : Result table.HashedHead := do
  let id ← table.head_id head
  ok { head, id }

/-- [varve::table::rows_of]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.rows_of_loop.body
  (a : Array Std.U8 48#usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (p : setup.Plan) (k : setup.Keyring)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (head : table.Head)
  (bytes : Slice Std.U8) (id : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec table.Row)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    table.Row) × Std.Usize) (Option ((alloc.vec.Vec table.Row) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some (rows, «at»)))
  | some u =>
    let len ←
      table.Head.leaf_len head
        {
          sid := a,
          n := i,
          f := i1,
          t := i2,
          plan := p,
          keys := k,
          encapsulation := v
        } u
    let i3 ← field.packed_len len
    let next ← «at» + i3
    let i4 := Slice.len bytes
    if i4 < next
    then ok (done none)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» := next }
      let o1 ← field.unpack s len
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let rows1 ←
          alloc.vec.Vec.push rows ({ u, values := val, head := id } :
            table.Row)
        ok (cont (iter1, rows1, next))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            ((alloc.vec.Vec table.Row) × Std.Usize) residual
        ok (done o2)

/-- [varve::table::rows_of]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.rows_of_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 48#usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (p : setup.Plan)
  (k : setup.Keyring) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (head : table.Head) (bytes : Slice Std.U8) (rows : alloc.vec.Vec table.Row)
  («at» : Std.Usize) (id : Array Std.U8 48#usize) :
  Result (Option ((alloc.vec.Vec table.Row) × Std.Usize))
  := do
  loop
    (fun (iter1, rows1, at1) => table.rows_of_loop.body a i i1 i2 p k v head
      bytes id iter1 rows1 at1)
    (iter, rows, «at»)

/-- [varve::table::rows_of]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.rows_of
  (setup1 : setup.Setup) (head : table.Head) (bytes : Slice Std.U8)
  («from» : Std.Usize) :
  Result (Option ((alloc.vec.Vec table.Row) × Std.Usize))
  := do
  let id ← table.head_id head
  let i ← setup.Plan.rows setup1.plan
  let i1 ← i + 1#usize
  table.rows_of_loop { start := 1#usize, «end» := i1 } setup1.sid setup1.n
    setup1.f setup1.t setup1.plan setup1.keys setup1.encapsulation head bytes
    (alloc.vec.Vec.new table.Row) «from» id

/-- [varve::table::{varve::table::Table}::place_of]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Table.place_of
  (self : table.Table) (setup1 : setup.Setup) (view : Std.U64) :
  Result (Option Std.Usize)
  := do
  let o ← setup.Plan.row setup1.plan view
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len self.rows
    if val <= i
    then let i1 ← val - 1#usize
         ok (some i1)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [varve::table::{varve::table::Table}::path]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Table.path
  (self : table.Table) (u : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  if u < 1#usize
  then ok (alloc.vec.Vec.new (Array Std.U8 48#usize))
  else
    let i := alloc.vec.Vec.len self.rows
    if u > i
    then ok (alloc.vec.Vec.new (Array Std.U8 48#usize))
    else
      let s := alloc.vec.Vec.deref self.tree
      let i1 ← u - 1#usize
      tree.path s i1

/-- [varve::table::{varve::table::Table}::to_bytes]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.Table.to_bytes_loop.body
  (v : alloc.vec.Vec table.Row) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice table.Row) v i
    let s := alloc.vec.Vec.deref r.values
    let out1 ← field.pack s out
    ok (cont (iter1, out1))

/-- [varve::table::{varve::table::Table}::to_bytes]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.Table.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec table.Row)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => table.Table.to_bytes_loop.body v iter1 out1)
    (iter, out)

/-- [varve::table::{varve::table::Table}::to_bytes]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Table.to_bytes
  (self : table.Table) : Result (alloc.vec.Vec Std.U8) := do
  let out ← table.Head.to_bytes self.head
  let s := alloc.vec.Vec.deref self.capsules
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i := alloc.vec.Vec.len self.rows
  table.Table.to_bytes_loop { start := 0#usize, «end» := i } self.rows out1

/-- [varve::table::{varve::table::Table}::from_bytes]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Table.from_bytes
  (setup1 : setup.Setup) (root : Array Std.U8 48#usize) (bytes : Slice Std.U8)
  :
  Result (Option table.Table)
  := do
  let i := Slice.len bytes
  let i1 ← table.HEAD
  if i < i1
  then ok none
  else
    let i2 ← table.HEAD
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i2 }
    let o ← table.Head.from_bytes setup1 s
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 := alloc.vec.Vec.len val.missing
      let i4 ← wire.CAPSULE * i3
      let i5 := alloc.vec.Vec.len val.helpers
      let i6 ← i4 * i5
      let i7 ← table.HEAD
      let «at» ← i7 + i6
      let i8 := Slice.len bytes
      if i8 < «at»
      then ok none
      else
        let i9 ← table.HEAD
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i9, «end» := «at» }
        let a ← table.capsules_digest s1
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
            val.capsules
        if b
        then ok none
        else
          let o1 ← table.rows_of setup1 val bytes «at»
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (rows, «end») := val1
            let i10 ← table.HEAD
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := i10, «end» := «at» }
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            let table1 ← table.Table.new val v rows
            let i11 := Slice.len bytes
            if «end» = i11
            then
              let a1 ← table.Table.root table1
              let b1 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1
                  root
              if b1
              then ok (some table1)
              else ok none
            else ok none
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              table.Table residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        table.Table residual

/-- [varve::table::capsule_keys]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.capsule_keys_loop.body
  (dk : Slice Std.U8) (capsules : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (Array Std.U8 32#usize)))) (alloc.vec.Vec
    (zeroize.Zeroizing (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some h =>
    let i ← wire.CAPSULE * h
    let i1 ← h + 1#usize
    let i2 ← wire.CAPSULE * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) capsules { start := i, «end» := i2 }
    let o1 ← ext.decapsulate dk s
    match o1 with
    | none =>
      let a := Array.repeat 32#usize 0#u8
      let z ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let keys1 ← alloc.vec.Vec.push keys z
      ok (cont (iter1, keys1))
    | some key =>
      let keys1 ← alloc.vec.Vec.push keys key
      ok (cont (iter1, keys1))

/-- [varve::table::capsule_keys]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.capsule_keys_loop
  (iter : core.ops.range.Range Std.Usize) (dk : Slice Std.U8)
  (capsules : Slice Std.U8)
  (keys : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, keys1) => table.capsule_keys_loop.body dk capsules iter1
      keys1)
    (iter, keys)

/-- [varve::table::capsule_keys]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.capsule_keys
  (dk : Slice Std.U8) (capsules : Slice Std.U8) (first : Std.Usize)
  (count1 : Std.Usize) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let keys :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (Array Std.U8 32#usize))
      count1
  let i ← first + count1
  table.capsule_keys_loop { start := first, «end» := i } dk capsules keys

/-- [varve::table::padded]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.padded_loop.body
  (i : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow (alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8))
  := do
  let i1 := alloc.vec.Vec.len out
  let i2 ← i + 1#usize
  let i3 ← wire.KEY * i2
  let i4 ← 16#usize + i3
  if i1 < i4
  then let out1 ← alloc.vec.Vec.push out 0#u8
       ok (cont out1)
  else ok (done out)

/-- [varve::table::padded]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.padded_loop
  (i : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun out1 => table.padded_loop.body i out1)
    out

/-- [varve::table::padded]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.padded
  (setup1 : setup.Setup) (field1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← setup1.f + 1#usize
  let i1 ← wire.KEY * i
  let i2 ← 16#usize + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out field1
  table.padded_loop setup1.f out1

/-- [varve::table::unpadded]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.unpadded
  (setup1 : setup.Setup) (head : table.Head) (j : Std.U16)
  (bytes : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s := alloc.vec.Vec.deref head.dealers
  let o ← setup.place s j
  let b := core.option.Option.is_some o
  let (setup2, len) ←
    if b
    then ok (setup1, wire.KEY)
    else
      do
      let i ← setup1.f + 1#usize
      let i1 ← wire.KEY * i
      let len1 ← 16#usize + i1
      ok (setup1, len1)
  let i := Slice.len bytes
  if i < len
  then ok none
  else
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := len }
    let v ← table.padded setup2 s1
    let s2 := alloc.vec.Vec.deref v
    let b1 ← wire.same s2 bytes
    if b1
    then
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := len }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      ok (some v1)
    else ok none

/-- [varve::table::gave]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.gave (point : Option (alloc.vec.Vec Std.U16)) : Result Bool := do
  match point with
  | none => ok false
  | some point1 =>
    let _ ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) point1
    ok true

/-- [varve::table::{varve::table::Voter}::new]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Voter.new
  (me : setup.Identity) (j : Std.U16) (head : table.Head)
  (capsules : Slice Std.U8) :
  Result (Option table.Voter)
  := do
  let count1 := alloc.vec.Vec.len head.helpers
  let i := Slice.len capsules
  let i1 := alloc.vec.Vec.len head.missing
  let i2 ← wire.CAPSULE * i1
  let i3 ← i2 * count1
  if i = i3
  then
    let a ← table.capsules_digest capsules
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
        head.capsules
    if b
    then ok none
    else
      let s := alloc.vec.Vec.deref head.missing
      let o ← setup.place s j
      let keys ←
        match o with
        | none =>
          ok (alloc.vec.Vec.new (zeroize.Zeroizing (Array Std.U8 32#usize)))
        | some «at» =>
          do
          let z ← setup.Identity.kem_seed me
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let z1 ← ext.kem_expanded a1
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z1
          let s1 := alloc.vec.Vec.deref v
          let i4 ← «at» * count1
          table.capsule_keys s1 capsules i4 count1
      let z ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) 
          me.own
      ok (some { j, sid := head.sid, run := head.run, secret := z, keys })
  else ok none

/-- [varve::table::{varve::table::Voter}::on]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Voter.on
  (setup1 : setup.Setup) (me : setup.Identity) (j : Std.U16)
  (head : table.Head) (capsules : Slice Std.U8) (joins : Slice Std.U8) :
  Result (Option table.Voter)
  := do
  let s ← lift (Array.to_slice head.sid)
  let s1 ← lift (Array.to_slice setup1.sid)
  let b ← wire.same s s1
  if b
  then
    let b1 ← setup.Setup.lists setup1 me j
    if b1
    then
      let b2 ← count.names head.sid head.run joins
      if b2
      then table.Voter.new me j head capsules
      else ok none
    else ok none
  else ok none

/-- [varve::table::{varve::table::Voter}::field]: loop body 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop_body]
def _root_.varve.table.Voter.field_loop.body
  (i : Std.U16) (v : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (a : Array Std.U8 48#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (p : setup.Plan) (k : setup.Keyring)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 48#usize)
  (a2 : Array Std.U8 48#usize) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (v5 : alloc.vec.Vec Std.U16) (a3 : Array Std.U8 48#usize) (row : table.Row)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (named1 : alloc.vec.Vec Std.U16) (keys : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U16) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (named1, keys))
  | some h =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v4 h
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (Array Std.U8 32#usize))) v h
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let key ← table.short_key a2 row.u i i4 a4
    let i5 := alloc.vec.Vec.len named1
    if i5 <= i2
    then
      let o1 ←
        table.Row.helped row
          {
            sid := a,
            n := i1,
            f := i2,
            t := i3,
            plan := p,
            keys := k,
            encapsulation := v1
          }
          {
            sid := a1,
            run := a2,
            dealers := v2,
            missing := v3,
            helpers := v4,
            coin := v5,
            capsules := a3
          } «at» h key
      let b ← table.gave o1
      if b
      then
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
            v4 h
        let named2 ← alloc.vec.Vec.push named1 i6
        let s ← lift (Array.to_slice key)
        let keys1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s
        ok (cont (iter1, named2, keys1))
      else ok (cont (iter1, named1, keys))
    else ok (cont (iter1, named1, keys))

/-- [varve::table::{varve::table::Voter}::field]: loop 0:
    Source: 'varve/src/table.rs' -/
@[rust_loop]
def _root_.varve.table.Voter.field_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (v : alloc.vec.Vec (zeroize.Zeroizing (Array Std.U8 32#usize)))
  (a : Array Std.U8 48#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (p : setup.Plan) (k : setup.Keyring)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 48#usize)
  (a2 : Array Std.U8 48#usize) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec Std.U16) (v4 : alloc.vec.Vec Std.U16)
  (v5 : alloc.vec.Vec Std.U16) (a3 : Array Std.U8 48#usize) (row : table.Row)
  («at» : Std.Usize) (named1 : alloc.vec.Vec Std.U16)
  (keys : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U16) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, named2, keys1) => table.Voter.field_loop.body i v a i1 i2 i3 p
      k v1 a1 a2 v2 v3 v4 v5 a3 row «at» iter1 named2 keys1)
    (iter, named1, keys)

/-- [varve::table::{varve::table::Voter}::field]:
    Source: 'varve/src/table.rs' -/
def _root_.varve.table.Voter.field
  (self : table.Voter) (setup1 : setup.Setup) (head : table.Head)
  (row : table.Row) (view : Std.U64) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice setup1.sid)
  let s1 ← lift (Array.to_slice self.sid)
  let b ← wire.same s s1
  let (head1, own) ←
    if b
    then
      do
      let s2 ← lift (Array.to_slice head.sid)
      let s3 ← lift (Array.to_slice self.sid)
      let b1 ← wire.same s2 s3
      let b2 : Bool ←
        if b1
        then
          do
          let s4 ← lift (Array.to_slice head.run)
          let s5 ← lift (Array.to_slice self.run)
          wire.same s4 s5
        else ok false
      ok (head, b2)
    else ok (head, false)
  if own
  then
    let b1 ← table.Row.serves row setup1 head1 view
    if b1
    then
      let s2 := alloc.vec.Vec.deref head1.dealers
      let o ← setup.place s2 self.j
      let b2 := core.option.Option.is_some o
      if b2
      then
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.secret
        let a1 ← table.short_key head1.run row.u self.j 0#u16 a
        let a2 ←
          ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1
        let s3 ← lift (Array.to_slice a2)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        ok (some v)
      else
        let s3 := alloc.vec.Vec.deref head1.missing
        let o1 ← setup.place s3 self.j
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i ← setup1.f + 1#usize
          let i1 ← wire.KEY * i
          let keys := alloc.vec.Vec.with_capacity Std.U8 i1
          let i2 := alloc.vec.Vec.len self.keys
          let (named1, keys1) ←
            table.Voter.field_loop { start := 0#usize, «end» := i2 } 
              self.j self.keys setup1.sid setup1.n setup1.f setup1.t
              setup1.plan setup1.keys setup1.encapsulation head1.sid 
              head1.run head1.dealers head1.missing head1.helpers head1.coin
              head1.capsules row val (alloc.vec.Vec.new Std.U16) keys
          let keys2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) keys1
          let i3 := alloc.vec.Vec.len named1
          let i4 ← setup1.f + 1#usize
          if i3 != i4
          then ok none
          else
            let s4 := alloc.vec.Vec.deref named1
            let a ← setup.set_bytes s4
            let s5 ← lift (Array.to_slice a)
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) keys2
            let s6 := alloc.vec.Vec.deref v
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
            let s7 := alloc.vec.Vec.deref out1
            ct.open_slice core.marker.CopyU8 s7
            ok (some out1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U8) residual
    else ok none
  else ok none

end varve
