-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Wire
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::setup::place]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.place_loop.body
  (list : Slice Std.U16) (x : Std.U16) (iter : core.ops.range.Range Std.Usize)
  :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ← Slice.index_usize list i
    if i1 = x
    then ok (done o)
    else ok (cont iter1)

/-- [varve::setup::place]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.place_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U16) (x : Std.U16)
  :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => setup.place_loop.body list x iter1)
    iter

/-- [varve::setup::place]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.place
  (list : Slice Std.U16) (x : Std.U16) : Result (Option Std.Usize) := do
  let i := Slice.len list
  setup.place_loop { start := 0#usize, «end» := i } list x

/-- [varve::setup::{varve::setup::Keyring}::signed]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Keyring.signed
  (self : setup.Keyring) (j : Std.U16) (context : Slice Std.U8)
  (message : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.parties
  let o ← setup.place s j
  match o with
  | none => ok false
  | some «at» =>
    let pk ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.verify.PublicKey) self.keys «at»
    ext.verify pk context message sig

/-- [varve::setup::{varve::setup::Keyring}::new]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Keyring.new : Result setup.Keyring := do
  ok
    {
      parties := (alloc.vec.Vec.new Std.U16),
      keys := (alloc.vec.Vec.new mldsa.verify.PublicKey)
    }

/-- [varve::setup::{varve::setup::Keyring}::add]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Keyring.add
  (self : setup.Keyring) (j : Std.U16) (key : mldsa.verify.PublicKey) :
  Result setup.Keyring
  := do
  let v ← alloc.vec.Vec.push self.parties j
  let v1 ← alloc.vec.Vec.push self.keys key
  ok { parties := v, keys := v1 }

/-- [varve::setup::{varve::setup::Plan}::keyed_below]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.keyed_below
  (self : setup.Plan) (u : Std.Usize) : Result Std.Usize := do
  if u <= self.first
  then ok 0#usize
  else
    let i ← u - self.first
    let i1 ← i - 1#usize
    let i2 ← i1 / self.every
    let passed ← i2 + 1#usize
    if passed < self.count
    then ok passed
    else ok self.count

/-- [varve::setup::TAIL]
    Source: 'varve/src/setup.rs' -/
@[global_simps, irreducible] def _root_.varve.setup.TAIL : Std.Usize := 205#usize

/-- [varve::setup::WIDTH]
    Source: 'varve/src/setup.rs' -/
@[global_simps, irreducible] def _root_.varve.setup.WIDTH : Std.Usize := 21#usize

/-- [varve::setup::{varve::setup::Plan}::pad_at]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.pad_at
  (self : setup.Plan) (u : Std.Usize) : Result Std.Usize := do
  let i ← u - 1#usize
  let i1 ← setup.WIDTH * i
  let i2 ← setup.Plan.keyed_below self u
  let i3 ← setup.TAIL * i2
  i1 + i3

/-- [varve::setup::{varve::setup::Plan}::rows]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.rows (self : setup.Plan) : Result Std.Usize := do
  self.views + self.spare

/-- [varve::setup::{varve::setup::Plan}::mask_at]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.mask_at
  (self : setup.Plan) (u : Std.Usize) : Result Std.Usize := do
  let i ← setup.Plan.rows self
  let i1 ← i + 1#usize
  let i2 ← setup.Plan.pad_at self i1
  let i3 ← u - 1#usize
  let i4 ← setup.WIDTH * i3
  i2 + i4

/-- [varve::setup::{varve::setup::Plan}::keyed]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.keyed
  (self : setup.Plan) (rank : Std.Usize) : Result Std.Usize := do
  let i ← rank * self.every
  self.first + i

/-- [varve::setup::{varve::setup::Plan}::rank]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.rank
  (self : setup.Plan) (u : Std.Usize) : Result (Option Std.Usize) := do
  let below ← setup.Plan.keyed_below self u
  if below < self.count
  then
    let i ← setup.Plan.keyed self below
    if i = u
    then ok (some below)
    else ok none
  else ok none

/-- [varve::setup::{varve::setup::Plan}::pad_len]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.pad_len
  (self : setup.Plan) (u : Std.Usize) : Result Std.Usize := do
  let o ← setup.Plan.rank self u
  let b := core.option.Option.is_some o
  if b
  then setup.WIDTH + setup.TAIL
  else ok setup.WIDTH

/-- [varve::setup::{varve::setup::Identity}::kem_seed]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Identity.kem_seed
  (self : setup.Identity) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let a ← hash.kem_seed self.secret
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [varve::setup::{varve::setup::Keyring}::pairs]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Keyring.pairs
  (self : setup.Keyring) (j : Std.U16) (key : ext.SigningKey) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.parties
  let o ← setup.place s j
  match o with
  | none => ok false
  | some «at» =>
    let pk ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        mldsa.verify.PublicKey) self.keys «at»
    let s1 ← lift (Array.to_slice pk.tr)
    let (sk, _) := key
    let a ← mldsa.sign.SigningKey.tr sk
    let s2 ← lift (Array.to_slice a)
    wire.same s1 s2

/-- [varve::setup::{varve::setup::Identity}::listed]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Identity.listed
  (self : setup.Identity) (keys : setup.Keyring)
  (encapsulation : Slice (alloc.vec.Vec Std.U8)) (j : Std.U16) :
  Result Bool
  := do
  if j < 1#u16
  then ok false
  else
    let i ← lift (UScalar.cast .Usize j)
    let i1 := Slice.len encapsulation
    if i > i1
    then ok false
    else
      let b ← setup.Keyring.pairs keys j self.signing
      if b
      then
        let z ← setup.Identity.kem_seed self
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let v ← ext.kem_key a
        let s := alloc.vec.Vec.deref v
        let i2 ← lift (UScalar.cast .Usize j)
        let i3 ← i2 - 1#usize
        let v1 ← Slice.index_usize encapsulation i3
        let s1 := alloc.vec.Vec.deref v1
        wire.same s s1
      else ok false

/-- [varve::setup::{varve::setup::Setup}::lists]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Setup.lists
  (self : setup.Setup) (identity : setup.Identity) (j : Std.U16) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.encapsulation
  setup.Identity.listed identity self.keys s j

/-- [varve::setup::set_bytes]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.set_bytes_loop.body
  (list : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    16#usize)) (Array Std.U8 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list i
    let i2 ← lift (UScalar.cast .Usize i1)
    let bit ← i2 - 1#usize
    let i3 ← bit % 8#usize
    let i4 ← 1#u8 <<< i3
    let i5 ← bit / 8#usize
    let i6 ← Array.index_usize out i5
    let i7 ← lift (i6 ||| i4)
    let a ← Array.update out i5 i7
    ok (cont (iter1, a))

/-- [varve::setup::set_bytes]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.set_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U16)
  (out : Array Std.U8 16#usize) :
  Result (Array Std.U8 16#usize)
  := do
  loop
    (fun (iter1, out1) => setup.set_bytes_loop.body list iter1 out1)
    (iter, out)

/-- [varve::setup::set_bytes]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.set_bytes
  (list : Slice Std.U16) : Result (Array Std.U8 16#usize) := do
  let out := Array.repeat 16#usize 0#u8
  let i := Slice.len list
  setup.set_bytes_loop { start := 0#usize, «end» := i } list out

/-- [varve::setup::COIN]
    Source: 'varve/src/setup.rs' -/
@[global_simps, irreducible]
def _root_.varve.setup.COIN : Result Std.Usize := do
  let i ← 2#usize * setup.WIDTH
  let i1 ← i + setup.TAIL
  i1 - 1#usize

/-- [varve::setup::{varve::setup::Plan}::pairs_len]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.pairs_len (self : setup.Plan) : Result Std.Usize := do
  let i ← setup.Plan.rows self
  let i1 ← i + 1#usize
  setup.Plan.mask_at self i1

/-- [varve::setup::others]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.others_loop.body
  (list : Slice Std.U16) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let o1 ← setup.place list j
    let b := core.option.Option.is_none o1
    if b
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [varve::setup::others]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.others_loop
  (iter : core.ops.range.Range Std.U16) (list : Slice Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => setup.others_loop.body list iter1 out1)
    (iter, out)

/-- [varve::setup::others]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.others
  (n : Std.Usize) (list : Slice Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i ← lift (UScalar.cast .U16 n)
  let i1 ← i + 1#u16
  setup.others_loop { start := 1#u16, «end» := i1 } list (alloc.vec.Vec.new
    Std.U16)

/-- [varve::setup::MAX_PARTIES]
    Source: 'varve/src/setup.rs' -/
@[global_simps, irreducible] def _root_.varve.setup.MAX_PARTIES : Std.Usize := 128#usize

/-- [varve::setup::{impl core::clone::Clone for varve::setup::Plan}::clone]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.Insts.CoreCloneClone.clone
  (self : setup.Plan) : Result setup.Plan := do
  ok self

/-- Trait implementation: [varve::setup::{impl core::clone::Clone for varve::setup::Plan}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Plan.Insts.CoreCloneClone : core.clone.Clone setup.Plan := {
  clone := setup.Plan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve::setup::{impl core::marker::Copy for varve::setup::Plan}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Plan.Insts.CoreMarkerCopy : core.marker.Copy setup.Plan := {
  cloneInst := setup.Plan.Insts.CoreCloneClone
}

/-- [varve::setup::{impl core::fmt::Debug for varve::setup::Plan}::fmt]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.Insts.CoreFmtDebug.fmt
  (self : setup.Plan) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.views
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.spare
  let dyn2 := Dyn.mk _ core.fmt.DebugUsize self.first
  let dyn3 := Dyn.mk _ core.fmt.DebugUsize self.every
  let dyn4 := Dyn.mk _ core.fmt.DebugUsize self.count
  let dyn5 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugBool) self.timely
  let values :=
    Array.to_slice (Array.make 6#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5 ])
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [
        Rust.toStr "views", Rust.toStr "spare", Rust.toStr "first", Rust.toStr "every", Rust.toStr
        "count", Rust.toStr "timely"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Plan") s values

/-- Trait implementation: [varve::setup::{impl core::fmt::Debug for varve::setup::Plan}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Plan.Insts.CoreFmtDebug : core.fmt.Debug setup.Plan := {
  fmt := setup.Plan.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [varve::setup::{impl core::marker::StructuralPartialEq for varve::setup::Plan}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Plan.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq setup.Plan := {
}

/-- [varve::setup::{impl core::cmp::PartialEq<varve::setup::Plan> for varve::setup::Plan}::eq]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.Insts.CoreCmpPartialEqPlan.eq
  (self : setup.Plan) (other : setup.Plan) : Result Bool := do
  if self.timely = other.timely
  then
    if self.views = other.views
    then
      if self.spare = other.spare
      then
        if self.first = other.first
        then
          if self.every = other.every
          then ok (self.count = other.count)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [varve::setup::{impl core::cmp::PartialEq<varve::setup::Plan> for varve::setup::Plan}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
impl_def setup.Plan.Insts.CoreCmpPartialEqPlan : core.cmp.PartialEq setup.Plan
  setup.Plan := {
  eq := setup.Plan.Insts.CoreCmpPartialEqPlan.eq
  ne := core.cmp.PartialEq.ne.trait_default
    setup.Plan.Insts.CoreCmpPartialEqPlan
}

/-- [varve::setup::{impl core::cmp::Eq for varve::setup::Plan}::assert_fields_are_eq]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  (self : setup.Plan) : Result Unit := do
  ok ()

/-- Trait implementation: [varve::setup::{impl core::cmp::Eq for varve::setup::Plan}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Plan.Insts.CoreCmpEq : core.cmp.Eq setup.Plan := {
  partialEqInst := setup.Plan.Insts.CoreCmpPartialEqPlan
  assert_fields_are_eq := setup.Plan.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [varve::setup::{varve::setup::Plan}::plain]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.plain (views : Std.Usize) : Result setup.Plan := do
  ok
    {
      views,
      spare := 0#usize,
      first := 1#usize,
      every := 1#usize,
      count := 0#usize,
      timely := false
    }

/-- [varve::setup::{varve::setup::Plan}::row]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.Plan.row_loop.body
  (x : Std.U128) (a : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← x >>> a
  if i >= 32#u128
  then let a1 ← a + 1#usize
       ok (cont a1)
  else ok (done a)

/-- [varve::setup::{varve::setup::Plan}::row]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.Plan.row_loop (x : Std.U128) (a : Std.Usize) : Result Std.Usize := do
  loop
    (fun a1 => setup.Plan.row_loop.body x a1)
    a

/-- [varve::setup::{varve::setup::Plan}::row]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.row
  (self : setup.Plan) (view : Std.U64) : Result (Option Std.Usize) := do
  if view = 0#u64
  then ok none
  else
    let i ← lift (UScalar.cast .U64 self.views)
    if view <= i
    then let i1 ← lift (UScalar.cast .Usize view)
         ok (some i1)
    else
      let i1 ← lift (UScalar.cast .U64 self.views)
      let i2 ← view - i1
      let i3 ← lift (UScalar.cast .U128 i2)
      let x ← i3 + 15#u128
      let a ← setup.Plan.row_loop x 0#usize
      let i4 ← 16#usize * a
      let i5 ← x >>> a
      let i6 ← lift (UScalar.cast .Usize i5)
      let i7 ← i4 + i6
      let spare ← i7 - 16#usize
      if spare < self.spare
      then let i8 ← self.views + 1#usize
           let i9 ← i8 + spare
           ok (some i9)
      else ok none

/-- [varve::setup::{varve::setup::Plan}::valid]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Plan.valid (self : setup.Plan) : Result Bool := do
  let sizes : Bool ←
    if self.views >= 1#usize
    then
      do
      let i ← 1#usize <<< 20#i32
      if self.views <= i
      then
        if self.spare <= 960#usize
        then let i1 ← 1#usize <<< 14#i32
             ok (self.count <= i1)
        else ok false
      else ok false
    else ok false
  let steps : Bool ←
    if self.first >= 1#usize
    then
      do
      let i ← 1#usize <<< 20#i32
      if self.first <= i
      then
        if self.every >= 1#usize
        then let i1 ← 1#usize <<< 16#i32
             ok (self.every <= i1)
        else ok false
      else ok false
    else ok false
  if sizes
  then
    if steps
    then
      if self.count = 0#usize
      then ok true
      else
        let i ← self.count - 1#usize
        let i1 ← i * self.every
        let i2 ← self.first + i1
        ok (i2 <= self.views)
    else ok false
  else ok false

/-- [varve::setup::{impl core::clone::Clone for varve::setup::Listing}::clone]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Listing.Insts.CoreCloneClone.clone
  (self : setup.Listing) : Result setup.Listing := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.verifying
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.encapsulation
  ok { verifying := v, encapsulation := v1 }

/-- Trait implementation: [varve::setup::{impl core::clone::Clone for varve::setup::Listing}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Listing.Insts.CoreCloneClone : core.clone.Clone setup.Listing := {
  clone := setup.Listing.Insts.CoreCloneClone.clone
}

/-- [varve::setup::{varve::setup::Keyring}::holds]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.Keyring.holds_loop.body
  (self : setup.Keyring) (parties : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then
      let s := alloc.vec.Vec.deref self.parties
      let i1 ← Slice.index_usize parties i
      let o1 ← setup.place s i1
      let all1 := core.option.Option.is_some o1
      ok (cont (iter1, all1))
    else ok (cont (iter1, false))

/-- [varve::setup::{varve::setup::Keyring}::holds]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.Keyring.holds_loop
  (iter : core.ops.range.Range Std.Usize) (self : setup.Keyring)
  (parties : Slice Std.U16) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => setup.Keyring.holds_loop.body self parties iter1
      all1)
    (iter, all)

/-- [varve::setup::{varve::setup::Keyring}::holds]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Keyring.holds
  (self : setup.Keyring) (parties : Slice Std.U16) : Result Bool := do
  let i := Slice.len parties
  setup.Keyring.holds_loop { start := 0#usize, «end» := i } self parties true

/-- [varve::setup::{impl core::default::Default for varve::setup::Keyring}::default]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Keyring.Insts.CoreDefaultDefault.default : Result setup.Keyring := do
  setup.Keyring.new

/-- Trait implementation: [varve::setup::{impl core::default::Default for varve::setup::Keyring}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Keyring.Insts.CoreDefaultDefault : core.default.Default setup.Keyring
  := {
  default := setup.Keyring.Insts.CoreDefaultDefault.default
}

/-- [varve::setup::described]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.described_loop.body
  (listings : Slice setup.Listing) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize listings i
    let s := alloc.vec.Vec.deref l.verifying
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let l1 ← Slice.index_usize listings i
    let s1 := alloc.vec.Vec.deref l1.encapsulation
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [varve::setup::described]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.described_loop
  (iter : core.ops.range.Range Std.Usize) (listings : Slice setup.Listing)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.described_loop.body listings iter1 out1)
    (iter, out)

/-- [varve::setup::described]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.described
  (plan : setup.Plan) (listings : Slice setup.Listing) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U32 plan.views)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i1 ← lift (UScalar.cast .U32 plan.spare)
  let a1 ← lift (core.num.U32.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i2 ← lift (UScalar.cast .U32 plan.first)
  let a2 ← lift (core.num.U32.to_le_bytes i2)
  let s2 ← lift (Array.to_slice a2)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let i3 ← lift (UScalar.cast .U32 plan.every)
  let a3 ← lift (core.num.U32.to_le_bytes i3)
  let s3 ← lift (Array.to_slice a3)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let i4 ← lift (UScalar.cast .U32 plan.count)
  let a4 ← lift (core.num.U32.to_le_bytes i4)
  let s4 ← lift (Array.to_slice a4)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s4
  let i5 ← lift (UScalar.cast_fromBool .U8 plan.timely)
  let out5 ← alloc.vec.Vec.push out4 i5
  let i6 := Slice.len listings
  setup.described_loop { start := 0#usize, «end» := i6 } listings out5

/-- [varve::setup::signature_keys]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.signature_keys_loop.body
  (listings : Slice setup.Listing) (iter : core.ops.range.Range Std.Usize)
  (out : setup.Keyring) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.Keyring)
    (Option setup.Keyring))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← i1 + 1#u16
    let l ← Slice.index_usize listings i
    let s := alloc.vec.Vec.deref l.verifying
    let o1 ← ext.lasting_key s
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← setup.Keyring.add out i2 val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          setup.Keyring residual
      ok (done o2)

/-- [varve::setup::signature_keys]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.signature_keys_loop
  (iter : core.ops.range.Range Std.Usize) (listings : Slice setup.Listing)
  (out : setup.Keyring) :
  Result (Option setup.Keyring)
  := do
  loop
    (fun (iter1, out1) => setup.signature_keys_loop.body listings iter1 out1)
    (iter, out)

/-- [varve::setup::signature_keys]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.signature_keys
  (listings : Slice setup.Listing) : Result (Option setup.Keyring) := do
  let out ← setup.Keyring.new
  let i := Slice.len listings
  setup.signature_keys_loop { start := 0#usize, «end» := i } listings out

/-- [varve::setup::encapsulation_keys]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.encapsulation_keys_loop.body
  (listings : Slice setup.Listing) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let l ← Slice.index_usize listings i
    let s := alloc.vec.Vec.deref l.encapsulation
    let b ← ext.kem_key_valid s
    if b
    then
      let l1 ← Slice.index_usize listings i
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 l1.encapsulation
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))
    else ok (done none)

/-- [varve::setup::encapsulation_keys]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.encapsulation_keys_loop
  (iter : core.ops.range.Range Std.Usize) (listings : Slice setup.Listing)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => setup.encapsulation_keys_loop.body listings iter1
      out1)
    (iter, out)

/-- [varve::setup::encapsulation_keys]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.encapsulation_keys
  (listings : Slice setup.Listing) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len listings
  setup.encapsulation_keys_loop { start := 0#usize, «end» := i } listings
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [varve::setup::{varve::setup::Setup}::new]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Setup.new
  («name» : Array Std.U8 32#usize) (plan : setup.Plan)
  (listings : Slice setup.Listing) :
  Result (Option setup.Setup)
  := do
  let n := Slice.len listings
  if n < 4#usize
  then ok none
  else
    if n > setup.MAX_PARTIES
    then ok none
    else
      let b ← setup.Plan.valid plan
      if b
      then
        let o ← setup.encapsulation_keys listings
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let o1 ← setup.signature_keys listings
          let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i ← n - 1#usize
            let f ← i / 3#usize
            let v ← setup.described plan listings
            let s := alloc.vec.Vec.deref v
            let a ← hash.sid «name» s
            let i1 ← n - f
            ok (some
              {
                sid := a,
                n,
                f,
                t := i1,
                plan,
                keys := val1,
                encapsulation := val
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              setup.Setup residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            setup.Setup residual
      else ok none

/-- [varve::setup::{impl core::ops::drop::Drop for varve::setup::Identity}::drop]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Identity.Insts.CoreOpsDropDrop.drop
  (self : setup.Identity) : Result setup.Identity := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  ok { self with secret := a, own := a1 }

/-- [varve::setup::{varve::setup::Identity}::new]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Identity.new
  (signing_seed : Array Std.U8 32#usize) (secret : Array Std.U8 64#usize) :
  Result (Option (setup.Identity × setup.Listing))
  := do
  let o ← ext.lasting_pair signing_seed
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (signing, verifying) := val
    let a ← hash.own secret
    let z ← setup.Identity.kem_seed { signing, secret, own := a }
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let encapsulation ← ext.kem_key a1
    ok (some ({ signing, secret, own := a }, { verifying, encapsulation }))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (setup.Identity × setup.Listing) residual

/-- [varve::setup::{varve::setup::Identity}::signing_key]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Identity.signing_key
  (self : setup.Identity) : Result ext.SigningKey := do
  ok self.signing

/-- [varve::setup::{varve::setup::Identity}::sign]:
    Source: 'varve/src/setup.rs' -/
def _root_.varve.setup.Identity.sign
  (self : setup.Identity) (context : Slice Std.U8) (message : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len context
  if i >= 6#usize
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) context
        { «end» := 6#usize }
    let s1 ←
      lift (Array.to_slice
        (Array.make 6#usize [ 118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8 ]))
    let b ← wire.same s s1
    if b
    then ok none
    else ext.sign self.signing context message rnd
  else ext.sign self.signing context message rnd

/-- Trait implementation: [varve::setup::{impl core::ops::drop::Drop for varve::setup::Identity}]
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.Identity.Insts.CoreOpsDropDrop : core.ops.drop.Drop setup.Identity
  := {
  drop := setup.Identity.Insts.CoreOpsDropDrop.drop
}

/-- [varve::setup::set_of]: loop body 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop_body]
def _root_.varve.setup.set_of_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (Option (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some bit =>
    let i ← bit / 8#usize
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← bit % 8#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u8)
    if i5 = 1#u8
    then
      if bit >= n
      then ok (done none)
      else
        let i6 ← lift (UScalar.cast .U16 bit)
        let i7 ← i6 + 1#u16
        let out1 ← alloc.vec.Vec.push out i7
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [varve::setup::set_of]: loop 0:
    Source: 'varve/src/setup.rs' -/
@[rust_loop]
def _root_.varve.setup.set_of_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (n : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, out1) => setup.set_of_loop.body bytes «at» n iter1 out1)
    (iter, out)

/-- [varve::setup::set_of]:
    Source: 'varve/src/setup.rs' -/
@[reducible]
def _root_.varve.setup.set_of
  (bytes : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  setup.set_of_loop { start := 0#usize, «end» := setup.MAX_PARTIES } bytes «at»
    n (alloc.vec.Vec.new Std.U16)

end varve
