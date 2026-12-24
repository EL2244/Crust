-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::profile::{frazil::profile::Profile}::arc]: loop body 0:
    Source: 'frazil/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil.profile.Profile.arc_loop.body
  (self : profile.Profile) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let i2 ← i1 % self.n
    let i3 ← 1#u32 <<< i2
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [frazil::profile::{frazil::profile::Profile}::arc]: loop 0:
    Source: 'frazil/src/profile.rs' -/
@[rust_loop]
def _root_.frazil.profile.Profile.arc_loop
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (first : Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => profile.Profile.arc_loop.body self first iter1 out1)
    (iter, out)

/-- [frazil::profile::{frazil::profile::Profile}::arc]:
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Profile.arc
  (self : profile.Profile) (first : Std.Usize) (count : Std.Usize) :
  Result Std.U32
  := do
  profile.Profile.arc_loop { start := 0#usize, «end» := count } self first
    0#u32

/-- [frazil::profile::{frazil::profile::Profile}::all]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.all (self : profile.Profile) : Result Std.U32 := do
  let i ← 1#u32 <<< self.n
  i - 1#u32

/-- [frazil::profile::{frazil::profile::Profile}::arc_in]: loop body 0:
    Source: 'frazil/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil.profile.Profile.arc_in_loop.body
  (first : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let i2 := alloc.vec.Vec.len all
    let i3 ← i1 % i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i3
    let i5 ← 1#u32 <<< i4
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [frazil::profile::{frazil::profile::Profile}::arc_in]: loop 0:
    Source: 'frazil/src/profile.rs' -/
@[rust_loop]
def _root_.frazil.profile.Profile.arc_in_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => profile.Profile.arc_in_loop.body first all iter1
      out1)
    (iter, out)

/-- [frazil::profile::{frazil::profile::Profile}::arc_in]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.arc_in
  (set : Std.U32) (first : Std.Usize) (count : Std.Usize) :
  Result Std.U32
  := do
  let all ← seed_engine.program.members set
  let b ← alloc.vec.Vec.is_empty Global all
  let i ← if b
          then ok 0#usize
          else ok count
  profile.Profile.arc_in_loop { start := 0#usize, «end» := i } first all 0#u32

/-- [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Seeds> for frazil::profile::Seeds}::eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq
  (self : profile.Seeds) (other : profile.Seeds) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [frazil::profile::{frazil::profile::Profile}::fixed]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.fixed (self : profile.Profile) : Result Bool := do
  profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq self.seeds profile.Seeds.Signers

/-- [frazil::profile::{frazil::profile::Profile}::panel]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.panel
  (self : profile.Profile) (part : Std.Usize) (attempt : Std.Usize)
  (k : Std.Usize) :
  Result Std.U32
  := do
  let b ← profile.Profile.fixed self
  if b
  then
    if self.signers = 0#u32
    then ok 0#u32
    else
      let size ← Array.index_usize self.panels part
      let i ← Array.index_usize self.panels part
      let i1 ← i - self.cheaters
      let room ← i1 - 1#usize
      let i2 ← self.n - self.t
      let helpers ← if room < i2
                    then ok room
                    else self.n - self.t
      let i3 ← attempt + k
      let i4 ← size - helpers
      let i5 ← profile.Profile.arc_in self.signers i3 i4
      let i6 ← profile.Profile.all self
      let i7 ← lift (~~~ self.signers)
      let i8 ← lift (i6 &&& i7)
      let i9 ← attempt + k
      let i10 ← profile.Profile.arc_in i8 i9 helpers
      ok (i5 ||| i10)
  else
    let i ← attempt + k
    let i1 ← Array.index_usize self.panels part
    profile.Profile.arc self i i1

/-- [frazil::profile::PLACES]
    Source: 'frazil/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.frazil.profile.PLACES : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 1280#usize, 1536#usize ]

/-- [frazil::profile::{frazil::profile::Profile}::piece]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.piece
  (self : profile.Profile) (part : Std.Usize) (k : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← Array.index_usize profile.PLACES part
  let i1 ← i * k
  let i2 ← i1 / self.n
  let i3 ← Array.index_usize profile.PLACES part
  let i4 ← k + 1#usize
  let i5 ← i3 * i4
  let i6 ← i5 / self.n
  ok (i2, i6)

/-- [frazil::profile::{frazil::profile::Profile}::scale]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.scale
  (self : profile.Profile) (part : Std.Usize) : Result Std.U64 := do
  let second ←
    match self.row with
    | profile.Row.Three => ok 43#u64
    | profile.Row.Two => ok 86#u64
    | profile.Row.Small => ok 44#u64
  if part = 0#usize
  then 12#u64 * second
  else ok second

/-- [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Row> for frazil::profile::Row}::eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Row.Insts.CoreCmpPartialEqRow.eq
  (self : profile.Row) (other : profile.Row) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [frazil::levers::{frazil::profile::Profile}::pulls]:
    Source: 'frazil/src/levers.rs' -/
def _root_.frazil.levers.Profile.pulls
  (self : profile.Profile) (levers1 : Std.U8) : Result Bool := do
  let i ← lift (self.levers &&& levers1)
  ok (i != 0#u8)

/-- [frazil::levers::{frazil::profile::Profile}::with_levers]:
    Source: 'frazil/src/levers.rs' -/
def _root_.frazil.levers.Profile.with_levers
  (self : profile.Profile) (levers1 : Std.U8) : Result profile.Profile := do
  ok { self with levers := levers1 }

/-- [frazil::levers::HALF]
    Source: 'frazil/src/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.levers.HALF : Std.U8 := 2#u8

/-- [frazil::profile::{frazil::profile::Profile}::ring]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.ring
  (self : profile.Profile) (part : Std.Usize) : Result Std.Usize := do
  let b ← levers.Profile.pulls self levers.HALF
  if b
  then
    let p ← levers.Profile.with_levers self 0#u8
    let i ← profile.Profile.ring p part
    i + 1#usize
  else
    let b1 ← profile.Row.Insts.CoreCmpPartialEqRow.eq self.row profile.Row.Two
    let i ← lift (UScalar.cast_fromBool .Usize b1)
    let i1 ← 17#usize + i
    i1 - part
partial_fixpoint

/-- [frazil::levers::CUT]
    Source: 'frazil/src/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.levers.CUT : Std.U8 := 8#u8

/-- [frazil::profile::{frazil::profile::Profile}::slot]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.slot
  (self : profile.Profile) (s : Std.Usize) : Result Std.U8 := do
  if s = 0#usize
  then ok 0#u8
  else let i ← self.n + s
       ok (UScalar.cast .U8 i)

/-- [frazil::profile::{frazil::profile::Profile}::small]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.small
  (self : profile.Profile) : Result seed_engine.small.Small := do
  let i ← self.n + self.slots
  let i1 ← i - 1#usize
  seed_engine.small.Small.of i1

/-- [frazil::profile::{frazil::profile::Profile}::signs]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.signs
  (self : profile.Profile) (j : Std.Usize) : Result Bool := do
  let b ← profile.Profile.fixed self
  if b
  then let i ← self.signers >>> j
       let i1 ← lift (i &&& 1#u32)
       ok (i1 = 1#u32)
  else ok true

/-- [frazil::sealed::{impl core::cmp::PartialEq<frazil::sealed::Guards> for frazil::sealed::Guards}::eq]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Guards.Insts.CoreCmpPartialEqGuards.eq
  (self : sealed.Guards) (other : sealed.Guards) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | sealed.Guards.None => ok true
    | sealed.Guards.All => ok true
    | sealed.Guards.Signers __self_0 =>
      match other with
      | sealed.Guards.None => ok true
      | sealed.Guards.All => ok true
      | sealed.Guards.Signers __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [frazil::sealed::{impl core::cmp::PartialEq<frazil::sealed::Guards> for frazil::sealed::Guards}]
    Source: 'frazil/src/sealed.rs' -/
@[reducible]
impl_def sealed.Guards.Insts.CoreCmpPartialEqGuards : core.cmp.PartialEq
  sealed.Guards sealed.Guards := {
  eq := sealed.Guards.Insts.CoreCmpPartialEqGuards.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sealed.Guards.Insts.CoreCmpPartialEqGuards
}

/-- [frazil::sealed::{frazil::profile::Profile}::sealed]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Profile.sealed (self : profile.Profile) : Result Bool := do
  core.cmp.PartialEq.ne.trait_default
    sealed.Guards.Insts.CoreCmpPartialEqGuards self.guards sealed.Guards.None

/-- [frazil::profile::{frazil::profile::Profile}::sets]: loop body 0:
    Source: 'frazil/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil.profile.Profile.sets_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (all : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i1 =>
    let i2 ← i - i1
    let i3 ← all * i2
    let i4 ← i1 + 1#usize
    let all1 ← i3 / i4
    ok (cont (iter1, all1))

/-- [frazil::profile::{frazil::profile::Profile}::sets]: loop 0:
    Source: 'frazil/src/profile.rs' -/
@[rust_loop]
def _root_.frazil.profile.Profile.sets_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (all : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, all1) => profile.Profile.sets_loop.body i iter1 all1)
    (iter, all)

/-- [frazil::profile::{frazil::profile::Profile}::sets]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.sets (self : profile.Profile) : Result Std.Usize := do
  let all ←
    profile.Profile.sets_loop { start := 0#usize, «end» := self.f } self.n
      1#usize
  match self.seeds with
  | profile.Seeds.All => ok all
  | profile.Seeds.Covering =>
    match self.n.val with
    | 9 => ok 12#usize
    | _ => ok 39468#usize
  | profile.Seeds.Signers =>
    match self.n.val with
    | 9 => ok 10#usize
    | _ => ok 24322#usize

/-- [frazil::profile::{frazil::profile::Profile}::primes]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.primes
  (self : profile.Profile) : Result (Array Std.U32 5#usize) := do
  let i ← profile.Profile.sets self
  let i1 ← 1#usize <<< 15#i32
  if i < i1
  then ok (Array.make 5#usize [ 31#u32, 37#u32, 41#u32, 43#u32, 47#u32 ])
  else ok (Array.make 5#usize [ 41#u32, 43#u32, 47#u32, 53#u32, 59#u32 ])

/-- [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Form> for frazil::profile::Form}::eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Form.Insts.CoreCmpPartialEqForm.eq
  (self : profile.Form) (other : profile.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [frazil::profile::{frazil::profile::Profile}::modulus]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.modulus (self : profile.Profile) : Result Std.U64 := do
  let p ← profile.Profile.primes self
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.form profile.Form.Three
  if b
  then seed_engine.large.P
  else
    let i ← Array.index_usize p 0#usize
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← Array.index_usize p 1#usize
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i1 * i3
    let i5 ← Array.index_usize p 2#usize
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← i4 * i6
    let i8 ← Array.index_usize p 3#usize
    let i9 ← lift (UScalar.cast .U64 i8)
    let i10 ← i7 * i9
    let i11 ← Array.index_usize p 4#usize
    let i12 ← lift (UScalar.cast .U64 i11)
    i10 * i12

/-- [frazil::profile::{frazil::profile::Profile}::late]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.impl.late (self : profile.Profile) : Result Std.Usize := do
  let b ← profile.Profile.fixed self
  if b
  then ok self.cheaters
  else ok self.f

/-- [frazil::profile::{frazil::profile::Profile}::lanes]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.lanes (self : profile.Profile) : Result Std.Usize := do
  let i ← profile.Profile.impl.late self
  self.t - i

/-- [frazil::profile::{frazil::profile::Profile}::garblers]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.garblers
  (self : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize) :
  Result Std.U32
  := do
  let b ← profile.Profile.fixed self
  let (self1, among) ←
    if b
    then ok (self, self.signers)
    else do
         let among1 ← profile.Profile.all self
         ok (self, among1)
  let i ← profile.Profile.impl.late self1
  let i1 ← i + 1#usize
  let i2 ← attempt * i1
  let i3 ← turn + i2
  let i4 ← profile.Profile.impl.late self1
  let i5 ← i4 + 1#usize
  profile.Profile.arc_in among i3 i5

/-- [frazil::profile::{frazil::profile::Profile}::bundles]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.bundles (self : profile.Profile) : Result Std.Usize := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← profile.Profile.lanes self
  core.num.Usize.div_ceil i i1

/-- [frazil::profile::GAMMA]
    Source: 'frazil/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil.profile.GAMMA : Std.Usize := 128#usize

/-- [frazil::profile::CIRCLE]
    Source: 'frazil/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil.profile.CIRCLE : Std.Usize := 22#usize

/-- [frazil::families::PLANE]
    Source: 'frazil/src/families.rs' -/
@[global_simps, irreducible]
def _root_.frazil.families.PLANE : Array Std.U32 12#usize :=
  Array.make 12#usize [
    7#u32, 56#u32, 73#u32, 84#u32, 98#u32, 140#u32, 146#u32, 161#u32, 266#u32,
    273#u32, 292#u32, 448#u32
    ]

/-- [frazil::families::TEN]
    Source: 'frazil/src/families.rs' -/
@[global_simps, irreducible]
def _root_.frazil.families.TEN : Array Std.U32 11#usize :=
  Array.make 11#usize [
    7157#u32, 7643#u32, 7799#u32, 8103#u32, 11997#u32, 14231#u32, 16043#u32,
    26547#u32, 34655#u32, 16782527#u32, 16782751#u32
    ]

/-- [frazil::families::over]: loop body 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop_body]
def _root_.frazil.families.over_loop.body
  (a : Std.Usize) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    if b != 0#usize
    then
      let i ← b * y
      let i1 ← i % 23#usize
      if i1 = a
      then ok (cont (iter1, y))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil::families::over]: loop 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop]
def _root_.frazil.families.over_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => families.over_loop.body a b iter1 out1)
    (iter, out)

/-- [frazil::families::over]:
    Source: 'frazil/src/families.rs' -/
@[reducible]
def _root_.frazil.families.over (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  families.over_loop { start := 0#usize, «end» := 23#usize } a b 23#usize

/-- [frazil::families::moebius]: loop body 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop_body]
def _root_.frazil.families.moebius_loop.body
  (a : Std.Usize) (b : Std.Usize) (c : Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let (above, below) ←
      if x < 23#usize
      then
        do
        let i ← a * x
        let i1 ← i + b
        let i2 ← i1 % 23#usize
        let i3 ← c * x
        let i4 ← i3 + d
        let i5 ← i4 % 23#usize
        ok (i2, i5)
      else ok (a, c)
    let i ← families.over above below
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        out x
    let out1 := index_mut_back i
    ok (cont (iter1, out1))

/-- [frazil::families::moebius]: loop 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop]
def _root_.frazil.families.moebius_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize) (b : Std.Usize)
  (c : Std.Usize) (d : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => families.moebius_loop.body a b c d iter1 out1)
    (iter, out)

/-- [frazil::families::moebius]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.moebius
  (a : Std.Usize) (b : Std.Usize) (c : Std.Usize) (d : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneUsize 24#usize 25#usize
  families.moebius_loop { start := 0#usize, «end» := 24#usize } a b c d out

/-- [frazil::families::enter]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.enter
  (set : Std.U32) (seen : Slice Std.U64) (out : alloc.vec.Vec Std.U32) :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U32))
  := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← i / 64#usize
  let i2 ← Slice.index_usize seen i1
  let i3 ← set % 64#u32
  let i4 ← i2 >>> i3
  let i5 ← lift (i4 &&& 1#u64)
  if i5 = 0#u64
  then
    let i6 ← set % 64#u32
    let i7 ← 1#u64 <<< i6
    let i8 ← lift (UScalar.cast .Usize set)
    let i9 ← i8 / 64#usize
    let i10 ← Slice.index_usize seen i9
    let i11 ← lift (i10 ||| i7)
    let seen1 ← Slice.update seen i9 i11
    let out1 ← alloc.vec.Vec.push out set
    ok (seen1, out1)
  else ok (seen, out)

/-- [frazil::families::image]: loop body 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop_body]
def _root_.frazil.families.image_loop.body
  (map : Slice Std.Usize) (list1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list1 i
    let i2 ← Slice.index_usize map i1
    let i3 ← 1#u32 <<< i2
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [frazil::families::image]: loop 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop]
def _root_.frazil.families.image_loop
  (iter : core.ops.range.Range Std.Usize) (map : Slice Std.Usize)
  (list1 : alloc.vec.Vec Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => families.image_loop.body map list1 iter1 out1)
    (iter, out)

/-- [frazil::families::image]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.image
  (set : Std.U32) (map : Slice Std.Usize) : Result Std.U32 := do
  let list1 ← seed_engine.program.members set
  let i := alloc.vec.Vec.len list1
  families.image_loop { start := 0#usize, «end» := i } map list1 0#u32

/-- [frazil::families::orbits]: loop body 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop_body]
def _root_.frazil.families.orbits_loop0.body
  (iter : core.ops.range.Range Std.Usize) (seen : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seen, out))
  | some i =>
    let i1 ← Array.index_usize families.TEN i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seen)
    let (s1, out1) ← families.enter i1 s out
    let seen1 := deref_mut_back s1
    ok (cont (iter1, seen1, out1))

/-- [frazil::families::orbits]: loop 0:
    Source: 'frazil/src/families.rs' -/
@[rust_loop]
def _root_.frazil.families.orbits_loop0
  (iter : core.ops.range.Range Std.Usize) (seen : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, seen1, out1) => families.orbits_loop0.body iter1 seen1 out1)
    (iter, seen, out)

/-- [frazil::families::orbits]: loop body 1:
    Source: 'frazil/src/families.rs' -/
@[rust_loop_body]
def _root_.frazil.families.orbits_loop1.body
  (maps : Array (alloc.vec.Vec Std.Usize) 3#usize)
  (seen : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec Std.U32)
  (done1 : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32) ×
    Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len out
  if done1 < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
        done1
    let v ← Array.index_usize maps 0#usize
    let s := alloc.vec.Vec.deref v
    let i2 ← families.image i1 s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seen)
    let (s2, out1) ← families.enter i2 s1 out
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out1
        done1
    let v1 ← Array.index_usize maps 1#usize
    let s3 := alloc.vec.Vec.deref v1
    let i4 ← families.image i3 s3
    let seen1 := deref_mut_back s2
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut seen1)
    let (s5, out2) ← families.enter i4 s4 out1
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out2
        done1
    let v2 ← Array.index_usize maps 2#usize
    let s6 := alloc.vec.Vec.deref v2
    let i6 ← families.image i5 s6
    let seen2 := deref_mut_back1 s5
    let (s7, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut seen2)
    let (s8, out3) ← families.enter i6 s7 out2
    let done2 ← done1 + 1#usize
    let seen3 := deref_mut_back2 s8
    ok (cont (seen3, out3, done2))
  else ok (done out)

/-- [frazil::families::orbits]: loop 1:
    Source: 'frazil/src/families.rs' -/
@[rust_loop]
def _root_.frazil.families.orbits_loop1
  (maps : Array (alloc.vec.Vec Std.Usize) 3#usize)
  (seen : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec Std.U32)
  (done1 : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (seen1, out1, done2) => families.orbits_loop1.body maps seen1 out1
      done2)
    (seen, out, done1)

/-- [frazil::families::orbits]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.orbits : Result (alloc.vec.Vec Std.U32) := do
  let v ← families.moebius 1#usize 1#usize 0#usize 1#usize
  let v1 ← families.moebius 2#usize 0#usize 0#usize 1#usize
  let v2 ← families.moebius 0#usize 22#usize 1#usize 0#usize
  let i ← 1#usize <<< 19#i32
  let seen ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let s ← lift (Array.to_slice families.TEN)
  let i1 := Slice.len s
  let (seen1, out) ←
    families.orbits_loop0 { start := 0#usize, «end» := i1 } seen
      (alloc.vec.Vec.new Std.U32)
  let out1 ←
    families.orbits_loop1 (Array.make 3#usize [ v, v1, v2 ]) seen1 out 0#usize
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s2 ← core.slice.Slice.sort_unstable core.cmp.OrdU32 s1
  ok (deref_mut_back s2)

/-- [frazil::families::covering]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.covering
  (p : profile.Profile) : Result (Option seed_engine.family.Family) := do
  let b ←
    profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq p.seeds profile.Seeds.All
  if b
  then ok none
  else
    let sets ←
      if p.n = 9#usize
      then
        do
        let s ← lift (Array.to_slice families.PLANE)
        alloc.slice.Slice.to_vec core.clone.CloneU32 s
      else families.orbits
    let s := alloc.vec.Vec.deref sets
    seed_engine.family.Family.covering p.n p.cheaters p.f s

/-- [frazil::profile::{frazil::profile::Profile}::serves]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.serves
  (self : profile.Profile) (signers : Std.U32) : Result Bool := do
  let b ← profile.Profile.fixed self
  if b
  then
    let i ← profile.Profile.all self
    let i1 ← lift (~~~ i)
    let i2 ← lift (signers &&& i1)
    if i2 = 0#u32
    then
      let i3 ← core.num.U32.count_ones signers
      let i4 ← lift (UScalar.cast .Usize i3)
      ok (i4 = self.t)
    else ok false
  else ok false

/-- [frazil::families::for_signers]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.for_signers
  (p : profile.Profile) (signers : Std.U32) :
  Result (Option seed_engine.family.Family)
  := do
  let b ← profile.Profile.serves p signers
  if b
  then seed_engine.family.Family.for_signers p.n p.cheaters p.f signers
  else ok none

/-- [frazil::families::ORBITS]
    Source: 'frazil/src/families.rs' -/
@[global_simps, irreducible]
def _root_.frazil.families.ORBITS : Array Std.U8 32#usize :=
  Array.make 32#usize [
    84#u8, 63#u8, 203#u8, 93#u8, 75#u8, 17#u8, 48#u8, 195#u8, 60#u8, 0#u8,
    47#u8, 120#u8, 21#u8, 170#u8, 225#u8, 228#u8, 35#u8, 138#u8, 225#u8,
    213#u8, 35#u8, 205#u8, 152#u8, 81#u8, 10#u8, 214#u8, 10#u8, 15#u8, 110#u8,
    249#u8, 2#u8, 239#u8
    ]

/-- [frazil::families::LINES]
    Source: 'frazil/src/families.rs' -/
@[global_simps, irreducible]
def _root_.frazil.families.LINES : Array Std.U8 32#usize :=
  Array.make 32#usize [
    112#u8, 44#u8, 26#u8, 221#u8, 37#u8, 217#u8, 68#u8, 70#u8, 5#u8, 120#u8,
    147#u8, 240#u8, 44#u8, 104#u8, 115#u8, 202#u8, 180#u8, 17#u8, 93#u8, 83#u8,
    178#u8, 118#u8, 223#u8, 16#u8, 56#u8, 156#u8, 241#u8, 189#u8, 172#u8,
    87#u8, 140#u8, 137#u8
    ]

/-- [frazil::families::digest]:
    Source: 'frazil/src/families.rs' -/
def _root_.frazil.families.digest (p : profile.Profile) : Result (alloc.vec.Vec Std.U8) := do
  match p.seeds with
  | profile.Seeds.All => ok (alloc.vec.Vec.new Std.U8)
  | profile.Seeds.Covering =>
    match p.n.val with
    | 9 =>
      let s ← lift (Array.to_slice families.LINES)
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
    | _ =>
      let s ← lift (Array.to_slice families.ORBITS)
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
  | profile.Seeds.Signers =>
    match p.n.val with
    | 9 =>
      let s ← lift (Array.to_slice families.LINES)
      alloc.slice.Slice.to_vec core.clone.CloneU8 s
    | _ =>
      let s ← lift (Array.to_slice families.ORBITS)
      alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [frazil::profile::{frazil::profile::Profile}::cell_bits]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.cell_bits (self : profile.Profile) : Result Std.Usize := do
  match self.row with
  | profile.Row.Three => ok 7#usize
  | profile.Row.Two => ok 4#usize
  | profile.Row.Small => ok 5#usize

/-- [frazil::profile::{frazil::profile::Profile}::cells]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.cells (self : profile.Profile) : Result Std.Usize := do
  let i ← profile.Profile.cell_bits self
  1#usize <<< i

/-- [frazil::profile::{frazil::profile::Profile}::row_panel]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.row_panel
  (self : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize) :
  Result Std.U32
  := do
  let b ← profile.Profile.fixed self
  let (self1, among) ←
    if b
    then ok (self, self.signers)
    else do
         let among1 ← profile.Profile.all self
         ok (self, among1)
  let i ← profile.Profile.impl.late self1
  let i1 ← i + 1#usize
  let i2 ← attempt * i1
  let i3 ← turn + i2
  let i4 ← profile.Profile.impl.late self1
  let i5 ← 2#usize * i4
  let i6 ← i5 + 1#usize
  profile.Profile.arc_in among i3 i6

/-- [frazil::profile::{frazil::profile::Profile}::folds]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.folds (self : profile.Profile) : Result Bool := do
  let i ← 3#usize * self.f
  ok (self.n <= i)

/-- [frazil::profile::{frazil::profile::Profile}::spreads]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.spreads (self : profile.Profile) : Result Bool := do
  let b ← profile.Profile.folds self
  if b
  then ok (self.slots > 1#usize)
  else ok false

/-- [frazil::profile::PROFILE_BYTES]
    Source: 'frazil/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil.profile.PROFILE_BYTES : Std.Usize := 5#usize

/-- [frazil::profile::{impl core::clone::Clone for frazil::profile::Profile}::clone]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- [frazil::sealed::{frazil::profile::Profile}::with_guards]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Profile.with_guards
  (self : profile.Profile) (guards : sealed.Guards) :
  Result profile.Profile
  := do
  ok { self with guards }

mutual
/-- [frazil::levers::encode]:
    Source: 'frazil/src/levers.rs' -/
def _root_.frazil.levers.encode (p : profile.Profile) : Result (Array Std.U8 5#usize) := do
  let p1 ← levers.Profile.with_levers p 0#u8
  let out ← profile.Profile.encode p1
  let i ← p.levers <<< 3#i32
  let i1 ← Array.index_usize out 4#usize
  let i2 ← lift (i1 ||| i)
  Array.update out 4#usize i2
partial_fixpoint

/-- [frazil::profile::{frazil::profile::Profile}::encode]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.encode
  (self : profile.Profile) : Result (Array Std.U8 5#usize) := do
  if self.firm
  then
    let i ← lift (UScalar.cast .U8 self.t)
    let i1 ← lift (UScalar.cast .U8 self.n)
    let i2 ← lift (UScalar.cast .U8 self.f)
    ok (Array.make 5#usize [ 4#u8, i, i1, i2, 1#u8 ])
  else
    if self.levers != 0#u8
    then levers.encode self
    else
      let b ← sealed.Profile.sealed self
      if b
      then sealed.encode self
      else
        let b1 ←
          profile.Form.Insts.CoreCmpPartialEqForm.eq self.form
            profile.Form.Three
        let i ← lift (UScalar.cast_fromBool .U8 b1)
        let i1 ← 2#u8 + i
        let i2 ← lift (UScalar.cast_fromBool .U8 self.late)
        let i3 ← 16#u8 * i2
        let form ← i1 + i3
        let i4 ← lift (UScalar.cast .U8 self.t)
        let i5 ← lift (UScalar.cast .U8 self.n)
        let i6 ← lift (UScalar.cast .U8 self.f)
        ok (Array.make 5#usize [ form, i4, i5, i6, 1#u8 ])
partial_fixpoint

/-- [frazil::sealed::encode]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.encode (p : profile.Profile) : Result (Array Std.U8 5#usize) := do
  let p1 ← sealed.Profile.with_guards p sealed.Guards.None
  let out ← profile.Profile.encode p1
  let b ←
    sealed.Guards.Insts.CoreCmpPartialEqGuards.eq p.guards sealed.Guards.All
  let i ← if b
          then ok 32#u8
          else ok 96#u8
  let i1 ← Array.index_usize out 0#usize
  let i2 ← i1 + i
  Array.update out 0#usize i2
partial_fixpoint
end

/-- [frazil::sealed::{frazil::profile::Profile}::quorum]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Profile.quorum
  (self : profile.Profile) (signers : Std.U32) : Result Bool := do
  let i ← profile.Profile.all self
  let i1 ← lift (~~~ i)
  let i2 ← lift (signers &&& i1)
  if i2 = 0#u32
  then
    let i3 ← core.num.U32.count_ones signers
    let i4 ← lift (UScalar.cast .Usize i3)
    ok (i4 = self.t)
  else ok false

/-- [frazil::profile::{frazil::profile::Profile}::row]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.impl.row
  (form : profile.Form) (t : Std.Usize) (n : Std.Usize) (f : Std.Usize) :
  Result (Option profile.Profile)
  := do
  let three ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq form profile.Form.Three
  match t.val with
  | 3 =>
    match n.val with
    | 3 =>
      match f.val with
      | 1 =>
        let a ←
          Array.index_usize (Array.make 3#usize [ 2#usize, 3#usize, 11#usize ])
            0#usize
        let b ←
          Array.index_usize (Array.make 3#usize [ 2#usize, 3#usize, 11#usize ])
            1#usize
        let digits ←
          Array.index_usize (Array.make 3#usize [ 2#usize, 3#usize, 11#usize ])
            2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 3#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392717419247#u64, 362484245176#u64 ]) i
        ok (some
          {
            form,
            t := 3#usize,
            n := 3#usize,
            f := 1#usize,
            slots := 1#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 1#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 4 =>
      match f.val with
      | 1 =>
        let a ←
          Array.index_usize (Array.make 3#usize [ 2#usize, 3#usize, 11#usize ])
            0#usize
        let b ←
          Array.index_usize (Array.make 3#usize [ 2#usize, 3#usize, 11#usize ])
            1#usize
        let digits ←
          Array.index_usize (Array.make 3#usize [ 2#usize, 3#usize, 11#usize ])
            2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 4#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392718184876#u64, 362487260375#u64 ]) i
        ok (some
          {
            form,
            t := 3#usize,
            n := 4#usize,
            f := 1#usize,
            slots := 2#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 1#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | 5 =>
    match n.val with
    | 5 =>
      match f.val with
      | 2 =>
        let a ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 12#usize ])
            0#usize
        let b ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 12#usize ])
            1#usize
        let digits ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 12#usize ])
            2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 5#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392721505934#u64, 362500339346#u64 ]) i
        ok (some
          {
            form,
            t := 5#usize,
            n := 5#usize,
            f := 2#usize,
            slots := 1#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 2#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 7 =>
      match f.val with
      | 2 =>
        let a ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 11#usize ])
            0#usize
        let b ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 11#usize ])
            1#usize
        let digits ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 11#usize ])
            2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 7#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392725564251#u64, 362516321788#u64 ]) i
        ok (some
          {
            form,
            t := 5#usize,
            n := 7#usize,
            f := 2#usize,
            slots := 3#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 2#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 6 =>
      match f.val with
      | 2 =>
        let a ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 11#usize ])
            0#usize
        let b ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 11#usize ])
            1#usize
        let digits ←
          Array.index_usize (Array.make 3#usize [ 3#usize, 5#usize, 11#usize ])
            2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 6#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392723536683#u64, 362508336831#u64 ]) i
        ok (some
          {
            form,
            t := 5#usize,
            n := 6#usize,
            f := 2#usize,
            slots := 2#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 2#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 9 =>
      match f.val with
      | 3 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 6#usize, 7#usize, 11#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 6#usize, 7#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 9#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392721505934#u64, 362500339346#u64 ]) i
        ok (some
          {
            form,
            t := 5#usize,
            n := 9#usize,
            f := 3#usize,
            slots := 3#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.Signers,
            cheaters := 2#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | 7 =>
    match n.val with
    | 10 =>
      match f.val with
      | 3 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 5#usize, 7#usize, 11#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 5#usize, 7#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 10#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392743771059#u64, 362588023734#u64 ]) i
        ok (some
          {
            form,
            t := 7#usize,
            n := 10#usize,
            f := 3#usize,
            slots := 4#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 3#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 9 =>
      match f.val with
      | 3 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 4#usize, 6#usize, 11#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 4#usize, 6#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 9#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392722368356#u64, 362503735734#u64 ]) i
        ok (some
          {
            form,
            t := 7#usize,
            n := 9#usize,
            f := 3#usize,
            slots := 3#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.Covering,
            cheaters := 2#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | 9 =>
    match n.val with
    | 9 =>
      match f.val with
      | 4 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 6#usize, 9#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 7#usize, 9#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 9#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392744544038#u64, 362591067874#u64 ]) i
        ok (some
          {
            form,
            t := 9#usize,
            n := 9#usize,
            f := 4#usize,
            slots := 1#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 4#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 13 =>
      match f.val with
      | 4 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 6#usize, 9#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 7#usize, 9#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 13#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392788874764#u64, 362765650803#u64 ]) i
        ok (some
          {
            form,
            t := 9#usize,
            n := 13#usize,
            f := 4#usize,
            slots := 5#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 4#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | 13 =>
    match n.val with
    | 13 =>
      match f.val with
      | 6 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 10#usize, 13#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 13#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 392830835710#u64, 362930900984#u64 ]) i
        ok (some
          {
            form,
            t := 13#usize,
            n := 13#usize,
            f := 6#usize,
            slots := 1#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 6#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 19 =>
      match f.val with
      | 6 =>
        let a ←
          Array.index_usize
            (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ]) 0#usize
        let b ←
          Array.index_usize
            (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ]) 1#usize
        let digits ←
          Array.index_usize
            (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ]) 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 19#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 393183131647#u64, 197999901908#u64 ]) i
        ok (some
          {
            form,
            t := 13#usize,
            n := 19#usize,
            f := 6#usize,
            slots := 7#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 6#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | 17 =>
    match n.val with
    | 17 =>
      match f.val with
      | 8 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 12#usize, 17#usize, 13#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 13#usize, 17#usize, 13#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 17#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 393157982937#u64, 364219265803#u64 ]) i
        ok (some
          {
            form,
            t := 17#usize,
            n := 17#usize,
            f := 8#usize,
            slots := 1#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 25 =>
      match f.val with
      | 8 =>
        let a ←
          Array.index_usize
            (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ]) 0#usize
        let b ←
          Array.index_usize
            (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ]) 1#usize
        let digits ←
          Array.index_usize
            (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ]) 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 25#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 395684158919#u64, 201248897262#u64 ]) i
        ok (some
          {
            form,
            t := 17#usize,
            n := 25#usize,
            f := 8#usize,
            slots := 9#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | 10 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 15#usize, 17#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 16#usize, 17#usize, 13#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 25#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 393158092882#u64, 197901294963#u64 ]) i
        ok (some
          {
            form,
            t := 17#usize,
            n := 25#usize,
            f := 10#usize,
            slots := 5#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.Signers,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 19 =>
      match f.val with
      | 8 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 12#usize, 18#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            do
            let r ←
              if 19#usize > 17#usize
              then ok profile.Row.Two
              else ok profile.Row.Small
            ok (r, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 393498027456#u64, 197492799590#u64 ]) i
        ok (some
          {
            form,
            t := 17#usize,
            n := 19#usize,
            f := 8#usize,
            slots := 3#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 21 =>
      match f.val with
      | 8 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 12#usize, 19#usize, 12#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            do
            let r ←
              if 21#usize > 17#usize
              then ok profile.Row.Two
              else ok profile.Row.Small
            ok (r, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 394001436783#u64, 198357741062#u64 ]) i
        ok (some
          {
            form,
            t := 17#usize,
            n := 21#usize,
            f := 8#usize,
            slots := 5#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | 23 =>
      match f.val with
      | 8 =>
        let a ←
          Array.index_usize
            (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ]) 0#usize
        let b ←
          Array.index_usize
            (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ]) 1#usize
        let digits ←
          Array.index_usize
            (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ]) 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            if 23#usize > 17#usize
            then ok (profile.Row.Two, 101#u32)
            else ok (profile.Row.Small, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 394713296251#u64, 199580824875#u64 ]) i
        ok (some
          {
            form,
            t := 17#usize,
            n := 23#usize,
            f := 8#usize,
            slots := 7#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | 21 =>
    match n.val with
    | 25 =>
      match f.val with
      | 10 =>
        let first ←
          if three
          then
            ok (Array.make 3#usize [ 12#usize, 17#usize, 12#usize ] : Array
              Std.Usize 3#usize)
          else
            ok (Array.make 3#usize [ 12#usize, 19#usize, 13#usize ] : Array
              Std.Usize 3#usize)
        let a ← Array.index_usize first 0#usize
        let b ← Array.index_usize first 1#usize
        let digits ← Array.index_usize first 2#usize
        let (row, last) ←
          if three
          then ok (profile.Row.Three, 0#u32)
          else
            do
            let r ←
              if 25#usize > 17#usize
              then ok profile.Row.Two
              else ok profile.Row.Small
            ok (r, 151#u32)
        let i ← lift (UScalar.cast_fromBool .Usize (¬ three))
        let i1 ←
          Array.index_usize
            (Array.make 2#usize [ 393280133178#u64, 197118418959#u64 ]) i
        ok (some
          {
            form,
            t := 21#usize,
            n := 25#usize,
            f := 10#usize,
            slots := 5#usize,
            panels := (Array.make 2#usize [ a, b ]),
            digits,
            row,
            last,
            level := i1,
            late := false,
            seeds := profile.Seeds.Covering,
            cheaters := 8#usize,
            signers := 0#u32,
            firm := false,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      | _ => ok none
    | _ => ok none
  | _ => ok none

/-- [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Profile> for frazil::profile::Profile}::eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.last = other.last
  then
    if self.level = other.level
    then
      if self.late = other.late
      then
        if self.firm = other.firm
        then
          if self.levers = other.levers
          then
            let b ←
              profile.Form.Insts.CoreCmpPartialEqForm.eq self.form other.form
            if b
            then
              if self.t = other.t
              then
                if self.n = other.n
                then
                  if self.f = other.f
                  then
                    if self.slots = other.slots
                    then
                      let b1 ←
                        core.array.equality.PartialEqArray.eq
                          core.cmp.PartialEqUsize self.panels other.panels
                      if b1
                      then
                        if self.digits = other.digits
                        then
                          let b2 ←
                            profile.Row.Insts.CoreCmpPartialEqRow.eq 
                              self.row other.row
                          if b2
                          then
                            let b3 ←
                              profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq
                                self.seeds other.seeds
                            if b3
                            then
                              if self.cheaters = other.cheaters
                              then
                                if self.signers = other.signers
                                then
                                  sealed.Guards.Insts.CoreCmpPartialEqGuards.eq
                                    self.guards other.guards
                                else ok false
                              else ok false
                            else ok false
                          else ok false
                        else ok false
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Profile> for frazil::profile::Profile}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- Trait implementation: [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Seeds> for frazil::profile::Seeds}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
impl_def profile.Seeds.Insts.CoreCmpPartialEqSeeds : core.cmp.PartialEq
  profile.Seeds profile.Seeds := {
  eq := profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Seeds.Insts.CoreCmpPartialEqSeeds
}

/-- [frazil::profile::{frazil::profile::Profile}::robust]:
    Source: 'frazil/src/lib.rs' -/
def _root_.frazil.profile.Profile.robust
  (f : Std.Usize) : Result (Option profile.Profile) := do
  let i ← f % 9#usize
  let i1 ← 2#usize * i
  let i2 ← i1 + 1#usize
  let i3 ← f % 9#usize
  let i4 ← 3#usize * i3
  let i5 ← i4 + 1#usize
  let o ← profile.Profile.impl.row profile.Form.Three i2 i5 f
  match o with
  | none =>
    match f.val with
    | 5 =>
      let i6 ← 2#usize * 5#usize
      let t ← i6 + 1#usize
      let i7 ← 3#usize * 5#usize
      let n ← i7 + 1#usize
      let slots ← 5#usize + 1#usize
      if 5#usize = 1#usize
      then
        ok (some
          {
            form := profile.Form.Three,
            t,
            n,
            f := 5#usize,
            slots,
            panels := (Array.make 2#usize [ 7#usize, t ]),
            digits := 11#usize,
            row := profile.Row.Three,
            last := 0#u32,
            level := 392901316350#u64,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 5#usize,
            signers := 0#u32,
            firm := true,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      else
        ok (some
          {
            form := profile.Form.Three,
            t,
            n,
            f := 5#usize,
            slots,
            panels := (Array.make 2#usize [ 7#usize, t ]),
            digits := 12#usize,
            row := profile.Row.Three,
            last := 0#u32,
            level := 392901316350#u64,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 5#usize,
            signers := 0#u32,
            firm := true,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
    | 7 =>
      let i6 ← 2#usize * 7#usize
      let t ← i6 + 1#usize
      let i7 ← 3#usize * 7#usize
      let n ← i7 + 1#usize
      let slots ← 7#usize + 1#usize
      if 7#usize = 1#usize
      then
        ok (some
          {
            form := profile.Form.Three,
            t,
            n,
            f := 7#usize,
            slots,
            panels := (Array.make 2#usize [ 10#usize, t ]),
            digits := 11#usize,
            row := profile.Row.Three,
            last := 0#u32,
            level := 393892486559#u64,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 7#usize,
            signers := 0#u32,
            firm := true,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
      else
        ok (some
          {
            form := profile.Form.Three,
            t,
            n,
            f := 7#usize,
            slots,
            panels := (Array.make 2#usize [ 10#usize, t ]),
            digits := 12#usize,
            row := profile.Row.Three,
            last := 0#u32,
            level := 393892486559#u64,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := 7#usize,
            signers := 0#u32,
            firm := true,
            guards := sealed.Guards.None,
            levers := 0#u8
          })
    | _ => ok none
  | some p =>
    let first ← Array.index_usize p.panels 0#usize
    let i6 ← 2#usize * f
    let t ← i6 + 1#usize
    let i7 ← 3#usize * f
    let n ← i7 + 1#usize
    let slots ← f + 1#usize
    if f = 1#usize
    then
      ok (some
        {
          p
            with
            form := profile.Form.Three,
            t,
            n,
            f,
            slots,
            panels := (Array.make 2#usize [ first, t ]),
            digits := 11#usize,
            row := profile.Row.Three,
            last := 0#u32,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := f,
            signers := 0#u32,
            firm := true,
            guards := sealed.Guards.None,
            levers := 0#u8
        })
    else
      ok (some
        {
          p
            with
            form := profile.Form.Three,
            t,
            n,
            f,
            slots,
            panels := (Array.make 2#usize [ first, t ]),
            digits := 12#usize,
            row := profile.Row.Three,
            last := 0#u32,
            late := false,
            seeds := profile.Seeds.All,
            cheaters := f,
            signers := 0#u32,
            firm := true,
            guards := sealed.Guards.None,
            levers := 0#u8
        })

/-- [frazil::levers::ADDERS]
    Source: 'frazil/src/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.levers.ADDERS : Std.U8 := 4#u8

/-- [frazil::levers::SHARED]
    Source: 'frazil/src/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.levers.SHARED : Std.U8 := 1#u8

mutual
/-- [frazil::levers::valid]:
    Source: 'frazil/src/levers.rs' -/
def _root_.frazil.levers.valid (p : profile.Profile) : Result Bool := do
  let p1 ← levers.Profile.with_levers p 0#u8
  let b ← profile.Profile.valid p1
  if b
  then
    let b1 ←
      profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq p.seeds profile.Seeds.All
    let base : Bool ←
      if b1
      then
        do
        let b2 ← profile.Profile.spreads p
        if b2
        then ok false
        else ok (¬ p.late)
      else ok false
    let base1 : Bool ←
      if base
      then do
           let b2 ← sealed.Profile.sealed p
           ok (¬ b2)
      else ok false
    let fits : Bool ←
      if p.levers < 32#u8
      then
        do
        let b2 ← levers.Profile.pulls p levers.SHARED
        if b2
        then
          if p.f = 1#usize
          then ok true
          else let b3 ← levers.Profile.pulls p levers.ADDERS
               ok (¬ b3)
        else
          let b3 ← levers.Profile.pulls p levers.HALF
          if b3
          then ok false
          else
            if p.f = 1#usize
            then ok true
            else let b4 ← levers.Profile.pulls p levers.ADDERS
                 ok (¬ b4)
      else ok false
    if base1
    then ok fits
    else ok false
  else ok false
partial_fixpoint

/-- [frazil::profile::{frazil::profile::Profile}::valid]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.valid (self : profile.Profile) : Result Bool := do
  if self.firm
  then
    let o ← profile.Profile.robust self.f
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      profile.Profile.Insts.CoreCmpPartialEqProfile o (some self)
  else
    if self.levers != 0#u8
    then levers.valid self
    else
      let b ← sealed.Profile.sealed self
      if b
      then sealed.valid self
      else
        let o ← profile.Profile.impl.row self.form self.t self.n self.f
        let row ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            profile.Profile.Insts.CoreCmpPartialEqProfile o (some
            { self with late := false, signers := 0#u32 })
        if row
        then
          if self.late
          then
            let b1 ←
              core.cmp.PartialEq.ne.trait_default
                profile.Seeds.Insts.CoreCmpPartialEqSeeds self.seeds
                profile.Seeds.All
            if b1
            then ok false
            else
              if self.signers = 0#u32
              then ok true
              else profile.Profile.serves self self.signers
          else
            if self.signers = 0#u32
            then ok true
            else profile.Profile.serves self self.signers
        else ok false
partial_fixpoint

/-- [frazil::sealed::valid]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.valid (p : profile.Profile) : Result Bool := do
  if p.levers != 0#u8
  then ok false
  else
    let p1 ← sealed.Profile.with_guards p sealed.Guards.None
    let b ← profile.Profile.valid p1
    if b
    then
      let (g, named) ←
        match p.guards with
        | sealed.Guards.None => ok (sealed.Guards.None, true)
        | sealed.Guards.All => ok (sealed.Guards.All, true)
        | sealed.Guards.Signers signers =>
          do
          let b1 : Bool ←
            if p.t < p.n
            then
              if signers = 0#u32
              then ok true
              else sealed.Profile.quorum p signers
            else ok false
          ok (p.guards, b1)
      if named
      then
        let b1 ←
          profile.Seeds.Insts.CoreCmpPartialEqSeeds.eq p.seeds
            profile.Seeds.All
        if b1
        then let b2 ← profile.Profile.spreads { p with guards := g }
             ok (¬ b2)
        else ok false
      else ok false
    else ok false
partial_fixpoint
end

/-- [frazil::profile::{frazil::profile::Profile}::with_late_approval]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.with_late_approval
  (self : profile.Profile) (late : Bool) : Result profile.Profile := do
  ok { self with late }

mutual
/-- [frazil::levers::decode]:
    Source: 'frazil/src/levers.rs' -/
def _root_.frazil.levers.decode (b : Slice Std.U8) : Result (Option profile.Profile) := do
  let i ← Slice.index_usize b 0#usize
  let i1 ← Slice.index_usize b 1#usize
  let i2 ← Slice.index_usize b 2#usize
  let i3 ← Slice.index_usize b 3#usize
  let i4 ← Slice.index_usize b 4#usize
  let i5 ← lift (i4 &&& 7#u8)
  let s ← lift (Array.to_slice (Array.make 5#usize [ i, i1, i2, i3, i5 ]))
  let o ← profile.Profile.decode s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i6 ← Slice.index_usize b 4#usize
    let i7 ← i6 >>> 3#i32
    let p ← levers.Profile.with_levers val i7
    let b1 ← profile.Profile.valid p
    if b1
    then ok (some p)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      profile.Profile residual
partial_fixpoint

/-- [frazil::profile::{frazil::profile::Profile}::decode]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.decode
  (b : Slice Std.U8) : Result (Option profile.Profile) := do
  let i := Slice.len b
  if i = profile.PROFILE_BYTES
  then
    let i1 ← Slice.index_usize b 4#usize
    if i1 >= 8#u8
    then levers.decode b
    else
      let i2 := Slice.len b
      if i2 = profile.PROFILE_BYTES
      then
        let i3 ← Slice.index_usize b 0#usize
        if i3 >= 32#u8
        then sealed.decode b
        else
          let i4 := Slice.len b
          if i4 = profile.PROFILE_BYTES
          then
            let i5 ← Slice.index_usize b 0#usize
            if i5 = 4#u8
            then
              let i6 ← Slice.index_usize b 3#usize
              let i7 ← lift (UScalar.cast .Usize i6)
              let o ← profile.Profile.robust i7
              let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let a ← profile.Profile.encode val
                let b1 ←
                  Array.Insts.CoreCmpPartialEqShared0Slice.eq
                    core.cmp.PartialEqU8 a b
                if b1
                then ok (some val)
                else ok none
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  profile.Profile residual
            else
              let i6 := Slice.len b
              if i6 != profile.PROFILE_BYTES
              then ok none
              else
                let i7 ← Slice.index_usize b 0#usize
                let i8 ← lift (~~~ 17#u8)
                let i9 ← lift (i7 &&& i8)
                if i9 != 2#u8
                then ok none
                else
                  let i10 ← Slice.index_usize b 4#usize
                  if i10 != 1#u8
                  then ok none
                  else
                    let i11 ← Slice.index_usize b 0#usize
                    let i12 ← lift (i11 &&& 1#u8)
                    let form ←
                      if i12 = 1#u8
                      then ok profile.Form.Three
                      else ok profile.Form.Two
                    let i13 ← Slice.index_usize b 1#usize
                    let i14 ← lift (UScalar.cast .Usize i13)
                    let i15 ← Slice.index_usize b 2#usize
                    let i16 ← lift (UScalar.cast .Usize i15)
                    let i17 ← Slice.index_usize b 3#usize
                    let i18 ← lift (UScalar.cast .Usize i17)
                    let o ← profile.Profile.impl.row form i14 i16 i18
                    let cf ←
                      core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                    match cf with
                    | core.ops.control_flow.ControlFlow.Continue val =>
                      let i19 ← Slice.index_usize b 0#usize
                      let out ←
                        profile.Profile.with_late_approval val (i19 >= 16#u8)
                      let b1 ← profile.Profile.valid out
                      if b1
                      then ok (some out)
                      else ok none
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                        profile.Profile residual
          else
            let i5 := Slice.len b
            if i5 != profile.PROFILE_BYTES
            then ok none
            else
              let i6 ← Slice.index_usize b 0#usize
              let i7 ← lift (~~~ 17#u8)
              let i8 ← lift (i6 &&& i7)
              if i8 != 2#u8
              then ok none
              else
                let i9 ← Slice.index_usize b 4#usize
                if i9 != 1#u8
                then ok none
                else
                  let i10 ← Slice.index_usize b 0#usize
                  let i11 ← lift (i10 &&& 1#u8)
                  let form ←
                    if i11 = 1#u8
                    then ok profile.Form.Three
                    else ok profile.Form.Two
                  let i12 ← Slice.index_usize b 1#usize
                  let i13 ← lift (UScalar.cast .Usize i12)
                  let i14 ← Slice.index_usize b 2#usize
                  let i15 ← lift (UScalar.cast .Usize i14)
                  let i16 ← Slice.index_usize b 3#usize
                  let i17 ← lift (UScalar.cast .Usize i16)
                  let o ← profile.Profile.impl.row form i13 i15 i17
                  let cf ←
                    core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let i18 ← Slice.index_usize b 0#usize
                    let out ←
                      profile.Profile.with_late_approval val (i18 >= 16#u8)
                    let b1 ← profile.Profile.valid out
                    if b1
                    then ok (some out)
                    else ok none
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                      profile.Profile residual
      else
        let i3 := Slice.len b
        if i3 = profile.PROFILE_BYTES
        then
          let i4 ← Slice.index_usize b 0#usize
          if i4 = 4#u8
          then
            let i5 ← Slice.index_usize b 3#usize
            let i6 ← lift (UScalar.cast .Usize i5)
            let o ← profile.Profile.robust i6
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let a ← profile.Profile.encode val
              let b1 ←
                Array.Insts.CoreCmpPartialEqShared0Slice.eq
                  core.cmp.PartialEqU8 a b
              if b1
              then ok (some val)
              else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                profile.Profile residual
          else
            let i5 := Slice.len b
            if i5 != profile.PROFILE_BYTES
            then ok none
            else
              let i6 ← Slice.index_usize b 0#usize
              let i7 ← lift (~~~ 17#u8)
              let i8 ← lift (i6 &&& i7)
              if i8 != 2#u8
              then ok none
              else
                let i9 ← Slice.index_usize b 4#usize
                if i9 != 1#u8
                then ok none
                else
                  let i10 ← Slice.index_usize b 0#usize
                  let i11 ← lift (i10 &&& 1#u8)
                  let form ←
                    if i11 = 1#u8
                    then ok profile.Form.Three
                    else ok profile.Form.Two
                  let i12 ← Slice.index_usize b 1#usize
                  let i13 ← lift (UScalar.cast .Usize i12)
                  let i14 ← Slice.index_usize b 2#usize
                  let i15 ← lift (UScalar.cast .Usize i14)
                  let i16 ← Slice.index_usize b 3#usize
                  let i17 ← lift (UScalar.cast .Usize i16)
                  let o ← profile.Profile.impl.row form i13 i15 i17
                  let cf ←
                    core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let i18 ← Slice.index_usize b 0#usize
                    let out ←
                      profile.Profile.with_late_approval val (i18 >= 16#u8)
                    let b1 ← profile.Profile.valid out
                    if b1
                    then ok (some out)
                    else ok none
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                      profile.Profile residual
        else
          let i4 := Slice.len b
          if i4 != profile.PROFILE_BYTES
          then ok none
          else
            let i5 ← Slice.index_usize b 0#usize
            let i6 ← lift (~~~ 17#u8)
            let i7 ← lift (i5 &&& i6)
            if i7 != 2#u8
            then ok none
            else
              let i8 ← Slice.index_usize b 4#usize
              if i8 != 1#u8
              then ok none
              else
                let i9 ← Slice.index_usize b 0#usize
                let i10 ← lift (i9 &&& 1#u8)
                let form ←
                  if i10 = 1#u8
                  then ok profile.Form.Three
                  else ok profile.Form.Two
                let i11 ← Slice.index_usize b 1#usize
                let i12 ← lift (UScalar.cast .Usize i11)
                let i13 ← Slice.index_usize b 2#usize
                let i14 ← lift (UScalar.cast .Usize i13)
                let i15 ← Slice.index_usize b 3#usize
                let i16 ← lift (UScalar.cast .Usize i15)
                let o ← profile.Profile.impl.row form i12 i14 i16
                let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let i17 ← Slice.index_usize b 0#usize
                  let out ←
                    profile.Profile.with_late_approval val (i17 >= 16#u8)
                  let b1 ← profile.Profile.valid out
                  if b1
                  then ok (some out)
                  else ok none
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    profile.Profile residual
  else
    let i1 := Slice.len b
    if i1 = profile.PROFILE_BYTES
    then
      let i2 ← Slice.index_usize b 0#usize
      if i2 >= 32#u8
      then sealed.decode b
      else
        let i3 := Slice.len b
        if i3 = profile.PROFILE_BYTES
        then
          let i4 ← Slice.index_usize b 0#usize
          if i4 = 4#u8
          then
            let i5 ← Slice.index_usize b 3#usize
            let i6 ← lift (UScalar.cast .Usize i5)
            let o ← profile.Profile.robust i6
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let a ← profile.Profile.encode val
              let b1 ←
                Array.Insts.CoreCmpPartialEqShared0Slice.eq
                  core.cmp.PartialEqU8 a b
              if b1
              then ok (some val)
              else ok none
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                profile.Profile residual
          else
            let i5 := Slice.len b
            if i5 != profile.PROFILE_BYTES
            then ok none
            else
              let i6 ← Slice.index_usize b 0#usize
              let i7 ← lift (~~~ 17#u8)
              let i8 ← lift (i6 &&& i7)
              if i8 != 2#u8
              then ok none
              else
                let i9 ← Slice.index_usize b 4#usize
                if i9 != 1#u8
                then ok none
                else
                  let i10 ← Slice.index_usize b 0#usize
                  let i11 ← lift (i10 &&& 1#u8)
                  let form ←
                    if i11 = 1#u8
                    then ok profile.Form.Three
                    else ok profile.Form.Two
                  let i12 ← Slice.index_usize b 1#usize
                  let i13 ← lift (UScalar.cast .Usize i12)
                  let i14 ← Slice.index_usize b 2#usize
                  let i15 ← lift (UScalar.cast .Usize i14)
                  let i16 ← Slice.index_usize b 3#usize
                  let i17 ← lift (UScalar.cast .Usize i16)
                  let o ← profile.Profile.impl.row form i13 i15 i17
                  let cf ←
                    core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let i18 ← Slice.index_usize b 0#usize
                    let out ←
                      profile.Profile.with_late_approval val (i18 >= 16#u8)
                    let b1 ← profile.Profile.valid out
                    if b1
                    then ok (some out)
                    else ok none
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                      profile.Profile residual
        else
          let i4 := Slice.len b
          if i4 != profile.PROFILE_BYTES
          then ok none
          else
            let i5 ← Slice.index_usize b 0#usize
            let i6 ← lift (~~~ 17#u8)
            let i7 ← lift (i5 &&& i6)
            if i7 != 2#u8
            then ok none
            else
              let i8 ← Slice.index_usize b 4#usize
              if i8 != 1#u8
              then ok none
              else
                let i9 ← Slice.index_usize b 0#usize
                let i10 ← lift (i9 &&& 1#u8)
                let form ←
                  if i10 = 1#u8
                  then ok profile.Form.Three
                  else ok profile.Form.Two
                let i11 ← Slice.index_usize b 1#usize
                let i12 ← lift (UScalar.cast .Usize i11)
                let i13 ← Slice.index_usize b 2#usize
                let i14 ← lift (UScalar.cast .Usize i13)
                let i15 ← Slice.index_usize b 3#usize
                let i16 ← lift (UScalar.cast .Usize i15)
                let o ← profile.Profile.impl.row form i12 i14 i16
                let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let i17 ← Slice.index_usize b 0#usize
                  let out ←
                    profile.Profile.with_late_approval val (i17 >= 16#u8)
                  let b1 ← profile.Profile.valid out
                  if b1
                  then ok (some out)
                  else ok none
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    profile.Profile residual
    else
      let i2 := Slice.len b
      if i2 = profile.PROFILE_BYTES
      then
        let i3 ← Slice.index_usize b 0#usize
        if i3 = 4#u8
        then
          let i4 ← Slice.index_usize b 3#usize
          let i5 ← lift (UScalar.cast .Usize i4)
          let o ← profile.Profile.robust i5
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let a ← profile.Profile.encode val
            let b1 ←
              Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8
                a b
            if b1
            then ok (some val)
            else ok none
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              profile.Profile residual
        else
          let i4 := Slice.len b
          if i4 != profile.PROFILE_BYTES
          then ok none
          else
            let i5 ← Slice.index_usize b 0#usize
            let i6 ← lift (~~~ 17#u8)
            let i7 ← lift (i5 &&& i6)
            if i7 != 2#u8
            then ok none
            else
              let i8 ← Slice.index_usize b 4#usize
              if i8 != 1#u8
              then ok none
              else
                let i9 ← Slice.index_usize b 0#usize
                let i10 ← lift (i9 &&& 1#u8)
                let form ←
                  if i10 = 1#u8
                  then ok profile.Form.Three
                  else ok profile.Form.Two
                let i11 ← Slice.index_usize b 1#usize
                let i12 ← lift (UScalar.cast .Usize i11)
                let i13 ← Slice.index_usize b 2#usize
                let i14 ← lift (UScalar.cast .Usize i13)
                let i15 ← Slice.index_usize b 3#usize
                let i16 ← lift (UScalar.cast .Usize i15)
                let o ← profile.Profile.impl.row form i12 i14 i16
                let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let i17 ← Slice.index_usize b 0#usize
                  let out ←
                    profile.Profile.with_late_approval val (i17 >= 16#u8)
                  let b1 ← profile.Profile.valid out
                  if b1
                  then ok (some out)
                  else ok none
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    profile.Profile residual
      else
        let i3 := Slice.len b
        if i3 != profile.PROFILE_BYTES
        then ok none
        else
          let i4 ← Slice.index_usize b 0#usize
          let i5 ← lift (~~~ 17#u8)
          let i6 ← lift (i4 &&& i5)
          if i6 != 2#u8
          then ok none
          else
            let i7 ← Slice.index_usize b 4#usize
            if i7 != 1#u8
            then ok none
            else
              let i8 ← Slice.index_usize b 0#usize
              let i9 ← lift (i8 &&& 1#u8)
              let form ←
                if i9 = 1#u8
                then ok profile.Form.Three
                else ok profile.Form.Two
              let i10 ← Slice.index_usize b 1#usize
              let i11 ← lift (UScalar.cast .Usize i10)
              let i12 ← Slice.index_usize b 2#usize
              let i13 ← lift (UScalar.cast .Usize i12)
              let i14 ← Slice.index_usize b 3#usize
              let i15 ← lift (UScalar.cast .Usize i14)
              let o ← profile.Profile.impl.row form i11 i13 i15
              let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let i16 ← Slice.index_usize b 0#usize
                let out ← profile.Profile.with_late_approval val (i16 >= 16#u8)
                let b1 ← profile.Profile.valid out
                if b1
                then ok (some out)
                else ok none
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  profile.Profile residual
partial_fixpoint

/-- [frazil::sealed::decode]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.decode (b : Slice Std.U8) : Result (Option profile.Profile) := do
  let i ← Slice.index_usize b 0#usize
  let guards ←
    if i < 64#u8
    then ok sealed.Guards.All
    else ok (sealed.Guards.Signers 0#u32)
  let i1 ← Slice.index_usize b 0#usize
  let i2 ← lift (i1 &&& 31#u8)
  let i3 ← Slice.index_usize b 1#usize
  let i4 ← Slice.index_usize b 2#usize
  let i5 ← Slice.index_usize b 3#usize
  let i6 ← Slice.index_usize b 4#usize
  let s ← lift (Array.to_slice (Array.make 5#usize [ i2, i3, i4, i5, i6 ]))
  let o ← profile.Profile.decode s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← sealed.Profile.with_guards val guards
    let b1 ← profile.Profile.valid p
    if b1
    then
      let a ← profile.Profile.encode p
      let b2 ←
        Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8 a b
      if b2
      then ok (some p)
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      profile.Profile residual
partial_fixpoint
end

/-- [frazil::profile::{frazil::profile::Profile}::held]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.held (self : profile.Profile) : Result Std.Usize := do
  let b ← profile.Profile.folds self
  if b
  then ok profile.CIRCLE
  else profile.Profile.ring self 0#usize

/-- [frazil::profile::{frazil::profile::Profile}::stored_lanes]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.stored_lanes
  (self : profile.Profile) : Result Std.Usize := do
  let b ← profile.Profile.fixed self
  if b
  then ok 1#usize
  else profile.Profile.lanes self

/-- [frazil::profile::BOTH]
    Source: 'frazil/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil.profile.BOTH : Std.Usize := 2816#usize

/-- [frazil::profile::{frazil::profile::Profile}::fits]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.fits
  (self : profile.Profile) (terms : seed_engine.keys.Terms) : Result Bool := do
  let b ←
    seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq terms.long
      seed_engine.keys.Long.Aes
  let b1 ←
    seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq terms.long
      seed_engine.keys.Long.Keccak
  if b || b1
  then
    if terms.n = self.n
    then if terms.f = self.f
         then ok (terms.slots = self.slots)
         else ok false
    else ok false
  else ok false

/-- [frazil::profile::{frazil::profile::Profile}::fits_keys]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.fits_keys
  (self : profile.Profile) (keys : seed_engine.keys.Keys) : Result Bool := do
  let family ← seed_engine.keys.Keys.family keys
  let want ← families.digest self
  let b ← profile.Profile.fits self keys.terms
  if b
  then
    let i := Slice.len family
    let i1 := alloc.vec.Vec.len want
    let i2 ← 2#usize * i1
    if i = i2
    then
      let i3 := alloc.vec.Vec.len want
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) family
          { «end» := i3 }
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          want ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    else ok false
  else ok false

/-- [frazil::levers::INDEX]
    Source: 'frazil/src/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.levers.INDEX : Std.U8 := 16#u8

/-- [frazil::levers::DRAWS]
    Source: 'frazil/src/levers.rs' -/
@[global_simps, irreducible]
def _root_.frazil.levers.DRAWS : Std.U8 := levers.SHARED ||| levers.ADDERS

/-- [frazil::levers::{frazil::profile::Profile}::with_all_levers]:
    Source: 'frazil/src/levers.rs' -/
def _root_.frazil.levers.Profile.with_all_levers
  (self : profile.Profile) : Result profile.Profile := do
  let i ← lift (levers.SHARED ||| levers.HALF)
  let i1 ← lift (i ||| levers.CUT)
  let i2 ← lift (i1 ||| levers.INDEX)
  let i3 ← if self.f = 1#usize
           then ok levers.ADDERS
           else ok 0#u8
  let i4 ← lift (i2 ||| i3)
  levers.Profile.with_levers self i4

/-- Trait implementation: [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Form> for frazil::profile::Form}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
impl_def profile.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  profile.Form profile.Form := {
  eq := profile.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Form.Insts.CoreCmpPartialEqForm
}

/-- [frazil::profile::{frazil::profile::Profile}::first_cell]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.first_cell
  (self : profile.Profile) (d : Std.U64) : Result Std.Usize := do
  let i ← seed_engine.large.P
  let p ← lift (UScalar.cast .U128 i)
  let i1 ← profile.Profile.cells self
  let g ← lift (UScalar.cast .U128 i1)
  let i2 ← lift (UScalar.cast .U128 d)
  let i3 ← i2 <<< 40#i32
  let i4 ← lift (UScalar.cast .U128 self.level)
  let i5 ← i4 * p
  let i6 ← i3 + i5
  let i7 ← g * i6
  let i8 ← p <<< 40#i32
  let i9 ← core.num.U128.div_ceil i7 i8
  let i10 ← i9 % g
  ok (UScalar.cast .Usize i10)

/-- [frazil::profile::MOST_POSITIONS]
    Source: 'frazil/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil.profile.MOST_POSITIONS : Std.Usize := 16#usize

/-- [frazil::profile::{impl core::clone::Clone for frazil::profile::Form}::clone]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Form.Insts.CoreCloneClone.clone
  (self : profile.Form) : Result profile.Form := do
  ok self

/-- Trait implementation: [frazil::profile::{impl core::clone::Clone for frazil::profile::Form}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Form.Insts.CoreCloneClone : core.clone.Clone profile.Form := {
  clone := profile.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::Copy for frazil::profile::Form}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Form.Insts.CoreMarkerCopy : core.marker.Copy profile.Form := {
  cloneInst := profile.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::StructuralPartialEq for frazil::profile::Form}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Form := {
}

/-- [frazil::profile::{impl core::cmp::Eq for frazil::profile::Form}::assert_fields_are_eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::profile::{impl core::cmp::Eq for frazil::profile::Form}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Form.Insts.CoreCmpEq : core.cmp.Eq profile.Form := {
  partialEqInst := profile.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := profile.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::profile::{impl core::clone::Clone for frazil::profile::Row}::clone]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Row.Insts.CoreCloneClone.clone
  (self : profile.Row) : Result profile.Row := do
  ok self

/-- Trait implementation: [frazil::profile::{impl core::clone::Clone for frazil::profile::Row}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Row.Insts.CoreCloneClone : core.clone.Clone profile.Row := {
  clone := profile.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::Copy for frazil::profile::Row}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Row.Insts.CoreMarkerCopy : core.marker.Copy profile.Row := {
  cloneInst := profile.Row.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::StructuralPartialEq for frazil::profile::Row}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Row.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Row := {
}

/-- Trait implementation: [frazil::profile::{impl core::cmp::PartialEq<frazil::profile::Row> for frazil::profile::Row}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
impl_def profile.Row.Insts.CoreCmpPartialEqRow : core.cmp.PartialEq profile.Row
  profile.Row := {
  eq := profile.Row.Insts.CoreCmpPartialEqRow.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Row.Insts.CoreCmpPartialEqRow
}

/-- [frazil::profile::{impl core::cmp::Eq for frazil::profile::Row}::assert_fields_are_eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Row.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Row) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::profile::{impl core::cmp::Eq for frazil::profile::Row}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Row.Insts.CoreCmpEq : core.cmp.Eq profile.Row := {
  partialEqInst := profile.Row.Insts.CoreCmpPartialEqRow
  assert_fields_are_eq := profile.Row.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::profile::{impl core::clone::Clone for frazil::profile::Seeds}::clone]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Seeds.Insts.CoreCloneClone.clone
  (self : profile.Seeds) : Result profile.Seeds := do
  ok self

/-- Trait implementation: [frazil::profile::{impl core::clone::Clone for frazil::profile::Seeds}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Seeds.Insts.CoreCloneClone : core.clone.Clone profile.Seeds := {
  clone := profile.Seeds.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::Copy for frazil::profile::Seeds}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Seeds.Insts.CoreMarkerCopy : core.marker.Copy profile.Seeds := {
  cloneInst := profile.Seeds.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::StructuralPartialEq for frazil::profile::Seeds}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Seeds.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Seeds := {
}

/-- [frazil::profile::{impl core::cmp::Eq for frazil::profile::Seeds}::assert_fields_are_eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Seeds.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Seeds) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::profile::{impl core::cmp::Eq for frazil::profile::Seeds}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Seeds.Insts.CoreCmpEq : core.cmp.Eq profile.Seeds := {
  partialEqInst := profile.Seeds.Insts.CoreCmpPartialEqSeeds
  assert_fields_are_eq := profile.Seeds.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [frazil::profile::{impl core::clone::Clone for frazil::profile::Profile}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::Copy for frazil::profile::Profile}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::profile::{impl core::marker::StructuralPartialEq for frazil::profile::Profile}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- [frazil::profile::{impl core::cmp::Eq for frazil::profile::Profile}::assert_fields_are_eq]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::profile::{impl core::cmp::Eq for frazil::profile::Profile}]
    Source: 'frazil/src/profile.rs' -/
@[reducible]
def _root_.frazil.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::profile::{frazil::profile::Profile}::second_senders]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.second_senders
  (self : profile.Profile) : Result Std.Usize := do
  let b ← profile.Profile.fixed self
  let i ← if b
          then seed_engine.family.wide self.n self.f
          else ok self.f
  1#usize + i

/-- [frazil::profile::{frazil::profile::Profile}::factor]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.factor (self : profile.Profile) : Result Std.U64 := do
  let i ← profile.Profile.scale self 0#usize
  let i1 ← 2#u64 * i
  60392640#u64 / i1

/-- [frazil::profile::{frazil::profile::Profile}::ahead]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.ahead (self : profile.Profile) : Result Std.Usize := do
  let b ← profile.Row.Insts.CoreCmpPartialEqRow.eq self.row profile.Row.Three
  if b
  then ok 4#usize
  else ok 1#usize

/-- [frazil::sealed::{impl core::clone::Clone for frazil::sealed::Guards}::clone]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Guards.Insts.CoreCloneClone.clone
  (self : sealed.Guards) : Result sealed.Guards := do
  ok self

/-- Trait implementation: [frazil::sealed::{impl core::clone::Clone for frazil::sealed::Guards}]
    Source: 'frazil/src/sealed.rs' -/
@[reducible]
def _root_.frazil.sealed.Guards.Insts.CoreCloneClone : core.clone.Clone sealed.Guards := {
  clone := sealed.Guards.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::sealed::{impl core::marker::Copy for frazil::sealed::Guards}]
    Source: 'frazil/src/sealed.rs' -/
@[reducible]
def _root_.frazil.sealed.Guards.Insts.CoreMarkerCopy : core.marker.Copy sealed.Guards := {
  cloneInst := sealed.Guards.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::sealed::{impl core::marker::StructuralPartialEq for frazil::sealed::Guards}]
    Source: 'frazil/src/sealed.rs' -/
@[reducible]
def _root_.frazil.sealed.Guards.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sealed.Guards := {
}

/-- [frazil::sealed::{impl core::cmp::Eq for frazil::sealed::Guards}::assert_fields_are_eq]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Guards.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sealed.Guards) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::sealed::{impl core::cmp::Eq for frazil::sealed::Guards}]
    Source: 'frazil/src/sealed.rs' -/
@[reducible]
def _root_.frazil.sealed.Guards.Insts.CoreCmpEq : core.cmp.Eq sealed.Guards := {
  partialEqInst := sealed.Guards.Insts.CoreCmpPartialEqGuards
  assert_fields_are_eq := sealed.Guards.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::sealed::{frazil::profile::Profile}::named]:
    Source: 'frazil/src/sealed.rs' -/
def _root_.frazil.sealed.Profile.named (self : profile.Profile) : Result Std.U32 := do
  match self.guards with
  | sealed.Guards.None => ok 0#u32
  | sealed.Guards.All => ok 0#u32
  | sealed.Guards.Signers signers => ok signers

end frazil
