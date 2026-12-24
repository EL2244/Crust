-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::profile::{frazil_large::profile::Profile}::sends]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.sends
  (self : profile.Profile) (part : Std.Usize) (first : Std.Usize)
  (j : Std.Usize) :
  Result Bool
  := do
  let i ← j + self.terms.n
  let i1 ← first % self.terms.n
  let i2 ← i - i1
  let i3 ← i2 % self.terms.n
  let i4 ← Array.index_usize self.panels part
  ok (i3 < i4)

/-- [frazil_large::profile::PLACES]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.profile.PLACES : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 1280#usize, 1536#usize ]

/-- [frazil_large::profile::{frazil_large::profile::Profile}::piece]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.piece
  (self : profile.Profile) (part : Std.Usize) (k : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← Array.index_usize profile.PLACES part
  let i1 ← i * k
  let i2 ← i1 / self.terms.n
  let i3 ← Array.index_usize profile.PLACES part
  let i4 ← k + 1#usize
  let i5 ← i3 * i4
  let i6 ← i5 / self.terms.n
  ok (i2, i6)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::turns]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.turns (self : profile.Profile) : Result Std.Usize := do
  let i ← core.num.Usize.ilog2 self.terms.slots
  1#usize <<< i

/-- [frazil_large::profile::{frazil_large::profile::Profile}::values]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.values (self : profile.Profile) : Result Std.Usize := do
  4#usize * self.terms.slots

/-- [frazil_large::profile::SCALES]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.profile.SCALES : Array Std.U64 2#usize :=
  Array.make 2#usize [ 516#u64, 43#u64 ]

/-- [frazil_large::profile::BOTH]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.BOTH : Std.Usize := 2816#usize

/-- [frazil_large::profile::{frazil_large::profile::Profile}::bundles]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.bundles (self : profile.Profile) : Result Std.Usize := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← profile.Profile.turns self
  i / i1

/-- [frazil_large::profile::{frazil_large::profile::Profile}::rank]: loop body 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil_large.profile.Profile.rank_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (number : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i4 =>
    let b := core.option.Option.is_none out
    if b
    then
      let i5 ←
        large_engine.points.Terms.number
          { n := i, f := i1, slots := i2, base := i3, numbers := a } i4
      if i5 = number
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::profile::{frazil_large::profile::Profile}::rank]: loop 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop]
def _root_.frazil_large.profile.Profile.rank_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (number : Std.Usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.rank_loop.body i i1 i2 i3 a number
      iter1 out1)
    (iter, out)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::rank]:
    Source: 'frazil-large/src/profile.rs' -/
@[reducible]
def _root_.frazil_large.profile.Profile.rank
  (self : profile.Profile) (number : Std.Usize) :
  Result (Option Std.Usize)
  := do
  profile.Profile.rank_loop { start := 0#usize, «end» := self.terms.n }
    self.terms.n self.terms.f self.terms.slots self.terms.base
    self.terms.numbers number none

/-- [frazil_large::profile::{frazil_large::profile::Profile}::row]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.row
  (t : Std.Usize) (n : Std.Usize) (f : Std.Usize) :
  Result (Option profile.Profile)
  := do
  match t.val with
  | 5 =>
    match n.val with
    | 7 =>
      match f.val with
      | 2 =>
        let t1 ← large_engine.points.Terms.most 7#usize 2#usize
        ok (some
          {
            t := 5#usize,
            terms := t1,
            panels := (Array.make 2#usize [ 4#usize, 5#usize ]),
            digits := 12#usize,
            chain := false,
            groups := false,
            absent := false,
            few := false
          })
      | _ => ok none
    | _ => ok none
  | 9 =>
    match n.val with
    | 13 =>
      match f.val with
      | 4 =>
        let t1 ← large_engine.points.Terms.most 13#usize 4#usize
        ok (some
          {
            t := 9#usize,
            terms := t1,
            panels := (Array.make 2#usize [ 7#usize, 9#usize ]),
            digits := 12#usize,
            chain := false,
            groups := false,
            absent := false,
            few := false
          })
      | _ => ok none
    | _ => ok none
  | 17 =>
    match n.val with
    | 25 =>
      match f.val with
      | 8 =>
        let t1 ← large_engine.points.Terms.most 25#usize 8#usize
        ok (some
          {
            t := 17#usize,
            terms := t1,
            panels := (Array.make 2#usize [ 13#usize, 19#usize ]),
            digits := 12#usize,
            chain := false,
            groups := false,
            absent := false,
            few := false
          })
      | _ => ok none
    | _ => ok none
  | 34 =>
    match n.val with
    | 50 =>
      match f.val with
      | 16 =>
        let t1 ← large_engine.points.Terms.most 50#usize 16#usize
        ok (some
          {
            t := 34#usize,
            terms := t1,
            panels := (Array.make 2#usize [ 25#usize, 36#usize ]),
            digits := 13#usize,
            chain := false,
            groups := false,
            absent := false,
            few := false
          })
      | _ => ok none
    | _ => ok none
  | 67 =>
    match n.val with
    | 100 =>
      match f.val with
      | 33 =>
        let t1 ← large_engine.points.Terms.most 100#usize 33#usize
        ok (some
          {
            t := 67#usize,
            terms := t1,
            panels := (Array.make 2#usize [ 50#usize, 68#usize ]),
            digits := 13#usize,
            chain := false,
            groups := false,
            absent := false,
            few := false
          })
      | _ => ok none
    | _ => ok none
  | _ => ok none

/-- [frazil_large::profile::{frazil_large::profile::Profile}::few]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.impl.few
  (t : Std.Usize) (n : Std.Usize) (f : Std.Usize) :
  Result (Option profile.Profile)
  := do
  let i ← 2#usize * f
  let i1 ← i + 1#usize
  let i2 ← lift (UScalar.cast_fromBool .Usize (n = 50#usize))
  let i3 ← i1 + i2
  let o ← profile.Profile.row i3 n f
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if t > f
    then
      if t <= n
      then ok (some { val with t, absent := true, few := true })
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      profile.Profile residual

/-- [frazil_large::profile::{impl core::cmp::PartialEq<frazil_large::profile::Profile> for frazil_large::profile::Profile}::eq]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.chain = other.chain
  then
    if self.groups = other.groups
    then
      if self.absent = other.absent
      then
        if self.few = other.few
        then
          if self.t = other.t
          then
            let b ←
              large_engine.points.Terms.Insts.CoreCmpPartialEqTerms.eq
                self.terms other.terms
            if b
            then
              let b1 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
                  self.panels other.panels
              if b1
              then ok (self.digits = other.digits)
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_large::profile::{impl core::cmp::PartialEq<frazil_large::profile::Profile> for frazil_large::profile::Profile}]
    Source: 'frazil-large/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- [frazil_large::profile::{frazil_large::profile::Profile}::valid]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.valid (self : profile.Profile) : Result Bool := do
  if self.few
  then
    let o ← profile.Profile.impl.few self.t self.terms.n self.terms.f
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      profile.Profile.Insts.CoreCmpPartialEqProfile o (some
      { self with chain := false, groups := false })
  else
    let o ← profile.Profile.row self.t self.terms.n self.terms.f
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      profile.Profile.Insts.CoreCmpPartialEqProfile o (some
      { self with chain := false, groups := false, absent := false })

/-- [frazil_large::profile::{frazil_large::profile::Profile}::encode]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.encode
  (self : profile.Profile) : Result (Array Std.U8 5#usize) := do
  let i ← lift (UScalar.cast_fromBool .U8 self.chain)
  let i1 ← lift (UScalar.cast_fromBool .U8 self.groups)
  let i2 ← 2#u8 * i1
  let i3 ← i + i2
  let i4 ← lift (UScalar.cast_fromBool .U8 self.absent)
  let i5 ← 4#u8 * i4
  let i6 ← i3 + i5
  let i7 ← lift (UScalar.cast_fromBool .U8 self.few)
  let i8 ← 8#u8 * i7
  let form ← i6 + i8
  let i9 ← lift (UScalar.cast .U8 self.t)
  let i10 ← lift (UScalar.cast .U8 self.terms.n)
  let i11 ← lift (UScalar.cast .U8 self.terms.f)
  ok (Array.make 5#usize [ i9, i10, i11, form, 1#u8 ])

/-- [frazil_large::profile::GAMMA]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.GAMMA : Std.Usize := 128#usize

/-- [frazil_large::profile::PROFILE_BYTES]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.PROFILE_BYTES : Std.Usize := 5#usize

/-- [frazil_large::profile::{frazil_large::profile::Profile}::fits]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.fits
  (self : profile.Profile) (keys : large_engine.keys.Keys) : Result Bool := do
  let t ← large_engine.keys.Keys.impl.terms keys
  let b ← large_engine.points.Terms.Insts.CoreCmpPartialEqTerms.eq t self.terms
  if b
  then let b1 ← large_engine.keys.Keys.has_groups keys
       ok (b1 = self.groups)
  else ok false

/-- [frazil_large::profile::{frazil_large::profile::Profile}::decode]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.decode
  (b : Slice Std.U8) : Result (Option profile.Profile) := do
  let i := Slice.len b
  if i != profile.PROFILE_BYTES
  then ok none
  else
    let i1 ← Slice.index_usize b 3#usize
    if i1 > 15#u8
    then ok none
    else
      let i2 ← Slice.index_usize b 3#usize
      let i3 ← i2 >>> 2#i32
      if i3 = 2#u8
      then ok none
      else
        let i4 ← Slice.index_usize b 4#usize
        if i4 != 1#u8
        then ok none
        else
          let i5 ← Slice.index_usize b 3#usize
          if i5 > 7#u8
          then
            let i6 ← Slice.index_usize b 0#usize
            let i7 ← lift (UScalar.cast .Usize i6)
            let i8 ← Slice.index_usize b 1#usize
            let i9 ← lift (UScalar.cast .Usize i8)
            let i10 ← Slice.index_usize b 2#usize
            let i11 ← lift (UScalar.cast .Usize i10)
            let o ← profile.Profile.impl.few i7 i9 i11
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let i12 ← Slice.index_usize b 3#usize
              let i13 ← lift (i12 &&& 1#u8)
              let i14 ← Slice.index_usize b 3#usize
              let i15 ← lift (i14 &&& 2#u8)
              ok (some
                { val with chain := (i13 = 1#u8), groups := (i15 = 2#u8) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                profile.Profile residual
          else
            let i6 ← Slice.index_usize b 0#usize
            let i7 ← lift (UScalar.cast .Usize i6)
            let i8 ← Slice.index_usize b 1#usize
            let i9 ← lift (UScalar.cast .Usize i8)
            let i10 ← Slice.index_usize b 2#usize
            let i11 ← lift (UScalar.cast .Usize i10)
            let o ← profile.Profile.row i7 i9 i11
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let i12 ← Slice.index_usize b 3#usize
              let i13 ← lift (i12 &&& 1#u8)
              let i14 ← Slice.index_usize b 3#usize
              let i15 ← lift (i14 &&& 2#u8)
              let i16 ← Slice.index_usize b 3#usize
              ok (some
                {
                  val
                    with
                    chain := (i13 = 1#u8),
                    groups := (i15 = 2#u8),
                    absent := (i16 > 3#u8)
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                profile.Profile residual

/-- [frazil_large::profile::{frazil_large::profile::Profile}::set_bytes]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.set_bytes (self : profile.Profile) : Result Std.Usize := do
  core.num.Usize.div_ceil self.terms.n 8#usize

/-- [frazil_large::profile::{frazil_large::profile::Profile}::put_set]: loop body 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil_large.profile.Profile.put_set_loop.body
  (self : profile.Profile) (members : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize members i
    let i2 ← i1 % 8#usize
    let i3 ← 1#u8 <<< i2
    let i4 ← Slice.index_usize members i
    let i5 ← i4 / 8#usize
    let i6 ← profile.Profile.set_bytes self
    let i7 ← i5 % i6
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i7
    let i9 ← lift (i8 ||| i3)
    let out1 := index_mut_back i9
    ok (cont (iter1, out1))

/-- [frazil_large::profile::{frazil_large::profile::Profile}::put_set]: loop 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop]
def _root_.frazil_large.profile.Profile.put_set_loop
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (members : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.put_set_loop.body self members iter1
      out1)
    (iter, out)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::put_set]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.put_set
  (self : profile.Profile) (members : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← profile.Profile.set_bytes self
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := Slice.len members
  profile.Profile.put_set_loop { start := 0#usize, «end» := i1 } self members
    out

/-- [frazil_large::profile::{frazil_large::profile::Profile}::members]: loop body 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil_large.profile.Profile.members_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i4 =>
    let i5 ←
      large_engine.points.Terms.number
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [frazil_large::profile::{frazil_large::profile::Profile}::members]: loop 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop]
def _root_.frazil_large.profile.Profile.members_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.members_loop.body i i1 i2 i3 a iter1
      out1)
    (iter, out)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::members]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.members
  (self : profile.Profile) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.terms.n
  profile.Profile.members_loop { start := 0#usize, «end» := self.terms.n }
    self.terms.n self.terms.f self.terms.slots self.terms.base
    self.terms.numbers out

/-- [frazil_large::profile::{frazil_large::profile::Profile}::take_set]: loop body 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil_large.profile.Profile.take_set_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j / 8#usize
    let i1 ← Slice.index_usize b i
    let i2 ← j % 8#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u8)
    if i4 = 1#u8
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_large::profile::{frazil_large::profile::Profile}::take_set]: loop 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop]
def _root_.frazil_large.profile.Profile.take_set_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.take_set_loop.body b iter1 out1)
    (iter, out)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::take_set]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.take_set
  (b : Slice Std.U8) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len b
  let i1 ← 8#usize * i
  profile.Profile.take_set_loop { start := 0#usize, «end» := i1 } b
    (alloc.vec.Vec.new Std.Usize)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::among]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.among
  (self : profile.Profile) (members : Slice Std.Usize) (slots : Std.Usize) :
  Result (Option profile.Profile)
  := do
  let m := Slice.len members
  let terms ← large_engine.points.Terms.among self.terms members slots
  let i ← Array.index_usize self.panels 0#usize
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i m
  let i2 ← Array.index_usize self.panels 1#usize
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 m
  if m >= self.t
  then
    let b ← large_engine.points.Terms.valid terms
    if b
    then
      ok (some { self with terms, panels := (Array.make 2#usize [ i1, i3 ]) })
    else ok none
  else
    if self.few
    then
      let b ← large_engine.points.Terms.valid terms
      if b
      then
        ok (some
          { self with terms, panels := (Array.make 2#usize [ i1, i3 ]) })
      else ok none
    else ok none

/-- [frazil_large::profile::{impl core::clone::Clone for frazil_large::profile::Profile}::clone]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- [frazil_large::profile::FACTOR]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.FACTOR : Std.U64 := 2132919163#u64

/-- [frazil_large::profile::{frazil_large::profile::Profile}::on]: loop body 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil_large.profile.Profile.on_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j => let all1 ← alloc.vec.Vec.push all j
              ok (cont (iter1, all1))

/-- [frazil_large::profile::{frazil_large::profile::Profile}::on]: loop 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop]
def _root_.frazil_large.profile.Profile.on_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => profile.Profile.on_loop.body iter1 all1)
    (iter, all)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::on]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.on
  (self : profile.Profile) (slots : Std.Usize) : Result profile.Profile := do
  let all := alloc.vec.Vec.with_capacity Std.Usize self.terms.n
  let all1 ←
    profile.Profile.on_loop { start := 0#usize, «end» := self.terms.n } all
  if slots = self.terms.slots
  then ok self
  else
    let s := alloc.vec.Vec.deref all1
    let t ← large_engine.points.Terms.among self.terms s slots
    ok { self with terms := t }

/-- [frazil_large::profile::LEVEL]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.profile.LEVEL : Std.U64 := 6588621948905050795#u64

/-- [frazil_large::profile::CELLS]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.CELLS : Std.Usize := 128#usize

/-- [frazil_large::profile::first_cell]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.first_cell (d : Std.U64) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U128 d)
  let i1 ← lift (UScalar.cast .U128 profile.LEVEL)
  let i2 ← i + i1
  let i3 ← 1#u128 <<< 57#i32
  let i4 ← core.num.U128.div_ceil i2 i3
  let i5 ← lift (UScalar.cast .U128 profile.CELLS)
  let i6 ← i4 % i5
  ok (UScalar.cast .Usize i6)

/-- [frazil_large::profile::AHEAD]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.AHEAD : Std.Usize := 4#usize

/-- [frazil_large::profile::WHOLE]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.WHOLE : Std.Usize := 32#usize

/-- [frazil_large::profile::MOST_POSITIONS]
    Source: 'frazil-large/src/profile.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.profile.MOST_POSITIONS : Std.Usize := 16#usize

/-- Trait implementation: [frazil_large::profile::{impl core::clone::Clone for frazil_large::profile::Profile}]
    Source: 'frazil-large/src/profile.rs' -/
@[reducible]
def _root_.frazil_large.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_large::profile::{impl core::marker::Copy for frazil_large::profile::Profile}]
    Source: 'frazil-large/src/profile.rs' -/
@[reducible]
def _root_.frazil_large.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_large::profile::{impl core::marker::StructuralPartialEq for frazil_large::profile::Profile}]
    Source: 'frazil-large/src/profile.rs' -/
@[reducible]
def _root_.frazil_large.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- [frazil_large::profile::{impl core::cmp::Eq for frazil_large::profile::Profile}::assert_fields_are_eq]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_large::profile::{impl core::cmp::Eq for frazil_large::profile::Profile}]
    Source: 'frazil-large/src/profile.rs' -/
@[reducible]
def _root_.frazil_large.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_large::profile::{frazil_large::profile::Profile}::chained]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.chained
  (self : profile.Profile) : Result profile.Profile := do
  ok { self with chain := true }

/-- [frazil_large::profile::{frazil_large::profile::Profile}::on_groups]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.on_groups
  (self : profile.Profile) : Result profile.Profile := do
  ok { self with groups := true }

/-- [frazil_large::profile::{frazil_large::profile::Profile}::with_absent]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.with_absent
  (self : profile.Profile) : Result profile.Profile := do
  ok { self with absent := true }

/-- [frazil_large::profile::{frazil_large::profile::Profile}::holds]: loop body 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop_body]
def _root_.frazil_large.profile.Profile.holds_loop.body
  (self : profile.Profile) (numbers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let o1 ← profile.Profile.rank self i1
    let b := core.option.Option.is_some o1
    ok (cont (iter1, out && b))

/-- [frazil_large::profile::{frazil_large::profile::Profile}::holds]: loop 0:
    Source: 'frazil-large/src/profile.rs' -/
@[rust_loop]
def _root_.frazil_large.profile.Profile.holds_loop
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (numbers : Slice Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => profile.Profile.holds_loop.body self numbers iter1
      out1)
    (iter, out)

/-- [frazil_large::profile::{frazil_large::profile::Profile}::holds]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.holds
  (self : profile.Profile) (numbers : Slice Std.Usize) : Result Bool := do
  let i := Slice.len numbers
  profile.Profile.holds_loop { start := 0#usize, «end» := i } self numbers true

/-- [frazil_large::profile::{frazil_large::profile::Profile}::signers]:
    Source: 'frazil-large/src/profile.rs' -/
def _root_.frazil_large.profile.Profile.signers
  (self : profile.Profile) (b : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let out ← profile.Profile.take_set b
  let i := Slice.len b
  let i1 ← profile.Profile.set_bytes self
  let good : Bool ←
    if i = i1
    then
      let i2 := alloc.vec.Vec.len out
      if i2 = self.t
      then
        do
        let i3 ← self.t - 1#usize
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            out i3
        ok (i4 < self.terms.n)
      else ok false
    else ok false
  if good
  then ok (some out)
  else ok none

end frazil_large
