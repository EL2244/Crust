-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::profile::{outside_tables::profile::Profile}::slots]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.slots (self : profile.Profile) : Result Std.Usize := do
  ok self.inner.slots

/-- [outside_tables::profile::{outside_tables::profile::Profile}::keepers]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.keepers (self : profile.Profile) : Result Std.Usize := do
  self.h + 1#usize

/-- [outside_tables::profile::{outside_tables::profile::Profile}::wires]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.wires
  (self : profile.Profile) : Result (Array Std.Usize 2#usize) := do
  let i ← profile.Profile.keepers self
  let i1 ← 8#usize * i
  let i2 ← 5#usize + i1
  let i3 ← profile.Profile.keepers self
  let i4 ← 2#usize * i3
  let i5 ← 1#usize + i4
  ok (Array.make 2#usize [ i2, i5 ])

/-- [outside_tables::profile::{outside_tables::profile::Profile}::fits]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.fits
  (self : profile.Profile) (terms : seed_engine.keys.Terms) : Result Bool := do
  let b ←
    seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq terms.long
      seed_engine.keys.Long.Aes
  if b
  then frazil.profile.Profile.fits self.inner terms
  else
    let b1 ←
      seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq terms.long
        seed_engine.keys.Long.Keccak
    if b1
    then frazil.profile.Profile.fits self.inner terms
    else ok false

/-- [outside_tables::profile::{impl core::clone::Clone for outside_tables::profile::Profile}::clone]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- [outside_tables::profile::LONGEST]
    Source: 'outside-tables/src/profile.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.profile.LONGEST : Std.Usize := 16#usize

/-- [outside_tables::profile::{outside_tables::profile::Profile}::admits]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.admits
  (self : profile.Profile) (signers : Std.U64) : Result Bool := do
  let i ← core.num.U64.count_ones signers
  let i1 ← lift (UScalar.cast .Usize i)
  if i1 = self.t
  then
    let i2 ← lift (UScalar.cast .U128 signers)
    let i3 ← i2 >>> self.n
    ok (i3 = 0#u128)
  else ok false

/-- [outside_tables::profile::{outside_tables::profile::Profile}::arc]: loop body 0:
    Source: 'outside-tables/src/profile.rs' -/
@[rust_loop_body]
def _root_.outside_tables.profile.Profile.arc_loop.body
  (self : profile.Profile) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let i2 ← i1 % self.m
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [outside_tables::profile::{outside_tables::profile::Profile}::arc]: loop 0:
    Source: 'outside-tables/src/profile.rs' -/
@[rust_loop]
def _root_.outside_tables.profile.Profile.arc_loop
  (iter : core.ops.range.Range Std.Usize) (self : profile.Profile)
  (first : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.arc_loop.body self first iter1 out1)
    (iter, out)

/-- [outside_tables::profile::{outside_tables::profile::Profile}::arc]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.arc
  (self : profile.Profile) (first : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  profile.Profile.arc_loop { start := 0#usize, «end» := count } self first out

/-- [outside_tables::profile::{outside_tables::profile::Profile}::enrollers]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.enrollers
  (self : profile.Profile) (signers : Std.U64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← lift (UScalar.cast .U64 self.m)
  let i1 ← signers % i
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← 2#usize * self.h
  let i4 ← i3 + 1#usize
  profile.Profile.arc self i2 i4

/-- [outside_tables::profile::set]: loop body 0:
    Source: 'outside-tables/src/profile.rs' -/
@[rust_loop_body]
def _root_.outside_tables.profile.set_loop.body
  (list1 : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize list1 i
    let i2 ← 1#u32 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [outside_tables::profile::set]: loop 0:
    Source: 'outside-tables/src/profile.rs' -/
@[rust_loop]
def _root_.outside_tables.profile.set_loop
  (iter : core.ops.range.Range Std.Usize) (list1 : Slice Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => profile.set_loop.body list1 iter1 out1)
    (iter, out)

/-- [outside_tables::profile::set]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.set (list1 : Slice Std.Usize) : Result Std.U32 := do
  let i := Slice.len list1
  profile.set_loop { start := 0#usize, «end» := i } list1 0#u32

/-- [outside_tables::profile::{outside_tables::profile::Profile}::products]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.products
  (self : profile.Profile) : Result (Array Std.Usize 2#usize) := do
  let i ← profile.Profile.keepers self
  let i1 ← 6#usize * i
  let i2 ← 4#usize + i1
  let i3 ← profile.Profile.keepers self
  let i4 ← 2#usize * i3
  let i5 ← frazil.profile.Profile.cells self.inner
  let i6 ← i4 + i5
  ok (Array.make 2#usize [ i2, i6 ])

/-- [outside_tables::profile::{outside_tables::profile::Profile}::senders]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.senders
  (self : profile.Profile) (turn : Std.Usize) (index : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← turn + index
  let i1 ← profile.Profile.keepers self
  let i2 ← i + i1
  let i3 ← self.m - self.h
  profile.Profile.arc self i2 i3

/-- [outside_tables::profile::{outside_tables::profile::Profile}::makers_of]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.makers_of
  (self : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← turn + attempt
  let i1 ← Array.index_usize self.makers 1#usize
  profile.Profile.arc self i i1

/-- [outside_tables::profile::{outside_tables::profile::Profile}::rows]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.rows (self : profile.Profile) : Result Std.Usize := do
  let i ← profile.Profile.slots self
  core.num.Usize.div_ceil 256#usize i

/-- [outside_tables::profile::{outside_tables::profile::Profile}::keepers_of]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.keepers_of
  (self : profile.Profile) (turn : Std.Usize) (index : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← turn + index
  let i1 ← profile.Profile.keepers self
  profile.Profile.arc self i i1

/-- [outside_tables::profile::{outside_tables::profile::Profile}::numbers]: loop body 0:
    Source: 'outside-tables/src/profile.rs' -/
@[rust_loop_body]
def _root_.outside_tables.profile.Profile.numbers_loop.body
  (i : Std.Usize) (signers : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← signers >>> i1
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let i4 ← i + i1
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [outside_tables::profile::{outside_tables::profile::Profile}::numbers]: loop 0:
    Source: 'outside-tables/src/profile.rs' -/
@[rust_loop]
def _root_.outside_tables.profile.Profile.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (signers : Std.U64)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.Profile.numbers_loop.body i signers iter1
      out1)
    (iter, out)

/-- [outside_tables::profile::{outside_tables::profile::Profile}::numbers]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.numbers
  (self : profile.Profile) (signers : Std.U64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize self.t
  profile.Profile.numbers_loop { start := 0#usize, «end» := self.n } 
    self.m signers out

/-- [outside_tables::profile::{outside_tables::profile::Profile}::encode]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.encode
  (self : profile.Profile) : Result (Array Std.U8 5#usize) := do
  let i ← lift (UScalar.cast .U8 self.m)
  let i1 ← lift (UScalar.cast .U8 self.h)
  let i2 ← lift (UScalar.cast .U8 self.n)
  let i3 ← lift (UScalar.cast .U8 self.t)
  ok (Array.make 5#usize [ i, i1, i2, i3, 1#u8 ])

/-- [outside_tables::profile::PROFILE_BYTES]
    Source: 'outside-tables/src/profile.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.profile.PROFILE_BYTES : Std.Usize := 5#usize

/-- [outside_tables::profile::{impl core::cmp::PartialEq<outside_tables::profile::Profile> for outside_tables::profile::Profile}::eq]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.m = other.m
  then
    if self.h = other.h
    then
      if self.n = other.n
      then
        if self.t = other.t
        then
          let b ←
            frazil.profile.Profile.Insts.CoreCmpPartialEqProfile.eq self.inner
              other.inner
          if b
          then
            let b1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
                self.makers other.makers
            if b1
            then ok (self.digits = other.digits)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [outside_tables::profile::MOST_HOLDERS]
    Source: 'outside-tables/src/profile.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.profile.MOST_HOLDERS : Std.Usize := 64#usize

/-- [outside_tables::profile::{outside_tables::profile::Profile}::row]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.row
  (m : Std.Usize) (h : Std.Usize) (n : Std.Usize) (t : Std.Usize) :
  Result (Option profile.Profile)
  := do
  match m.val with
  | 3 =>
    match h.val with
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
      let i ← 2#usize * 1#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 3#usize
          1#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 3#usize,
                  h := 1#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 4 =>
    match h.val with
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
      let i ← 2#usize * 1#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 4#usize
          1#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 4#usize,
                  h := 1#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 5 =>
    match h.val with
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
      let i ← 2#usize * 2#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 5#usize
          2#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 5#usize,
                  h := 2#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 7 =>
    match h.val with
    | 2 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 3#usize, 4#usize, 11#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 3#usize, 4#usize, 11#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 3#usize, 4#usize, 11#usize ])
          2#usize
      let i ← 2#usize * 2#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 7#usize
          2#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 7#usize,
                  h := 2#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 10 =>
    match h.val with
    | 3 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 5#usize, 6#usize, 11#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 5#usize, 6#usize, 11#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 5#usize, 6#usize, 11#usize ])
          2#usize
      let i ← 2#usize * 3#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 10#usize
          3#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 10#usize,
                  h := 3#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 13 =>
    match h.val with
    | 4 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 6#usize, 9#usize, 11#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 6#usize, 9#usize, 11#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 6#usize, 9#usize, 11#usize ])
          2#usize
      let i ← 2#usize * 4#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 13#usize
          4#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 13#usize,
                  h := 4#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | 6 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ])
          2#usize
      let i ← 2#usize * 6#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 13#usize
          6#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 13#usize,
                  h := 6#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 19 =>
    match h.val with
    | 6 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 9#usize, 13#usize, 12#usize ])
          2#usize
      let i ← 2#usize * 6#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 19#usize
          6#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 19#usize,
                  h := 6#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 17 =>
    match h.val with
    | 8 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 12#usize, 17#usize, 13#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 12#usize, 17#usize, 13#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 12#usize, 17#usize, 13#usize ])
          2#usize
      let i ← 2#usize * 8#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 17#usize
          8#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 17#usize,
                  h := 8#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | 25 =>
    match h.val with
    | 8 =>
      let a ←
        Array.index_usize (Array.make 3#usize [ 11#usize, 17#usize, 12#usize ])
          0#usize
      let b ←
        Array.index_usize (Array.make 3#usize [ 11#usize, 17#usize, 12#usize ])
          1#usize
      let digits ←
        Array.index_usize (Array.make 3#usize [ 11#usize, 17#usize, 12#usize ])
          2#usize
      let i ← 2#usize * 8#usize
      let i1 ← i + 1#usize
      let o ←
        frazil.profile.Profile.impl.row frazil.profile.Form.Three i1 25#usize
          8#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 2#usize <= t
        then
          if t <= n
          then
            if n <= profile.MOST_HOLDERS
            then
              ok (some
                {
                  m := 25#usize,
                  h := 8#usize,
                  n,
                  t,
                  inner := val,
                  makers := (Array.make 2#usize [ a, b ]),
                  digits
                })
            else ok none
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          profile.Profile residual
    | _ => ok none
  | _ => ok none

/-- Trait implementation: [outside_tables::profile::{impl core::cmp::PartialEq<outside_tables::profile::Profile> for outside_tables::profile::Profile}]
    Source: 'outside-tables/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- [outside_tables::profile::{outside_tables::profile::Profile}::valid]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.valid (self : profile.Profile) : Result Bool := do
  let o ← profile.Profile.row self.m self.h self.n self.t
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
    profile.Profile.Insts.CoreCmpPartialEqProfile o (some self)

/-- [outside_tables::profile::{outside_tables::profile::Profile}::parties]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.parties (self : profile.Profile) : Result Std.Usize := do
  self.m + self.n

/-- [outside_tables::profile::{outside_tables::profile::Profile}::decode]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.decode
  (b : Slice Std.U8) : Result (Option profile.Profile) := do
  let i := Slice.len b
  if i != profile.PROFILE_BYTES
  then ok none
  else
    let i1 ← Slice.index_usize b 4#usize
    if i1 != 1#u8
    then ok none
    else
      let i2 ← Slice.index_usize b 0#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      let i4 ← Slice.index_usize b 1#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      let i6 ← Slice.index_usize b 2#usize
      let i7 ← lift (UScalar.cast .Usize i6)
      let i8 ← Slice.index_usize b 3#usize
      let i9 ← lift (UScalar.cast .Usize i8)
      profile.Profile.row i3 i5 i7 i9

/-- Trait implementation: [outside_tables::profile::{impl core::clone::Clone for outside_tables::profile::Profile}]
    Source: 'outside-tables/src/profile.rs' -/
@[reducible]
def _root_.outside_tables.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::profile::{impl core::marker::Copy for outside_tables::profile::Profile}]
    Source: 'outside-tables/src/profile.rs' -/
@[reducible]
def _root_.outside_tables.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [outside_tables::profile::{impl core::marker::StructuralPartialEq for outside_tables::profile::Profile}]
    Source: 'outside-tables/src/profile.rs' -/
@[reducible]
def _root_.outside_tables.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- [outside_tables::profile::{impl core::cmp::Eq for outside_tables::profile::Profile}::assert_fields_are_eq]:
    Source: 'outside-tables/src/profile.rs' -/
def _root_.outside_tables.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::profile::{impl core::cmp::Eq for outside_tables::profile::Profile}]
    Source: 'outside-tables/src/profile.rs' -/
@[reducible]
def _root_.outside_tables.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

end outside_tables
