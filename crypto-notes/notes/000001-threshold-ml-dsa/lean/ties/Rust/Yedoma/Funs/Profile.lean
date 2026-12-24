-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Yedoma.Funs.CoreSrcTuple
import Rust.Yedoma.Funs.Sealed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::profile::LOW_ENTRIES]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.LOW_ENTRIES : Std.Usize := 32#usize

/-- [yedoma::profile::BETA]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.BETA : Std.U32 := 196#u32

/-- [yedoma::profile::HIGH_ENTRIES]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.HIGH_ENTRIES : Std.Usize := 34#usize

/-- [yedoma::profile::G]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.G : Std.U32 := 523776#u32

/-- [yedoma::profile::VERSION]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.VERSION : Std.U8 := 1#u8

/-- [yedoma::profile::{yedoma::profile::Profile}::encode]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.encode
  (self : profile.Profile) : Result (Array Std.U8 8#usize) := do
  let i ← lift (UScalar.cast_fromBool .U8 self.fixed)
  let i1 ← lift (UScalar.cast_fromBool .U8 self.flat)
  let i2 ← i1 <<< 1#i32
  let i3 ← lift (i ||| i2)
  let i4 ← lift (UScalar.cast_fromBool .U8 self.approval)
  let i5 ← i4 <<< 2#i32
  let flags ← lift (i3 ||| i5)
  let i6 := read_discriminant self.seals
  let i7 ← lift (IScalar.hcast .U8 i6)
  let i8 ← i7 <<< 3#i32
  let flags1 ← lift (flags ||| i8)
  let n ← lift (UScalar.cast .U8 self.n)
  let f ← lift (UScalar.cast .U8 self.f)
  let m ← lift (UScalar.cast .U8 self.m)
  let t ← lift (UScalar.cast .U8 self.t)
  let i9 ← lift (UScalar.cast .U8 self.approvers)
  let i10 ← lift (UScalar.cast .U8 self.slots)
  ok (Array.make 8#usize [ n, f, m, t, i9, i10, flags1, profile.VERSION ])

/-- [yedoma::profile::KEY]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.KEY : Std.Usize := 2816#usize

/-- [yedoma::profile::{yedoma::profile::Profile}::fits]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.fits
  (self : profile.Profile) (terms : seed_engine.keys.Terms) : Result Bool := do
  let b ← seed_engine.keys.Terms.valid terms
  if b
  then
    if terms.n = self.n
    then if terms.f = self.f
         then ok (terms.slots = self.slots)
         else ok false
    else ok false
  else ok false

/-- [yedoma::profile::{yedoma::profile::Profile}::packs]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.packs (self : profile.Profile) : Result Bool := do
  let (b, all) ←
    if self.n = self.t
    then if self.flat
         then ok (true, self.approval)
         else ok (false, false)
    else ok (self.flat, false)
  let all1 : Bool ←
    if all
    then ok true
    else
      if self.n = self.t
      then
        if b
        then
          if self.fixed
          then sealed.Profile.sealed { self with flat := true }
          else ok false
        else ok false
      else ok false
  if self.slots = 1#usize
  then ok true
  else
    if self.slots >= 1#usize
    then let i ← self.f + 1#usize
         if self.slots <= i
         then ok all1
         else ok false
    else ok false

/-- [yedoma::profile::{yedoma::profile::Profile}::forms]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.forms (self : profile.Profile) : Result Bool := do
  if self.flat
  then
    let i ← 3#usize * self.f
    if self.t > i
    then if self.approval
         then ok self.fixed
         else ok true
    else ok false
  else if self.approval
       then ok self.fixed
       else ok true

/-- [yedoma::profile::{yedoma::profile::Profile}::online]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.online (self : profile.Profile) : Result Bool := do
  if self.f < self.approvers
  then
    if self.approvers <= self.t
    then
      if self.fixed
      then ok true
      else
        if self.t < self.m
        then let i ← 2#usize * self.t
             let i1 ← self.m + self.f
             ok (i > i1)
        else ok false
    else ok false
  else ok false

/-- [yedoma::profile::{yedoma::profile::Profile}::sizes]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.sizes (self : profile.Profile) : Result Bool := do
  if self.f >= 1#usize
  then
    if self.f <= 12#usize
    then
      let i ← 2#usize * self.f
      if i < self.t
      then
        if self.t <= self.m
        then if self.m <= self.n
             then ok (self.n <= 31#usize)
             else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [yedoma::profile::{yedoma::profile::Code}::of]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.of
  (f : Std.Usize) (m : Std.Usize) : Result (Option profile.Code) := do
  if 1#usize <= f
  then
    if f <= 3#usize
    then ok (some (profile.Code.Leaders f))
    else
      match f.val with
      | 4 =>
        ok (some (profile.Code.Circulant
          {
            size := 9#usize,
            shift := 8#usize,
            third := none,
            count := 2#usize,
            factors :=
              (Array.make 3#usize [
                (6#usize, false), (2#usize, false), (0#usize, false)
                ])
          }))
      | 5 =>
        ok (some (profile.Code.Circulant
          {
            size := 11#usize,
            shift := 1#usize,
            third := none,
            count := 3#usize,
            factors :=
              (Array.make 3#usize [
                (1#usize, false), (1#usize, false), (3#usize, false)
                ])
          }))
      | 6 =>
        ok (some (profile.Code.Circulant
          {
            size := 13#usize,
            shift := 2#usize,
            third := none,
            count := 3#usize,
            factors :=
              (Array.make 3#usize [
                (1#usize, false), (1#usize, false), (3#usize, false)
                ])
          }))
      | 7 =>
        ok (some (profile.Code.Circulant
          {
            size := 15#usize,
            shift := 2#usize,
            third := (some 3#usize),
            count := 2#usize,
            factors :=
              (Array.make 3#usize [
                (1#usize, false), (2#usize, true), (0#usize, false)
                ])
          }))
      | 8 =>
        if m < 25#usize
        then
          ok (some (profile.Code.Circulant
            {
              size := 17#usize,
              shift := 15#usize,
              third := (some 16#usize),
              count := 2#usize,
              factors :=
                (Array.make 3#usize [
                  (4#usize, true), (6#usize, true), (0#usize, false)
                  ])
            }))
        else
          ok (some (profile.Code.Circulant
            {
              size := 25#usize,
              shift := 23#usize,
              third := none,
              count := 3#usize,
              factors :=
                (Array.make 3#usize [
                  (5#usize, false), (18#usize, true), (6#usize, true)
                  ])
            }))
      | 12 =>
        ok (some (profile.Code.Circulant
          {
            size := 25#usize,
            shift := 15#usize,
            third := (some 10#usize),
            count := 3#usize,
            factors :=
              (Array.make 3#usize [
                (23#usize, false), (16#usize, false), (22#usize, false)
                ])
          }))
      | _ => ok none
  else
    match f.val with
    | 4 =>
      ok (some (profile.Code.Circulant
        {
          size := 9#usize,
          shift := 8#usize,
          third := none,
          count := 2#usize,
          factors :=
            (Array.make 3#usize [
              (6#usize, false), (2#usize, false), (0#usize, false)
              ])
        }))
    | 5 =>
      ok (some (profile.Code.Circulant
        {
          size := 11#usize,
          shift := 1#usize,
          third := none,
          count := 3#usize,
          factors :=
            (Array.make 3#usize [
              (1#usize, false), (1#usize, false), (3#usize, false)
              ])
        }))
    | 6 =>
      ok (some (profile.Code.Circulant
        {
          size := 13#usize,
          shift := 2#usize,
          third := none,
          count := 3#usize,
          factors :=
            (Array.make 3#usize [
              (1#usize, false), (1#usize, false), (3#usize, false)
              ])
        }))
    | 7 =>
      ok (some (profile.Code.Circulant
        {
          size := 15#usize,
          shift := 2#usize,
          third := (some 3#usize),
          count := 2#usize,
          factors :=
            (Array.make 3#usize [
              (1#usize, false), (2#usize, true), (0#usize, false)
              ])
        }))
    | 8 =>
      if m < 25#usize
      then
        ok (some (profile.Code.Circulant
          {
            size := 17#usize,
            shift := 15#usize,
            third := (some 16#usize),
            count := 2#usize,
            factors :=
              (Array.make 3#usize [
                (4#usize, true), (6#usize, true), (0#usize, false)
                ])
          }))
      else
        ok (some (profile.Code.Circulant
          {
            size := 25#usize,
            shift := 23#usize,
            third := none,
            count := 3#usize,
            factors :=
              (Array.make 3#usize [
                (5#usize, false), (18#usize, true), (6#usize, true)
                ])
          }))
    | 12 =>
      ok (some (profile.Code.Circulant
        {
          size := 25#usize,
          shift := 15#usize,
          third := (some 10#usize),
          count := 3#usize,
          factors :=
            (Array.make 3#usize [
              (23#usize, false), (16#usize, false), (22#usize, false)
              ])
        }))
    | _ => ok none

/-- [yedoma::profile::{yedoma::profile::Profile}::valid]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.valid (self : profile.Profile) : Result Bool := do
  let b ← sealed.Profile.seals_fit self
  if b
  then
    let b1 ← profile.Profile.sizes self
    if b1
    then
      let b2 ← profile.Profile.online self
      if b2
      then
        let b3 ← profile.Profile.forms self
        if b3
        then
          let b4 ← profile.Profile.packs self
          if b4
          then
            let o ← profile.Code.of self.f self.m
            ok (core.option.Option.is_some o)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Profile> for yedoma::profile::Profile}::eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.fixed = other.fixed
  then
    if self.flat = other.flat
    then
      if self.approval = other.approval
      then
        if self.n = other.n
        then
          if self.f = other.f
          then
            if self.m = other.m
            then
              if self.t = other.t
              then
                if self.approvers = other.approvers
                then
                  if self.slots = other.slots
                  then
                    sealed.Seals.Insts.CoreCmpPartialEqSeals.eq self.seals
                      other.seals
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [yedoma::profile::{yedoma::profile::Profile}::decode]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.decode
  (b : Slice Std.U8) :
  Result (core.result.Result profile.Profile seed_engine.Abort)
  := do
  let i := Slice.len b
  if i != 8#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 0#usize
    let n ← lift (UScalar.cast .Usize i1)
    let i2 ← Slice.index_usize b 1#usize
    let f ← lift (UScalar.cast .Usize i2)
    let i3 ← Slice.index_usize b 2#usize
    let m ← lift (UScalar.cast .Usize i3)
    let i4 ← Slice.index_usize b 3#usize
    let t ← lift (UScalar.cast .Usize i4)
    let i5 ← Slice.index_usize b 6#usize
    let i6 ← lift (i5 &&& 1#u8)
    let i7 ← Slice.index_usize b 6#usize
    let i8 ← lift (i7 &&& 2#u8)
    let i9 ← Slice.index_usize b 6#usize
    let i10 ← lift (i9 &&& 4#u8)
    let i11 ← Slice.index_usize b 4#usize
    let approvers ← lift (UScalar.cast .Usize i11)
    let i12 ← Slice.index_usize b 5#usize
    let slots ← lift (UScalar.cast .Usize i12)
    let i13 ← Slice.index_usize b 6#usize
    let i14 ← i13 >>> 3#i32
    let s ← sealed.Seals.of i14
    let b1 ←
      profile.Profile.valid
        {
          n,
          f,
          m,
          t,
          approvers,
          slots,
          fixed := (i6 = 1#u8),
          flat := (i8 = 2#u8),
          approval := (i10 = 4#u8),
          seals := s
        }
    if b1
    then
      let a ←
        profile.Profile.encode
          {
            n,
            f,
            m,
            t,
            approvers,
            slots,
            fixed := (i6 = 1#u8),
            flat := (i8 = 2#u8),
            approval := (i10 = 4#u8),
            seals := s
          }
      let b2 ←
        Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8 a b
      if b2
      then
        ok (core.result.Result.Ok
          {
            n,
            f,
            m,
            t,
            approvers,
            slots,
            fixed := (i6 = 1#u8),
            flat := (i8 = 2#u8),
            approval := (i10 = 4#u8),
            seals := s
          })
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::profile::MOST]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.MOST : Std.Usize := 64#usize

/-- [yedoma::profile::{yedoma::profile::Profile}::bit_slot]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.bit_slot
  (self : profile.Profile) (i : Std.Usize) (count1 : Std.Usize) :
  Result Std.Usize
  := do
  let i1 ← core.num.Usize.div_ceil count1 self.slots
  i / i1

/-- [yedoma::profile::{yedoma::profile::Profile}::code]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.code (self : profile.Profile) : Result profile.Code := do
  let o ← profile.Code.of self.f self.m
  match o with
  | none => fail panic
  | some code => ok code

/-- [yedoma::profile::{yedoma::profile::Code}::leaders]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.leaders (self : profile.Code) : Result Std.Usize := do
  match self with
  | profile.Code.Leaders f => ok f
  | profile.Code.Circulant _ => ok 0#usize

/-- [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Profile}::clone]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- [yedoma::profile::{yedoma::profile::Code}::words]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.words (self : profile.Code) : Result Std.Usize := do
  match self with
  | profile.Code.Leaders f =>
    SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add f 1#usize
  | profile.Code.Circulant c =>
    let b := core.option.Option.is_some c.third
    let i ← lift (UScalar.cast_fromBool .Usize b)
    2#usize + i

/-- [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Circulant> for yedoma::profile::Circulant}::eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Circulant.Insts.CoreCmpPartialEqCirculant.eq
  (self : profile.Circulant) (other : profile.Circulant) : Result Bool := do
  if self.size = other.size
  then
    if self.shift = other.shift
    then
      let b ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          core.cmp.PartialEqUsize self.third other.third
      if b
      then
        if self.count = other.count
        then
          core.array.equality.PartialEqArray.eq
            (Pair.Insts.CoreCmpPartialEqPair core.cmp.PartialEqUsize
            core.cmp.PartialEqBool) self.factors other.factors
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Circulant> for yedoma::profile::Circulant}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
impl_def profile.Circulant.Insts.CoreCmpPartialEqCirculant : core.cmp.PartialEq
  profile.Circulant profile.Circulant := {
  eq := profile.Circulant.Insts.CoreCmpPartialEqCirculant.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Circulant.Insts.CoreCmpPartialEqCirculant
}

/-- [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Code> for yedoma::profile::Code}::eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.Insts.CoreCmpPartialEqCode.eq
  (self : profile.Code) (other : profile.Code) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | profile.Code.Leaders __self_0 =>
      match other with
      | profile.Code.Leaders __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | profile.Code.Circulant _ => fail panic
    | profile.Code.Circulant __self_0 =>
      match other with
      | profile.Code.Leaders _ => fail panic
      | profile.Code.Circulant __arg1_0 =>
        profile.Circulant.Insts.CoreCmpPartialEqCirculant.eq __self_0 __arg1_0
  else ok false

/-- [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Kind> for yedoma::profile::Kind}::eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : profile.Kind) (other : profile.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [yedoma::profile::GAMMA1]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.profile.GAMMA1 : Result Std.U32 := 1#u32 <<< 19#i32

/-- [yedoma::profile::GATE_BITS]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.GATE_BITS : Std.Usize := 10#usize

/-- [yedoma::profile::LOW]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.LOW : Std.Usize := 1536#usize

/-- [yedoma::profile::_]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.profile._ : Result Unit := massert (profile.MOST <= 255#usize)

/-- [yedoma::profile::MOST_AT_ONCE]
    Source: 'yedoma/src/profile.rs' -/
@[global_simps, irreducible] def _root_.yedoma.profile.MOST_AT_ONCE : Std.Usize := 16#usize

/-- [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Kind}::clone]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Kind.Insts.CoreCloneClone.clone
  (self : profile.Kind) : Result profile.Kind := do
  ok self

/-- Trait implementation: [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Kind}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Kind.Insts.CoreCloneClone : core.clone.Clone profile.Kind := {
  clone := profile.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::Copy for yedoma::profile::Kind}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Kind.Insts.CoreMarkerCopy : core.marker.Copy profile.Kind := {
  cloneInst := profile.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::StructuralPartialEq for yedoma::profile::Kind}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Kind := {
}

/-- Trait implementation: [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Kind> for yedoma::profile::Kind}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
impl_def profile.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq
  profile.Kind profile.Kind := {
  eq := profile.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Kind.Insts.CoreCmpPartialEqKind
}

/-- [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Kind}::assert_fields_are_eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Kind}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Kind.Insts.CoreCmpEq : core.cmp.Eq profile.Kind := {
  partialEqInst := profile.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := profile.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Shape}::clone]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Shape.Insts.CoreCloneClone.clone
  (self : profile.Shape) : Result profile.Shape := do
  ok self

/-- Trait implementation: [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Shape}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Shape.Insts.CoreCloneClone : core.clone.Clone profile.Shape := {
  clone := profile.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::Copy for yedoma::profile::Shape}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Shape.Insts.CoreMarkerCopy : core.marker.Copy profile.Shape := {
  cloneInst := profile.Shape.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::StructuralPartialEq for yedoma::profile::Shape}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Shape := {
}

/-- [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Shape> for yedoma::profile::Shape}::eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : profile.Shape) (other : profile.Shape) : Result Bool := do
  if self.places = other.places
  then
    if self.slots = other.slots
    then
      if self.inner = other.inner
      then
        if self.outer = other.outer
        then
          if self.levels = other.levels
          then
            let b ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
                self.fans other.fans
            if b
            then
              let b1 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
                  self.caps other.caps
              if b1
              then
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
                  self.prefixes other.prefixes
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Shape> for yedoma::profile::Shape}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
impl_def profile.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  profile.Shape profile.Shape := {
  eq := profile.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Shape.Insts.CoreCmpPartialEqShape
}

/-- [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Shape}::assert_fields_are_eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Shape}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Shape.Insts.CoreCmpEq : core.cmp.Eq profile.Shape := {
  partialEqInst := profile.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq := profile.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::profile::{yedoma::profile::Kind}::shape]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Kind.shape (self : profile.Kind) : Result profile.Shape := do
  match self with
  | profile.Kind.Low =>
    ok
      {
        places := profile.LOW,
        slots := 26#usize,
        inner := 6#usize,
        outer := 5#usize,
        levels := 4#usize,
        fans :=
          (Array.make 5#usize [ 2#usize, 2#usize, 2#usize, 4#usize, 6#usize ]),
        caps :=
          (Array.make 5#usize [
            8#usize, 9#usize, 11#usize, 12#usize, 17#usize
            ]),
        prefixes :=
          (Array.make 6#usize [
            17#usize, 20#usize, 23#usize, 25#usize, 26#usize, 26#usize
            ])
      }
  | profile.Kind.Kept =>
    ok
      {
        places := 768#usize,
        slots := 17#usize,
        inner := 5#usize,
        outer := 5#usize,
        levels := 4#usize,
        fans :=
          (Array.make 5#usize [ 2#usize, 2#usize, 2#usize, 4#usize, 3#usize ]),
        caps :=
          (Array.make 5#usize [
            7#usize, 8#usize, 10#usize, 11#usize, 14#usize
            ]),
        prefixes :=
          (Array.make 6#usize [
            14#usize, 17#usize, 17#usize, 0#usize, 0#usize, 0#usize
            ])
      }
  | profile.Kind.Fresh =>
    ok
      {
        places := 512#usize,
        slots := 15#usize,
        inner := 5#usize,
        outer := 4#usize,
        levels := 3#usize,
        fans :=
          (Array.make 5#usize [ 2#usize, 2#usize, 4#usize, 4#usize, 0#usize ]),
        caps :=
          (Array.make 5#usize [ 7#usize, 8#usize, 9#usize, 12#usize, 0#usize ]),
        prefixes :=
          (Array.make 6#usize [
            12#usize, 14#usize, 15#usize, 15#usize, 0#usize, 0#usize
            ])
      }

/-- [yedoma::profile::{yedoma::profile::Shape}::rows]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Shape.rows (self : profile.Shape) : Result Std.Usize := do
  self.places >>> self.inner

/-- [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Circulant}::clone]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Circulant.Insts.CoreCloneClone.clone
  (self : profile.Circulant) : Result profile.Circulant := do
  ok self

/-- Trait implementation: [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Circulant}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Circulant.Insts.CoreCloneClone : core.clone.Clone profile.Circulant
  := {
  clone := profile.Circulant.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::Copy for yedoma::profile::Circulant}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Circulant.Insts.CoreMarkerCopy : core.marker.Copy profile.Circulant
  := {
  cloneInst := profile.Circulant.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::StructuralPartialEq for yedoma::profile::Circulant}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Circulant.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Circulant := {
}

/-- [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Circulant}::assert_fields_are_eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Circulant.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Circulant) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Circulant}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Circulant.Insts.CoreCmpEq : core.cmp.Eq profile.Circulant := {
  partialEqInst := profile.Circulant.Insts.CoreCmpPartialEqCirculant
  assert_fields_are_eq :=
    profile.Circulant.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Code}::clone]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.Insts.CoreCloneClone.clone
  (self : profile.Code) : Result profile.Code := do
  ok self

/-- Trait implementation: [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Code}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Code.Insts.CoreCloneClone : core.clone.Clone profile.Code := {
  clone := profile.Code.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::Copy for yedoma::profile::Code}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Code.Insts.CoreMarkerCopy : core.marker.Copy profile.Code := {
  cloneInst := profile.Code.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::StructuralPartialEq for yedoma::profile::Code}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Code.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Code := {
}

/-- Trait implementation: [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Code> for yedoma::profile::Code}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
impl_def profile.Code.Insts.CoreCmpPartialEqCode : core.cmp.PartialEq
  profile.Code profile.Code := {
  eq := profile.Code.Insts.CoreCmpPartialEqCode.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Code.Insts.CoreCmpPartialEqCode
}

/-- [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Code}::assert_fields_are_eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Code) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Code}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Code.Insts.CoreCmpEq : core.cmp.Eq profile.Code := {
  partialEqInst := profile.Code.Insts.CoreCmpPartialEqCode
  assert_fields_are_eq := profile.Code.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::profile::{yedoma::profile::Code}::lines]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.lines (self : profile.Code) : Result Std.Usize := do
  match self with
  | profile.Code.Leaders _ => ok 1#usize
  | profile.Code.Circulant c => ok c.size

/-- [yedoma::profile::{yedoma::profile::Code}::dealers]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Code.dealers (self : profile.Code) : Result Std.Usize := do
  match self with
  | profile.Code.Leaders f => ok f
  | profile.Code.Circulant c => ok c.size

/-- Trait implementation: [yedoma::profile::{impl core::clone::Clone for yedoma::profile::Profile}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::Copy for yedoma::profile::Profile}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::profile::{impl core::marker::StructuralPartialEq for yedoma::profile::Profile}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- Trait implementation: [yedoma::profile::{impl core::cmp::PartialEq<yedoma::profile::Profile> for yedoma::profile::Profile}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Profile}::assert_fields_are_eq]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::profile::{impl core::cmp::Eq for yedoma::profile::Profile}]
    Source: 'yedoma/src/profile.rs' -/
@[reducible]
def _root_.yedoma.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::profile::{yedoma::profile::Profile}::least]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.least (f : Std.Usize) : Result profile.Profile := do
  let i ← 2#usize * f
  let n ← i + 1#usize
  let i1 ← f + 1#usize
  ok
    {
      n,
      f,
      m := n,
      t := n,
      approvers := i1,
      slots := 1#usize,
      fixed := true,
      flat := false,
      approval := false,
      seals := sealed.Seals.None
    }

/-- [yedoma::profile::{yedoma::profile::Profile}::packed]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.packed (f : Std.Usize) : Result profile.Profile := do
  let i ← 3#usize * f
  let n ← i + 1#usize
  let i1 ← f + 1#usize
  let i2 ← f + 1#usize
  ok
    {
      n,
      f,
      m := n,
      t := n,
      approvers := i1,
      slots := i2,
      fixed := true,
      flat := true,
      approval := true,
      seals := sealed.Seals.None
    }

/-- [yedoma::profile::{yedoma::profile::Profile}::gate_range]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.gate_range (self : profile.Profile) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 self.f)
  let i1 ← i + 1#u32
  let i2 ← 1#u32 <<< profile.GATE_BITS
  let i3 ← i2 - 1#u32
  i1 * i3

/-- [yedoma::profile::{yedoma::profile::Profile}::short_slot]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.short_slot
  (self : profile.Profile) (index : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← index + j
  i % self.slots

/-- [yedoma::profile::{yedoma::profile::Profile}::top]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.Profile.top
  (self : profile.Profile) (s : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let each ← core.num.Usize.div_ceil profile.LOW self.slots
  let i ← each * s
  let i1 ← s + 1#usize
  let i2 ← each * i1
  if i2 <= profile.LOW
  then ok (i, each)
  else let i3 ← each * s
       let each1 ← profile.LOW - i3
       ok (i, each1)

/-- [yedoma::profile::in_turn]: loop body 0:
    Source: 'yedoma/src/profile.rs' -/
@[rust_loop_body]
def _root_.yedoma.profile.in_turn_loop.body
  (turn : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← turn + i
    let i2 := alloc.vec.Vec.len all
    let i3 ← i1 % i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i3
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [yedoma::profile::in_turn]: loop 0:
    Source: 'yedoma/src/profile.rs' -/
@[rust_loop]
def _root_.yedoma.profile.in_turn_loop
  (iter : core.ops.range.Range Std.Usize) (turn : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => profile.in_turn_loop.body turn all iter1 out1)
    (iter, out)

/-- [yedoma::profile::in_turn]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.in_turn
  (set : Std.U32) (turn : Std.Usize) (count1 : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let all ← seed_engine.program.members set
  let out := alloc.vec.Vec.with_capacity Std.Usize count1
  profile.in_turn_loop { start := 0#usize, «end» := count1 } turn all out

/-- [yedoma::profile::panel]: loop body 0:
    Source: 'yedoma/src/profile.rs' -/
@[rust_loop_body]
def _root_.yedoma.profile.panel_loop.body
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i
    let i2 ← 1#u32 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [yedoma::profile::panel]: loop 0:
    Source: 'yedoma/src/profile.rs' -/
@[rust_loop]
def _root_.yedoma.profile.panel_loop
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => profile.panel_loop.body list iter1 out1)
    (iter, out)

/-- [yedoma::profile::panel]:
    Source: 'yedoma/src/profile.rs' -/
def _root_.yedoma.profile.panel
  (set : Std.U32) (turn : Std.Usize) (count1 : Std.Usize) :
  Result Std.U32
  := do
  let list ← profile.in_turn set turn count1
  let i := alloc.vec.Vec.len list
  profile.panel_loop { start := 0#usize, «end» := i } list 0#u32

end yedoma
