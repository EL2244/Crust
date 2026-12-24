-- Written by code/translate.sh from the crate aggregate-flat-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify.Types
import Rust.FlatVerify.Funs.Mldsa
import Rust.FlatVerify.Funs.Planes
import Rust.FlatVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify

variable [X : aggregate_flat_verify.Ext]

/-- [aggregate_flat_verify::pins::level1::GRIND_EACH]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify.pins.level1.GRIND_EACH : Std.U32 := 16#u32

/-- [aggregate_flat_verify::pins::level1::GRIND_MU]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify.pins.level1.GRIND_MU : Std.U32 := 18#u32

/-- [aggregate_flat_verify::pins::level1::GRIND_SKIP]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify.pins.level1.GRIND_SKIP : Std.U32 := 21#u32

/-- [aggregate_flat_verify::pins::level1::GRIND_ZEROCHECK]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify.pins.level1.GRIND_ZEROCHECK : Std.U32 := 19#u32

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Pin}::digested]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Pin.digested (self : pins.Pin) : Result Bool := do
  let b : Bool ←
    match self.digest with
    | pins.Rounding.Rounded => ok false
    | pins.Rounding.Unrounded => ok false
    | pins.Rounding.Absent => ok true
  ok (¬ b)

/-- [aggregate_flat_verify::pins::FOURS]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify.pins.FOURS : Result (pins.Few (Std.Usize × Std.U64) 13#usize) := do
  let i ← 1#u64 <<< 4#i32
  let i1 ← 1#u64 <<< 8#i32
  let i2 ← 1#u64 <<< 12#i32
  let i3 ← 1#u64 <<< 4#i32
  let i4 ← 1#u64 <<< 8#i32
  let i5 ← 1#u64 <<< 12#i32
  let i6 ← 1#u64 <<< 16#i32
  let i7 ← 1#u64 <<< 20#i32
  let i8 ← 1#u64 <<< 24#i32
  let i9 ← 1#u64 <<< 28#i32
  ok
    {
      items :=
        (Array.make 13#usize [
          (0#usize, 1#u64), (0#usize, i), (0#usize, i1), (0#usize, i2),
          (0#usize, 30584#u64), (1#usize, 1#u64), (1#usize, i3), (1#usize, i4),
          (1#usize, i5), (1#usize, i6), (1#usize, i7), (1#usize, i8), (1#usize,
          i9)
          ]),
      len := 13#usize
    }

/-- [aggregate_flat_verify::pins::sevens]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.sevens
  (first : Std.U64) (second : Std.U64) :
  Result (pins.Few (Std.Usize × Std.U64) 13#usize)
  := do
  let i ← 1#u64 <<< 7#i32
  let i1 ← 1#u64 <<< 7#i32
  let i2 ← 1#u64 <<< 14#i32
  let i3 ← 1#u64 <<< 21#i32
  let a ←
    Array.index_usize
      (Array.make 3#usize [ (0#usize, 1#u64), (0#usize, i), (0#usize, first) ])
      0#usize
  let b ←
    Array.index_usize
      (Array.make 3#usize [ (0#usize, 1#u64), (0#usize, i), (0#usize, first) ])
      1#usize
  let c ←
    Array.index_usize
      (Array.make 3#usize [ (0#usize, 1#u64), (0#usize, i), (0#usize, first) ])
      2#usize
  let d ←
    Array.index_usize
      (Array.make 5#usize [
        (1#usize, 1#u64), (1#usize, i1), (1#usize, i2), (1#usize, i3),
        (1#usize, second)
        ]) 0#usize
  let e1 ←
    Array.index_usize
      (Array.make 5#usize [
        (1#usize, 1#u64), (1#usize, i1), (1#usize, i2), (1#usize, i3),
        (1#usize, second)
        ]) 1#usize
  let f ←
    Array.index_usize
      (Array.make 5#usize [
        (1#usize, 1#u64), (1#usize, i1), (1#usize, i2), (1#usize, i3),
        (1#usize, second)
        ]) 2#usize
  let g ←
    Array.index_usize
      (Array.make 5#usize [
        (1#usize, 1#u64), (1#usize, i1), (1#usize, i2), (1#usize, i3),
        (1#usize, second)
        ]) 3#usize
  let h ←
    Array.index_usize
      (Array.make 5#usize [
        (1#usize, 1#u64), (1#usize, i1), (1#usize, i2), (1#usize, i3),
        (1#usize, second)
        ]) 4#usize
  ok
    {
      items :=
        (Array.make 13#usize [
          a, b, c, d, e1, f, g, h, (0#usize, 0#u64), (0#usize, 0#u64),
          (0#usize, 0#u64), (0#usize, 0#u64), (0#usize, 0#u64)
          ]),
      len := 8#usize
    }

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Digits}::of]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Digits.of (n : Std.Usize) : Result pins.Digits := do
  if n <= 10#usize
  then
    let f ← pins.sevens 4000#u64 65523616#u64
    ok
      {
        log_ciphertexts := 0#usize,
        bits := 7#usize,
        dropped := (Array.make 2#usize [ 19#u32, 33#u32 ]),
        errors := f
      }
  else
    if n <= 12#usize
    then
      let f ← pins.sevens 904#u64 6340996#u64
      ok
        {
          log_ciphertexts := 0#usize,
          bits := 7#usize,
          dropped := (Array.make 2#usize [ 17#u32, 30#u32 ]),
          errors := f
        }
    else
      let f ← pins.FOURS
      ok
        {
          log_ciphertexts := 1#usize,
          bits := 4#usize,
          dropped := (Array.make 2#usize [ 19#u32, 32#u32 ]),
          errors := f
        }

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Pin}::digits]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Pin.digits (self : pins.Pin) : Result pins.Digits := do
  pins.Digits.of self.n

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Digits}::ciphertexts]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Digits.ciphertexts (self : pins.Digits) : Result Std.Usize := do
  1#usize <<< self.log_ciphertexts

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Digits}::in_error_slot]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Digits.in_error_slot (self : pins.Digits) : Result Std.Usize := do
  let i ← mldsa.L * planes.RANGE_PLANES
  i / self.bits

/-- [aggregate_flat_verify::primes::DIGIT_BITS]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify.primes.DIGIT_BITS : Std.Usize := 4#usize

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Digits}::log_count]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Digits.log_count (self : pins.Digits) : Result Std.Usize := do
  primes.DIGIT_BITS + self.log_ciphertexts

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Digits}::error_count]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Digits.error_count (self : pins.Digits) : Result Std.Usize := do
  let i ← pins.Digits.log_count self
  self.errors.len <<< i

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Digits}::error_slots]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Digits.error_slots (self : pins.Digits) : Result Std.Usize := do
  let i ← pins.Digits.error_count self
  let i1 ← pins.Digits.in_error_slot self
  core.num.Usize.div_ceil i i1

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Pin}::slots]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Pin.slots (self : pins.Pin) (s : Std.Usize) : Result Std.Usize := do
  match self.digest with
  | pins.Rounding.Rounded =>
    let d ← pins.Pin.digits self
    let i ← pins.Digits.error_slots d
    s + i
  | pins.Rounding.Unrounded => ok s
  | pins.Rounding.Absent => ok s

/-- [aggregate_flat_verify::pins::{impl core::cmp::PartialEq<aggregate_flat_verify::pins::Form> for aggregate_flat_verify::pins::Form}::eq]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Form.Insts.CoreCmpPartialEqForm.eq
  (self : pins.Form) (other : pins.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [aggregate_flat_verify::pins::level]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.level
  (fold : Std.Usize) (log_inv_rate : Std.Usize) (queries : Std.Usize) :
  Result pins.Level
  := do
  ok { fold, log_inv_rate, queries }

/-- [aggregate_flat_verify::pins::NO_LEVEL]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify.pins.NO_LEVEL : Result pins.Level := pins.level 0#usize 0#usize 0#usize

/-- [aggregate_flat_verify::pins::two]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.two
  (a : pins.Level) (b : pins.Level) (a1 : Array Std.U32 3#usize) :
  Result ((pins.Few pins.Level 3#usize) × (pins.Few Std.U32 4#usize))
  := do
  let g ← Array.index_usize a1 0#usize
  let h ← Array.index_usize a1 1#usize
  let i ← Array.index_usize a1 2#usize
  let l ← pins.NO_LEVEL
  ok ({ items := (Array.make 3#usize [ a, b, l ]), len := 2#usize },
    { items := (Array.make 4#usize [ g, h, i, 0#u32 ]), len := 3#usize })

/-- [aggregate_flat_verify::pins::one]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.one
  (a : pins.Level) (a1 : Array Std.U32 2#usize) :
  Result ((pins.Few pins.Level 3#usize) × (pins.Few Std.U32 4#usize))
  := do
  let g ← Array.index_usize a1 0#usize
  let h ← Array.index_usize a1 1#usize
  let l ← pins.NO_LEVEL
  let l1 ← pins.NO_LEVEL
  ok ({ items := (Array.make 3#usize [ a, l, l1 ]), len := 1#usize },
    { items := (Array.make 4#usize [ g, h, 0#u32, 0#u32 ]), len := 2#usize })

/-- [aggregate_flat_verify::pins::level1::class]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.class
  (digest : pins.Rounding) (n : Std.Usize) (small : Bool) :
  Result pins.Pin
  := do
  let (small1, log_inv_rate, queries, (levels, grinding)) ←
    match n.val with
    | 6 =>
      do
      let (i, i1, p) ←
        if small
        then
          do
          let l ← pins.level 4#usize 12#usize 20#usize
          let p1 ← pins.one l (Array.make 2#usize [ 470#u32, 86#u32 ])
          ok (10#usize, 24#usize, p1)
        else
          do
          let l ← pins.level 4#usize 11#usize 22#usize
          let p1 ← pins.one l (Array.make 2#usize [ 20#u32, 85#u32 ])
          ok (7#usize, 35#usize, p1)
      ok (small, i, i1, p)
    | 8 =>
      do
      let (i, i1, p) ←
        if small
        then
          do
          let l ← pins.level 4#usize 12#usize 20#usize
          let l1 ← pins.level 4#usize 15#usize 16#usize
          let p1 ←
            pins.two l l1 (Array.make 3#usize [ 470#u32, 86#u32, 214#u32 ])
          ok (8#usize, 30#usize, p1)
        else
          do
          let l ← pins.level 4#usize 10#usize 25#usize
          let l1 ← pins.level 3#usize 12#usize 21#usize
          let p1 ←
            pins.two l l1 (Array.make 3#usize [ 148#u32, 145#u32, 272#u32 ])
          ok (7#usize, 35#usize, p1)
      ok (small, i, i1, p)
    | _ =>
      do
      let (i, i1, p) ←
        if small
        then
          do
          let l ← pins.level 4#usize 12#usize 20#usize
          let l1 ← pins.level 5#usize 16#usize 15#usize
          let p1 ←
            pins.two l l1 (Array.make 3#usize [ 279#u32, 86#u32, 150#u32 ])
          ok (8#usize, 30#usize, p1)
        else
          do
          let l ← pins.level 5#usize 11#usize 22#usize
          let l1 ← pins.level 4#usize 15#usize 16#usize
          let p1 ←
            pins.two l l1 (Array.make 3#usize [ 88#u32, 85#u32, 150#u32 ])
          ok (7#usize, 34#usize, p1)
      ok (small, i, i1, p)
  let (digest1, fewer) ←
    if small1
    then
      if n = 10#usize
      then
        do
        let b : Bool ←
          match digest with
          | pins.Rounding.Rounded => ok false
          | pins.Rounding.Unrounded => ok false
          | pins.Rounding.Absent => ok true
        ok (digest, b)
      else ok (digest, false)
    else ok (digest, false)
  let digest2 := read_discriminant digest1
  let i ← lift (IScalar.hcast .U8 digest2)
  let i1 ← 16#u8 * i
  let i2 ← 192#u8 + i1
  let i3 ← lift (UScalar.cast .U8 n)
  let i4 ← i2 + i3
  let i5 ← lift (UScalar.cast_fromBool .U8 small1)
  let i6 ← i4 + i5
  let i7 ← n / 2#usize
  let i8 ← i7 + 2#usize
  let i9 ← lift (UScalar.cast_fromBool .Usize fewer)
  let i10 ← i8 - i9
  let i11 ← n - 6#usize
  ok
    {
      byte := i6,
      form := pins.Form.Whole,
      digest := digest1,
      n,
      row_bits := i10,
      grind_first := 8#u32,
      grind_roots := 18#u32,
      opening :=
        {
          row_slot_bits := i11,
          column_word_bits := 0#usize,
          word_blocks := 1#usize,
          log_inv_rate,
          queries,
          levels,
          grinding
        }
    }

/-- [aggregate_flat_verify::pins::level1::classes]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.classes (small : Bool) : Result (Array pins.Pin 7#usize) := do
  let p ← pins.level1.class pins.Rounding.Rounded 6#usize small
  let p1 ← pins.level1.class pins.Rounding.Rounded 8#usize small
  let p2 ← pins.level1.class pins.Rounding.Rounded 10#usize small
  let p3 ← pins.level1.class pins.Rounding.Unrounded 10#usize small
  let p4 ← pins.level1.class pins.Rounding.Absent 6#usize small
  let p5 ← pins.level1.class pins.Rounding.Absent 8#usize small
  let p6 ← pins.level1.class pins.Rounding.Absent 10#usize small
  ok (Array.make 7#usize [ p, p1, p2, p3, p4, p5, p6 ])

/-- [aggregate_flat_verify::pins::level1::PINS]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify.pins.level1.PINS : Result (Array pins.Pin 14#usize) := do
  let a ← pins.level1.classes false
  let a1 ← pins.level1.classes true
  let a2 ← Array.index_usize a 0#usize
  let b ← Array.index_usize a 1#usize
  let c ← Array.index_usize a 2#usize
  let d ← Array.index_usize a 3#usize
  let e1 ← Array.index_usize a 4#usize
  let f ← Array.index_usize a 5#usize
  let g ← Array.index_usize a 6#usize
  let h ← Array.index_usize a1 0#usize
  let i ← Array.index_usize a1 1#usize
  let j ← Array.index_usize a1 2#usize
  let k ← Array.index_usize a1 3#usize
  let l ← Array.index_usize a1 4#usize
  let m ← Array.index_usize a1 5#usize
  let n ← Array.index_usize a1 6#usize
  ok (Array.make 14#usize [ a2, b, c, d, e1, f, g, h, i, j, k, l, m, n ])

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::kind]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.Pin.kind (self : pins.Pin) : Result pins.level1.Kind := do
  let b ← pins.Pin.digested self
  let i ← self.byte % 2#u8
  if b
  then
    if i = 1#u8
    then ok pins.level1.Kind.WithDigestSmall
    else ok pins.level1.Kind.WithDigest
  else
    if i = 1#u8
    then ok pins.level1.Kind.NoDigestSmall
    else ok pins.level1.Kind.NoDigest

/-- [aggregate_flat_verify::pins::level1::{impl core::cmp::PartialEq<aggregate_flat_verify::pins::level1::Kind> for aggregate_flat_verify::pins::level1::Kind}::eq]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : pins.level1.Kind) (other : pins.level1.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [aggregate_flat_verify::pins::pin]: loop body 0:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.pins.pin_loop.body
  (kind : pins.level1.Kind) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option pins.Pin))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let a ← pins.level1.PINS
    let p ← Array.index_usize a i
    let k ← pins.level1.Pin.kind p
    let b ← pins.level1.Kind.Insts.CoreCmpPartialEqKind.eq k kind
    if b
    then
      if s >= 1#usize
      then
        let i1 ← 1#usize <<< p.n
        if s <= i1
        then
          let i2 ← pins.Pin.slots p s
          let i3 ← 1#usize <<< p.n
          if i2 <= i3
          then ok (done (some p))
          else ok (cont iter1)
        else ok (cont iter1)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [aggregate_flat_verify::pins::pin]: loop 0:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.pins.pin_loop
  (iter : core.ops.range.Range Std.Usize) (kind : pins.level1.Kind)
  (s : Std.Usize) :
  Result (Option pins.Pin)
  := do
  loop
    (fun iter1 => pins.pin_loop.body kind s iter1)
    iter

/-- [aggregate_flat_verify::pins::pin]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.pin
  (kind : pins.level1.Kind) (s : Std.Usize) : Result (Option pins.Pin) := do
  let a ← pins.level1.PINS
  let s1 ← lift (Array.to_slice a)
  let i := Slice.len s1
  pins.pin_loop { start := 0#usize, «end» := i } kind s

/-- [aggregate_flat_verify::pins::{aggregate_flat_verify::pins::Form}::log_words]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify.pins.Form.log_words (self : pins.Form) : Result Std.Usize := do
  match self with
  | pins.Form.Whole => ok 13#usize
  | pins.Form.Half => ok 10#usize

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::shapes]: loop body 0:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.pins.level1.Pin.shapes_loop.body
  (a : Array pins.Level 3#usize) (a1 : Array Std.U32 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.Usize 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 4#usize))) (alloc.vec.Vec (Array Std.Usize 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let v ← Array.index_usize a l
    let i ← l + 1#usize
    let i1 ← Array.index_usize a1 i
    let i2 ← lift (UScalar.cast .Usize i1)
    let all1 ←
      alloc.vec.Vec.push all
        (Array.make 4#usize [ v.fold, v.log_inv_rate, i2, v.queries ] : Array
        Std.Usize 4#usize)
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::shapes]: loop 0:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.pins.level1.Pin.shapes_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array pins.Level 3#usize)
  (a1 : Array Std.U32 4#usize) (all : alloc.vec.Vec (Array Std.Usize 4#usize))
  :
  Result (alloc.vec.Vec (Array Std.Usize 4#usize))
  := do
  loop
    (fun (iter1, all1) => pins.level1.Pin.shapes_loop.body a a1 iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::shapes]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.Pin.shapes
  (self : pins.Pin) : Result (alloc.vec.Vec (Array Std.Usize 4#usize)) := do
  let i ← self.n - self.opening.row_slot_bits
  let i1 ← Array.index_usize self.opening.grinding.items 0#usize
  let i2 ← lift (UScalar.cast .Usize i1)
  let all ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (Array Std.Usize 4#usize))
      (Array.make 4#usize [
         i, self.opening.log_inv_rate, i2, self.opening.queries
         ] : Array Std.Usize 4#usize)
  pins.level1.Pin.shapes_loop
    { start := 0#usize, «end» := self.opening.levels.len }
    self.opening.levels.items self.opening.grinding.items all

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::most_opening_words]: loop body 0:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify.pins.level1.Pin.most_opening_words_loop.body
  (shapes : alloc.vec.Vec (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (words1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (size, words1))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 4#usize)) shapes l
    let fold ← Array.index_usize a 0#usize
    let log_inv_rate ← Array.index_usize a 1#usize
    let queries ← Array.index_usize a 3#usize
    let size1 ← size - fold
    let i ← 2#usize <<< fold
    let i1 ← size1 + log_inv_rate
    let i2 ← 4#usize * i1
    let i3 ← i + i2
    let i4 ← queries * i3
    let words2 ← words1 + i4
    ok (cont (iter1, size1, words2))

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::most_opening_words]: loop 0:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify.pins.level1.Pin.most_opening_words_loop
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (words1 : Std.Usize) (shapes : alloc.vec.Vec (Array Std.Usize 4#usize)) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, size1, words2) => pins.level1.Pin.most_opening_words_loop.body
      shapes iter1 size1 words2)
    (iter, size, words1)

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::most_opening_words]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.Pin.most_opening_words
  (self : pins.Pin) : Result Std.Usize := do
  let i ← pins.Form.log_words self.form
  let size ← self.n + i
  let words1 ← 1#usize <<< 12#i32
  let shapes ← pins.level1.Pin.shapes self
  let i1 := alloc.vec.Vec.len shapes
  let (size1, words2) ←
    pins.level1.Pin.most_opening_words_loop { start := 0#usize, «end» := i1 }
      size words1 shapes
  let i2 ← 2#usize <<< size1
  words2 + i2

/-- [aggregate_flat_verify::pins::level1::GRIND_ROUNDS]
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify.pins.level1.GRIND_ROUNDS : Std.U32 := 6#u32

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::nonce_bits]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.Pin.nonce_bits (self : pins.Pin) : Result Std.Usize := do
  let i ← self.n + 10#usize
  let w ← i - self.row_bits
  let odd ← w % 2#usize
  let i1 ← w + 4#usize
  let layers ← i1 / 2#usize
  let i2 ← self.row_bits + 1#usize
  let i3 ← odd * i2
  let i4 ← self.row_bits + odd
  let i5 ← i4 + layers
  let i6 ← layers * i5
  let rounds1 ← i3 + i6
  let i7 ← w + 8#usize
  let i8 ← self.row_bits + w
  let i9 ← i8 + 4#usize
  let i10 ← 2#usize * i9
  let i11 ← i7 + i10
  let i12 ← i11 + 2#usize
  let rounds2 ← rounds1 + i12
  let i13 ← w + 5#usize
  let b ← pins.Pin.digested self
  let i14 ← if b
            then w + 6#usize
            else ok 0#usize
  let i15 ← i13 + i14
  let rounds3 ← rounds2 + i15
  let i16 ← self.n + 8#usize
  let i17 ← i16 + 5#usize
  let i18 ← i17 + 1#usize
  let i19 ← i18 + 19#usize
  let i20 ← i19 + 20#usize
  let i21 ← i20 + 1#usize
  let rounds4 ← rounds3 + i21
  let i22 ← aggregate_verify.outer.shared.width self.grind_first
  let i23 ← 2#usize * i22
  let i24 ← aggregate_verify.outer.shared.width self.grind_roots
  let i25 ← i23 + i24
  let i26 ← aggregate_verify.outer.shared.width pins.level1.GRIND_MU
  let i27 ← i25 + i26
  let i28 ← aggregate_verify.outer.shared.width pins.level1.GRIND_ZEROCHECK
  let i29 ← i27 + i28
  let i30 ← aggregate_verify.outer.shared.width pins.level1.GRIND_SKIP
  let i31 ← i29 + i30
  let i32 ← self.n + 8#usize
  let i33 ← aggregate_verify.outer.shared.width pins.level1.GRIND_ROUNDS
  let i34 ← i32 * i33
  let i35 ← i31 + i34
  let i36 ← aggregate_verify.outer.shared.width pins.level1.GRIND_EACH
  let i37 ← rounds4 * i36
  let i38 ← i35 + i37
  let v ← pins.level1.Pin.shapes self
  let s := alloc.vec.Vec.deref v
  let i39 ← pins.Form.log_words self.form
  let i40 ← self.n + i39
  let i41 ← aggregate_verify.outer.shared.opening_nonce_bits s i40
  i38 + i41

/-- [aggregate_flat_verify::pins::level1::{aggregate_flat_verify::pins::Pin}::columns]:
    Source: 'aggregate/flat-verify/src/pins/level1.rs' -/
def _root_.aggregate_flat_verify.pins.level1.Pin.columns
  (self : pins.Pin) (slots : Std.Usize) : Result Std.Usize := do
  let i ← 1#usize <<< self.opening.row_slot_bits
  core.num.Usize.div_ceil slots i

end aggregate_flat_verify
