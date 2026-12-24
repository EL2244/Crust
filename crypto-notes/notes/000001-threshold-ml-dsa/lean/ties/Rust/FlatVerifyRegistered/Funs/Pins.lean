-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Mldsa
import Rust.FlatVerifyRegistered.Funs.OraclePlainKeyed
import Rust.FlatVerifyRegistered.Funs.Planes
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.Tree
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::pins::FOURS]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.pins.FOURS : Result (pins.Few (Std.Usize × Std.U64) 13#usize) := do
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

/-- [aggregate_flat_verify_registered::pins::sevens]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.sevens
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

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Digits}::of]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Digits.of (n : Std.Usize) : Result pins.Digits := do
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

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Pin}::digits]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Pin.digits (self : pins.Pin) : Result pins.Digits := do
  pins.Digits.of self.n

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Digits}::in_error_slot]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Digits.in_error_slot (self : pins.Digits) : Result Std.Usize := do
  let i ← mldsa.L * planes.RANGE_PLANES
  i / self.bits

/-- [aggregate_flat_verify_registered::primes::DIGIT_BITS]
    Source: 'aggregate/flat-verify/src/primes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.primes.DIGIT_BITS : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Digits}::log_count]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Digits.log_count (self : pins.Digits) : Result Std.Usize := do
  primes.DIGIT_BITS + self.log_ciphertexts

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Digits}::error_count]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Digits.error_count (self : pins.Digits) : Result Std.Usize := do
  let i ← pins.Digits.log_count self
  self.errors.len <<< i

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Digits}::error_slots]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Digits.error_slots (self : pins.Digits) : Result Std.Usize := do
  let i ← pins.Digits.error_count self
  let i1 ← pins.Digits.in_error_slot self
  core.num.Usize.div_ceil i i1

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Pin}::slots]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Pin.slots (self : pins.Pin) (s : Std.Usize) : Result Std.Usize := do
  match self.digest with
  | pins.Rounding.Rounded =>
    let d ← pins.Pin.digits self
    let i ← pins.Digits.error_slots d
    s + i
  | pins.Rounding.Unrounded => ok s
  | pins.Rounding.Absent => ok s

/-- [aggregate_flat_verify_registered::pins::three]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.three
  (a : pins.Level) (b : pins.Level) (c : pins.Level)
  (g : Array Std.U32 4#usize) :
  Result ((pins.Few pins.Level 3#usize) × (pins.Few Std.U32 4#usize))
  := do
  ok ({ items := (Array.make 3#usize [ a, b, c ]), len := 3#usize },
    { items := g, len := 4#usize })

/-- [aggregate_flat_verify_registered::pins::level]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.level
  (fold : Std.Usize) (log_inv_rate : Std.Usize) (queries : Std.Usize) :
  Result pins.Level
  := do
  ok { fold, log_inv_rate, queries }

/-- [aggregate_flat_verify_registered::pins::NO_LEVEL]
    Source: 'aggregate/flat-verify/src/pins.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.pins.NO_LEVEL : Result pins.Level := pins.level 0#usize 0#usize 0#usize

/-- [aggregate_flat_verify_registered::pins::two]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.two
  (a : pins.Level) (b : pins.Level) (a1 : Array Std.U32 3#usize) :
  Result ((pins.Few pins.Level 3#usize) × (pins.Few Std.U32 4#usize))
  := do
  let g ← Array.index_usize a1 0#usize
  let h ← Array.index_usize a1 1#usize
  let i ← Array.index_usize a1 2#usize
  let l ← pins.NO_LEVEL
  ok ({ items := (Array.make 3#usize [ a, b, l ]), len := 2#usize },
    { items := (Array.make 4#usize [ g, h, i, 0#u32 ]), len := 3#usize })

/-- [aggregate_flat_verify_registered::pins::registered::least_top]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.least_top (e1 : Std.Usize) : Result Std.Usize := do
  let i ← e1 + 60#usize
  if i > 68#usize
  then e1 + 60#usize
  else ok 68#usize

/-- [aggregate_flat_verify_registered::pins::registered::row_bits_over_fp]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.row_bits_over_fp
  (e1 : Std.Usize) (r : Std.Usize) : Result Std.Usize := do
  let step ← if r < 6#usize
             then 64#usize >>> r
             else ok 1#usize
  let i ← pins.registered.least_top e1
  let i1 ← i - 64#usize
  let i2 ← core.num.Usize.div_ceil i1 step
  let i3 ← i2 * step
  64#usize + i3

/-- [aggregate_flat_verify_registered::pins::registered::level1::registered_class]:
    Source: 'aggregate/flat-verify/src/pins/registered/level1.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.level1.registered_class
  (digest : pins.Rounding) (n : Std.Usize) :
  Result pins.registered.RegisteredPin
  := do
  let (i, i1, i2, i3, i4, i5, i6, i7, (levels, grinding)) ←
    match n.val with
    | 6 =>
      do
      let l ← pins.level 4#usize 9#usize 27#usize
      let l1 ← pins.level 3#usize 12#usize 21#usize
      let p ← pins.two l l1 (Array.make 3#usize [ 21#u32, 21#u32, 17#u32 ])
      ok (11#usize, 22#u32, 0#usize, 7#usize, 35#usize, 11#usize, 9#usize,
        27#usize, p)
    | 8 =>
      do
      let l ← pins.level 4#usize 9#usize 27#usize
      let l1 ← pins.level 4#usize 12#usize 21#usize
      let p ← pins.two l l1 (Array.make 3#usize [ 23#u32, 21#u32, 17#u32 ])
      ok (14#usize, 17#u32, 2#usize, 6#usize, 40#usize, 13#usize, 8#usize,
        30#usize, p)
    | 10 =>
      do
      let l ← pins.level 4#usize 9#usize 27#usize
      let l1 ← pins.level 4#usize 12#usize 20#usize
      let l2 ← pins.level 3#usize 14#usize 18#usize
      let p ←
        pins.three l l1 l2
          (Array.make 4#usize [ 23#u32, 21#u32, 23#u32, 17#u32 ])
      ok (17#usize, 24#u32, 4#usize, 6#usize, 40#usize, 15#usize, 9#usize,
        27#usize, p)
    | 12 =>
      do
      let l ← pins.level 5#usize 8#usize 30#usize
      let l1 ← pins.level 4#usize 12#usize 20#usize
      let l2 ← pins.level 4#usize 14#usize 17#usize
      let p ←
        pins.three l l1 l2
          (Array.make 4#usize [ 26#u32, 23#u32, 23#u32, 24#u32 ])
      ok (24#usize, 23#u32, 6#usize, 6#usize, 39#usize, 17#usize, 7#usize,
        34#usize, p)
    | _ =>
      do
      let l ← pins.level 5#usize 9#usize 26#usize
      let l1 ← pins.level 4#usize 12#usize 20#usize
      let l2 ← pins.level 4#usize 15#usize 16#usize
      let p ←
        pins.three l l1 l2
          (Array.make 4#usize [ 26#u32, 26#u32, 23#u32, 24#u32 ])
      ok (39#usize, 26#u32, 7#usize, 6#usize, 39#usize, 18#usize, 7#usize,
        34#usize, p)
  let r ←
    if n = 14#usize
    then ok 9#usize
    else do
         let i8 ← n / 2#usize
         i8 + 1#usize
  let i8 ← n + registered.LOG_PLACES
  let i9 ← i8 - r
  let top ← pins.registered.row_bits_over_fp i9 r
  let i10 ← lift (UScalar.cast .U8 n)
  let i11 ← 134#u8 + i10
  let digest1 := read_discriminant digest
  let i12 ← lift (IScalar.hcast .U8 digest1)
  let i13 ← 32#u8 * i12
  let i14 ← i11 + i13
  let i15 ← lift (UScalar.cast .U32 top)
  let i16 ← i15 - 49#u32
  ok
    {
      base :=
        {
          byte := i14,
          form := pins.Form.Whole,
          digest,
          n,
          row_bits := r,
          grind_first := 0#u32,
          grind_roots := i16,
          opening :=
            {
              row_slot_bits := i2,
              column_word_bits := 0#usize,
              word_blocks := 1#usize,
              log_inv_rate := i3,
              queries := i4,
              levels,
              grinding
            }
        },
      queries := i,
      grind_queries := i1,
      folds := { log_rows := i5, log_inv_rate := i6, queries := i7 },
      top
    }

/-- [aggregate_flat_verify_registered::pins::registered::REGISTERED]
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.pins.registered.REGISTERED
  : Result (Array pins.registered.RegisteredPin 10#usize) := do
  let rp ←
    pins.registered.level1.registered_class pins.Rounding.Rounded 6#usize
  let rp1 ←
    pins.registered.level1.registered_class pins.Rounding.Unrounded 6#usize
  let rp2 ←
    pins.registered.level1.registered_class pins.Rounding.Rounded 8#usize
  let rp3 ←
    pins.registered.level1.registered_class pins.Rounding.Unrounded 8#usize
  let rp4 ←
    pins.registered.level1.registered_class pins.Rounding.Rounded 10#usize
  let rp5 ←
    pins.registered.level1.registered_class pins.Rounding.Unrounded 10#usize
  let rp6 ←
    pins.registered.level1.registered_class pins.Rounding.Rounded 12#usize
  let rp7 ←
    pins.registered.level1.registered_class pins.Rounding.Unrounded 12#usize
  let rp8 ←
    pins.registered.level1.registered_class pins.Rounding.Rounded 14#usize
  let rp9 ←
    pins.registered.level1.registered_class pins.Rounding.Unrounded 14#usize
  ok (Array.make 10#usize [ rp, rp1, rp2, rp3, rp4, rp5, rp6, rp7, rp8, rp9 ])

/-- [aggregate_flat_verify_registered::pins::registered::registered]: loop body 0:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.pins.registered.registered_loop.body
  (keys1 : Std.Usize) (s : Std.Usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option
    pins.registered.RegisteredPin))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let a ← pins.registered.REGISTERED
    let p ← Array.index_usize a i
    let i1 ← 1#usize <<< p.base.n
    if keys1 <= i1
    then
      let i2 ← pins.Pin.slots p.base s
      let i3 ← 1#usize <<< p.base.n
      if i2 <= i3
      then ok (done (some p))
      else ok (cont iter1)
    else ok (cont iter1)

/-- [aggregate_flat_verify_registered::pins::registered::registered]: loop 0:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.pins.registered.registered_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Std.Usize) (s : Std.Usize) :
  Result (Option pins.registered.RegisteredPin)
  := do
  loop
    (fun iter1 => pins.registered.registered_loop.body keys1 s iter1)
    iter

/-- [aggregate_flat_verify_registered::pins::registered::registered]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.registered
  (keys1 : Std.Usize) (s : Std.Usize) :
  Result (Option pins.registered.RegisteredPin)
  := do
  if s = 0#usize
  then ok none
  else
    if s > keys1
    then ok none
    else
      let a ← pins.registered.REGISTERED
      let s1 ← lift (Array.to_slice a)
      let i := Slice.len s1
      pins.registered.registered_loop { start := 0#usize, «end» := i } keys1 s

/-- [aggregate_flat_verify_registered::pins::registered::{aggregate_flat_verify_registered::pins::registered::RegisteredPin}::log_entries]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.RegisteredPin.log_entries
  (self : pins.registered.RegisteredPin) : Result Std.Usize := do
  self.base.n + registered.LOG_PLACES

/-- [aggregate_flat_verify_registered::pins::registered::{aggregate_flat_verify_registered::pins::registered::RegisteredPin}::fold_row_words]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.RegisteredPin.fold_row_words
  (self : pins.registered.RegisteredPin) : Result Std.Usize := do
  let i ← pins.registered.RegisteredPin.log_entries self
  let i1 ← i - self.folds.log_rows
  let i2 ← registered.LISTED_ENTRY_WORDS
  i2 <<< i1

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Form}::log_words]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Form.log_words (self : pins.Form) : Result Std.Usize := do
  match self with
  | pins.Form.Whole => ok 13#usize
  | pins.Form.Half => ok 10#usize

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Pin}::layout]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Pin.layout (self : pins.Pin) : Result pins.Layout := do
  let i ← pins.Form.log_words self.form
  ok
    {
      slot_bits := self.n,
      word_bits := i,
      row_slot_bits := self.opening.row_slot_bits,
      column_word_bits := self.opening.column_word_bits,
      word_blocks := self.opening.word_blocks
    }

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Layout}::log_rows]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Layout.log_rows (self : pins.Layout) : Result Std.Usize := do
  let i ← self.row_slot_bits + self.word_bits
  i - self.column_word_bits

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Layout}::log_columns]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Layout.log_columns (self : pins.Layout) : Result Std.Usize := do
  let i ← self.slot_bits + self.word_bits
  let i1 ← pins.Layout.log_rows self
  i - i1

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Pin}::log_columns]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Pin.log_columns (self : pins.Pin) : Result Std.Usize := do
  let l ← pins.Pin.layout self
  pins.Layout.log_columns l

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Pin}::log_rows]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Pin.log_rows (self : pins.Pin) : Result Std.Usize := do
  let l ← pins.Pin.layout self
  pins.Layout.log_rows l

/-- [aggregate_flat_verify_registered::pins::limits::boundary_words]:
    Source: 'aggregate/flat-verify/src/pins/limits.rs' -/
def _root_.aggregate_flat_verify_registered.pins.limits.boundary_words
  (depth : Std.Usize) (queries : Std.Usize) (width : Std.Usize) :
  Result Std.Usize
  := do
  let i ← queries * width
  let i1 ← 1#usize + i
  let i2 ← tree.most_siblings depth queries
  let i3 ← transcript.whole.DIGEST * i2
  i1 + i3

/-- [aggregate_flat_verify_registered::pins::limits::{aggregate_flat_verify_registered::pins::Pin}::most_opening_words_with]: loop body 0:
    Source: 'aggregate/flat-verify/src/pins/limits.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.pins.limits.Pin.most_opening_words_with_loop.body
  (joined1 : Std.Usize) (f : pins.Few pins.Level 3#usize) (size : Std.Usize)
  (rate : Std.Usize) (queries : Std.Usize) (width : Std.Usize)
  (words1 : Std.Usize) (l : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize × Std.Usize × Std.Usize ×
    Std.Usize × Std.Usize) (Std.Usize × Std.Usize × Std.Usize × Std.Usize ×
    Std.Usize))
  := do
  if l < f.len
  then
    let v ← Array.index_usize f.items l
    let i ← size + rate
    let i1 ← pins.limits.boundary_words i queries width
    let i2 ← i1 + transcript.whole.DIGEST
    let i3 ← i2 + e.E.WORDS
    let words2 ← words1 + i3
    let joined2 ← if l = 0#usize
                  then ok joined1
                  else ok 0#usize
    let size1 ← size + joined2
    let size2 ← size1 - v.fold
    let width1 ← e.E.WORDS <<< v.fold
    let l1 ← l + 1#usize
    ok (cont (size2, v.log_inv_rate, v.queries, width1, words2, l1))
  else ok (done (size, rate, queries, width, words1))

/-- [aggregate_flat_verify_registered::pins::limits::{aggregate_flat_verify_registered::pins::Pin}::most_opening_words_with]: loop 0:
    Source: 'aggregate/flat-verify/src/pins/limits.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.pins.limits.Pin.most_opening_words_with_loop
  (joined1 : Std.Usize) (f : pins.Few pins.Level 3#usize) (size : Std.Usize)
  (rate : Std.Usize) (queries : Std.Usize) (width : Std.Usize)
  (words1 : Std.Usize) (l : Std.Usize) :
  Result (Std.Usize × Std.Usize × Std.Usize × Std.Usize × Std.Usize)
  := do
  loop
    (fun (size1, rate1, queries1, width1, words2, l1) =>
      pins.limits.Pin.most_opening_words_with_loop.body joined1 f size1 rate1
      queries1 width1 words2 l1)
    (size, rate, queries, width, words1, l)

/-- [aggregate_flat_verify_registered::pins::limits::{aggregate_flat_verify_registered::pins::Pin}::most_opening_words_with]:
    Source: 'aggregate/flat-verify/src/pins/limits.rs' -/
def _root_.aggregate_flat_verify_registered.pins.limits.Pin.most_opening_words_with
  (self : pins.Pin) (joined1 : Std.Usize) : Result Std.Usize := do
  let size ← pins.Pin.log_rows self
  let i ← self.n - self.opening.row_slot_bits
  let width ← self.opening.word_blocks <<< i
  let (f, aligning) ←
    match self.form with
    | pins.Form.Whole => ok (pins.Form.Whole, 0#usize)
    | pins.Form.Half =>
      do
      let i1 ← pins.Form.log_words pins.Form.Half
      let i2 ← self.n + i1
      let aligning1 ← i2 + 6#usize
      ok (pins.Form.Half, aligning1)
  let i1 ← aligning + size
  let i2 ← i1 + joined1
  let i3 ← pins.Pin.log_columns { self with form := f }
  let i4 ← i2 + i3
  let i5 ← 2#usize * i4
  let i6 ← 64#usize + i5
  let words1 ← e.E.WORDS * i6
  let (size1, rate, queries, width1, words2) ←
    pins.limits.Pin.most_opening_words_with_loop joined1 self.opening.levels
      size self.opening.log_inv_rate self.opening.queries width words1 0#usize
  let i7 ← size1 + rate
  let i8 ← pins.limits.boundary_words i7 queries width1
  let i9 ← words2 + i8
  let i10 ← e.E.WORDS <<< size1
  i9 + i10

/-- [aggregate_flat_verify_registered::pins::registered::{aggregate_flat_verify_registered::pins::registered::RegisteredPin}::most_opening_words]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.RegisteredPin.most_opening_words
  (self : pins.registered.RegisteredPin) : Result Std.Usize := do
  let entries ← pins.registered.RegisteredPin.log_entries self
  let i ← self.queries * registered.LEAF_WORDS
  let i1 ← tree.most_siblings registered.DEPTH self.queries
  let i2 ← transcript.whole.DIGEST * i1
  let registered1 ← i + i2
  let i3 ← entries + registered.LOG_ENTRY_WORDS
  let i4 ← 2#usize * i3
  let i5 ← i4 + 6#usize
  let i6 ← 2#usize * i5
  let i7 ← 65#usize + i6
  let rounds1 ← e.E.WORDS * i7
  let i8 ← pins.registered.RegisteredPin.fold_row_words self
  let rows ← self.folds.queries * i8
  let i9 ← self.folds.log_rows + self.folds.log_inv_rate
  let i10 ← tree.most_siblings i9 self.folds.queries
  let i11 ← 1#usize + i10
  let paths ← transcript.whole.DIGEST * i11
  let i12 ← registered1 + rounds1
  let i13 ← i12 + rows
  let i14 ← i13 + paths
  let i15 ← pins.limits.Pin.most_opening_words_with self.base 1#usize
  i14 + i15

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Digits}::ciphertexts]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Digits.ciphertexts (self : pins.Digits) : Result Std.Usize := do
  1#usize <<< self.log_ciphertexts

/-- [aggregate_flat_verify_registered::pins::{impl core::cmp::PartialEq<aggregate_flat_verify_registered::pins::Form> for aggregate_flat_verify_registered::pins::Form}::eq]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Form.Insts.CoreCmpPartialEqForm.eq
  (self : pins.Form) (other : pins.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [aggregate_flat_verify_registered::pins::registered::{aggregate_flat_verify_registered::pins::registered::RegisteredPin}::log_joined]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.RegisteredPin.log_joined
  (self : pins.registered.RegisteredPin) : Result Std.Usize := do
  let i ← pins.Pin.log_rows self.base
  i + 1#usize

/-- [aggregate_flat_verify_registered::pins::registered::{aggregate_flat_verify_registered::pins::registered::RegisteredPin}::first_level_elements]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.RegisteredPin.first_level_elements
  (self : pins.registered.RegisteredPin) : Result Std.Usize := do
  let l ← Array.index_usize self.base.opening.levels.items 0#usize
  let i ← l.fold - 1#usize
  let i1 ← 1#usize <<< i
  let i2 ← self.folds.log_rows + l.fold
  let i3 ← pins.registered.RegisteredPin.log_joined self
  let i4 ← i2 - i3
  let i5 ← 1#usize <<< i4
  i1 + i5

/-- [aggregate_flat_verify_registered::pins::registered::{aggregate_flat_verify_registered::pins::registered::RegisteredPin}::fold_layout]:
    Source: 'aggregate/flat-verify/src/pins/registered.rs' -/
def _root_.aggregate_flat_verify_registered.pins.registered.RegisteredPin.fold_layout
  (self : pins.registered.RegisteredPin) : Result pins.Layout := do
  let i ← pins.registered.RegisteredPin.log_entries self
  let i1 ← registered.LISTED_ENTRY_WORDS
  ok
    {
      slot_bits := i,
      word_bits := registered.LOG_ENTRY_WORDS,
      row_slot_bits := self.folds.log_rows,
      column_word_bits := registered.LOG_ENTRY_WORDS,
      word_blocks := i1
    }

/-- [aggregate_flat_verify_registered::pins::registered::level1::GRIND_ROUNDS]
    Source: 'aggregate/flat-verify/src/pins/registered/level1.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.pins.registered.level1.GRIND_ROUNDS : Std.U32 := 0#u32

/-- [aggregate_flat_verify_registered::pins::{aggregate_flat_verify_registered::pins::Pin}::digested]:
    Source: 'aggregate/flat-verify/src/pins.rs' -/
def _root_.aggregate_flat_verify_registered.pins.Pin.digested (self : pins.Pin) : Result Bool := do
  let b : Bool ←
    match self.digest with
    | pins.Rounding.Rounded => ok false
    | pins.Rounding.Unrounded => ok false
    | pins.Rounding.Absent => ok true
  ok (¬ b)

end aggregate_flat_verify_registered
