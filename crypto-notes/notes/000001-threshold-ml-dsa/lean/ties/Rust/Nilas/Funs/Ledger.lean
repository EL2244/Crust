-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::ledger::COSINES]
    Source: 'nilas/src/ledger.rs' -/
@[global_simps, irreducible]
def _root_.nilas.ledger.COSINES : Array Std.I32 129#usize :=
  Array.make 129#usize [
    65536#i32, 65531#i32, 65516#i32, 65492#i32, 65457#i32, 65413#i32,
    65358#i32, 65294#i32, 65220#i32, 65137#i32, 65043#i32, 64940#i32,
    64827#i32, 64704#i32, 64571#i32, 64429#i32, 64277#i32, 64115#i32,
    63944#i32, 63763#i32, 63572#i32, 63372#i32, 63162#i32, 62943#i32,
    62714#i32, 62476#i32, 62228#i32, 61971#i32, 61705#i32, 61429#i32,
    61145#i32, 60851#i32, 60547#i32, 60235#i32, 59914#i32, 59583#i32,
    59244#i32, 58896#i32, 58538#i32, 58172#i32, 57798#i32, 57414#i32,
    57022#i32, 56621#i32, 56212#i32, 55794#i32, 55368#i32, 54934#i32,
    54491#i32, 54040#i32, 53581#i32, 53114#i32, 52639#i32, 52156#i32,
    51665#i32, 51166#i32, 50660#i32, 50146#i32, 49624#i32, 49095#i32,
    48559#i32, 48015#i32, 47464#i32, 46906#i32, 46341#i32, 45769#i32,
    45190#i32, 44604#i32, 44011#i32, 43412#i32, 42806#i32, 42194#i32,
    41576#i32, 40951#i32, 40320#i32, 39683#i32, 39040#i32, 38391#i32,
    37736#i32, 37076#i32, 36410#i32, 35738#i32, 35062#i32, 34380#i32,
    33692#i32, 33000#i32, 32303#i32, 31600#i32, 30893#i32, 30182#i32,
    29466#i32, 28745#i32, 28020#i32, 27291#i32, 26558#i32, 25821#i32,
    25080#i32, 24335#i32, 23586#i32, 22834#i32, 22078#i32, 21320#i32,
    20557#i32, 19792#i32, 19024#i32, 18253#i32, 17479#i32, 16703#i32,
    15924#i32, 15143#i32, 14359#i32, 13573#i32, 12785#i32, 11996#i32,
    11204#i32, 10411#i32, 9616#i32, 8820#i32, 8022#i32, 7224#i32, 6424#i32,
    5623#i32, 4821#i32, 4019#i32, 3216#i32, 2412#i32, 1608#i32, 804#i32, 0#i32
    ]

/-- [nilas::ledger::cosine]:
    Source: 'nilas/src/ledger.rs' -/
def _root_.nilas.ledger.cosine (k : Std.Usize) : Result Std.I32 := do
  let r ← k % 512#usize
  let m ← if r > 256#usize
          then 512#usize - r
          else ok r
  if m > 128#usize
  then let i ← 256#usize - m
       let i1 ← Array.index_usize ledger.COSINES i
       -. i1
  else Array.index_usize ledger.COSINES m

/-- [nilas::ledger::add_term]: loop body 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop_body]
def _root_.nilas.ledger.add_term_loop.body
  (k : Std.Usize) (sign : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (re : Array Std.I32 128#usize) (im : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize) × (Array Std.I32 128#usize)) ((Array Std.I32 128#usize) × (Array
    Std.I32 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (re, im))
  | some j =>
    let i ← 2#usize * j
    let i1 ← i + 1#usize
    let i2 ← k * i1
    let i3 ← ledger.cosine i2
    let i4 ← sign * i3
    let i5 ← Array.index_usize re j
    let i6 ← i5 + i4
    let a ← Array.update re j i6
    let i7 ← 2#usize * j
    let i8 ← i7 + 1#usize
    let i9 ← k * i8
    let i10 ← i9 + 384#usize
    let i11 ← ledger.cosine i10
    let i12 ← sign * i11
    let i13 ← Array.index_usize im j
    let i14 ← i13 + i12
    let a1 ← Array.update im j i14
    ok (cont (iter1, a, a1))

/-- [nilas::ledger::add_term]: loop 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop]
def _root_.nilas.ledger.add_term_loop
  (iter : core.ops.range.Range Std.Usize) (re : Array Std.I32 128#usize)
  (im : Array Std.I32 128#usize) (k : Std.Usize) (sign : Std.I32) :
  Result ((Array Std.I32 128#usize) × (Array Std.I32 128#usize))
  := do
  loop
    (fun (iter1, re1, im1) => ledger.add_term_loop.body k sign iter1 re1 im1)
    (iter, re, im)

/-- [nilas::ledger::add_term]:
    Source: 'nilas/src/ledger.rs' -/
@[reducible]
def _root_.nilas.ledger.add_term
  (re : Array Std.I32 128#usize) (im : Array Std.I32 128#usize) (k : Std.Usize)
  (sign : Std.I32) :
  Result ((Array Std.I32 128#usize) × (Array Std.I32 128#usize))
  := do
  ledger.add_term_loop { start := 0#usize, «end» := 128#usize } re im k sign

/-- [nilas::ledger::charge]: loop body 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop_body]
def _root_.nilas.ledger.charge_loop0.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (re : Array Std.I32 128#usize) (im : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize) × (Array Std.I32 128#usize)) ((Array Std.I32 128#usize) × (Array
    Std.I32 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (re, im))
  | some k =>
    let i ← Array.index_usize c k
    if i = 1#u32
    then
      let (re1, im1) ← ledger.add_term re im k 1#i32
      ok (cont (iter1, re1, im1))
    else
      let i1 ← Array.index_usize c k
      if i1 != 0#u32
      then
        let (re1, im1) ← ledger.add_term re im k (-1)#i32
        ok (cont (iter1, re1, im1))
      else ok (cont (iter1, re, im))

/-- [nilas::ledger::charge]: loop 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop]
def _root_.nilas.ledger.charge_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (re : Array Std.I32 128#usize) (im : Array Std.I32 128#usize) :
  Result ((Array Std.I32 128#usize) × (Array Std.I32 128#usize))
  := do
  loop
    (fun (iter1, re1, im1) => ledger.charge_loop0.body c iter1 re1 im1)
    (iter, re, im)

/-- [nilas::ledger::charge]: loop body 1:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop_body]
def _root_.nilas.ledger.charge_loop1.body
  (re : Array Std.I32 128#usize) (im : Array Std.I32 128#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    128#usize)) (Array Std.U64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize re j
    let i1 ← core.num.I32.unsigned_abs i
    let i2 ← lift (UScalar.cast .U64 i1)
    let x ← i2 + suite.SLACK
    let i3 ← Array.index_usize im j
    let i4 ← core.num.I32.unsigned_abs i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let y ← i5 + suite.SLACK
    let i6 ← x * x
    let i7 ← y * y
    let i8 ← i6 + i7
    let a ← Array.update out j i8
    ok (cont (iter1, a))

/-- [nilas::ledger::charge]: loop 1:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop]
def _root_.nilas.ledger.charge_loop1
  (iter : core.ops.range.Range Std.Usize) (re : Array Std.I32 128#usize)
  (im : Array Std.I32 128#usize) (out : Array Std.U64 128#usize) :
  Result (Array Std.U64 128#usize)
  := do
  loop
    (fun (iter1, out1) => ledger.charge_loop1.body re im iter1 out1)
    (iter, out)

/-- [nilas::ledger::charge]:
    Source: 'nilas/src/ledger.rs' -/
def _root_.nilas.ledger.charge
  (c : Array Std.U32 256#usize) : Result (Array Std.U64 128#usize) := do
  let re := Array.repeat 128#usize 0#i32
  let im := Array.repeat 128#usize 0#i32
  let (re1, im1) ←
    ledger.charge_loop0 { start := 0#usize, «end» := 256#usize } c re im
  let out := Array.repeat 128#usize 0#u64
  ledger.charge_loop1 { start := 0#usize, «end» := 128#usize } re1 im1 out

/-- [nilas::ledger::{nilas::ledger::Ledger}::empty]:
    Source: 'nilas/src/ledger.rs' -/
def _root_.nilas.ledger.Ledger.empty : Result ledger.Ledger := do
  let a := Array.repeat 128#usize 0#u64
  ok { sums := a }

/-- [nilas::ledger::{nilas::ledger::Ledger}::headroom]: loop body 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop_body]
def _root_.nilas.ledger.Ledger.headroom_loop.body
  (self : ledger.Ledger) (iter : core.ops.range.Range Std.Usize)
  (most : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some j =>
    let i ← Array.index_usize self.sums j
    if i > most
    then let most1 ← Array.index_usize self.sums j
         ok (cont (iter1, most1))
    else ok (cont (iter1, most))

/-- [nilas::ledger::{nilas::ledger::Ledger}::headroom]: loop 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop]
def _root_.nilas.ledger.Ledger.headroom_loop
  (iter : core.ops.range.Range Std.Usize) (self : ledger.Ledger)
  (most : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, most1) => ledger.Ledger.headroom_loop.body self iter1 most1)
    (iter, most)

/-- [nilas::ledger::{nilas::ledger::Ledger}::headroom]:
    Source: 'nilas/src/ledger.rs' -/
def _root_.nilas.ledger.Ledger.headroom
  (self : ledger.Ledger) (budget : Std.U32) : Result Std.U32 := do
  let most ←
    ledger.Ledger.headroom_loop { start := 0#usize, «end» := 128#usize } self
      0#u64
  let i ← lift (UScalar.cast .U64 budget)
  let i1 ← i <<< 32#i32
  let i2 ← i1 - most
  let i3 ← i2 >>> 32#i32
  ok (UScalar.cast .U32 i3)

/-- [nilas::ledger::{nilas::ledger::Ledger}::spend]: loop body 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop_body]
def _root_.nilas.ledger.Ledger.spend_loop0.body
  (self : ledger.Ledger) (cost : Array Std.U64 128#usize) (limit : Std.U64)
  (held : Std.U64) (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (ledger.Ledger
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, fits))
  | some j =>
    let i ← Array.index_usize self.sums j
    let i1 ← i + held
    let i2 ← Array.index_usize cost j
    let i3 ← i1 + i2
    if i3 > limit
    then ok (cont (iter1, false))
    else ok (cont (iter1, fits))

/-- [nilas::ledger::{nilas::ledger::Ledger}::spend]: loop 0:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop]
def _root_.nilas.ledger.Ledger.spend_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ledger.Ledger)
  (cost : Array Std.U64 128#usize) (limit : Std.U64) (held : Std.U64)
  (fits : Bool) :
  Result (ledger.Ledger × Bool)
  := do
  loop
    (fun (iter1, fits1) => ledger.Ledger.spend_loop0.body self cost limit held
      iter1 fits1)
    (iter, fits)

/-- [nilas::ledger::{nilas::ledger::Ledger}::spend]: loop body 1:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop_body]
def _root_.nilas.ledger.Ledger.spend_loop1.body
  (cost : Array Std.U64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (self : ledger.Ledger) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ledger.Ledger)
    ledger.Ledger)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← Array.index_usize cost j
    let i1 ← Array.index_usize self.sums j
    let i2 ← i1 + i
    let a ← Array.update self.sums j i2
    ok (cont (iter1, { sums := a }))

/-- [nilas::ledger::{nilas::ledger::Ledger}::spend]: loop 1:
    Source: 'nilas/src/ledger.rs' -/
@[rust_loop]
def _root_.nilas.ledger.Ledger.spend_loop1
  (iter : core.ops.range.Range Std.Usize) (self : ledger.Ledger)
  (cost : Array Std.U64 128#usize) :
  Result ledger.Ledger
  := do
  loop
    (fun (iter1, self1) => ledger.Ledger.spend_loop1.body cost iter1 self1)
    (iter, self)

/-- [nilas::ledger::{nilas::ledger::Ledger}::spend]:
    Source: 'nilas/src/ledger.rs' -/
def _root_.nilas.ledger.Ledger.spend
  (self : ledger.Ledger) (c : Array Std.U32 256#usize) («open» : Std.U32)
  (budget : Std.U32) :
  Result (Bool × ledger.Ledger)
  := do
  let cost ← ledger.charge c
  let i ← lift (UScalar.cast .U64 budget)
  let limit ← i <<< 32#i32
  let i1 ← lift (UScalar.cast .U64 «open»)
  let i2 ← suite.WORST * i1
  let held ← i2 <<< 32#i32
  let (self1, fits) ←
    ledger.Ledger.spend_loop0 { start := 0#usize, «end» := 128#usize } self
      cost limit held true
  if fits
  then
    let self2 ←
      ledger.Ledger.spend_loop1 { start := 0#usize, «end» := 128#usize } self1
        cost
    ok (true, self2)
  else ok (false, self1)

/-- [nilas::ledger::{impl core::clone::Clone for nilas::ledger::Ledger}::clone]:
    Source: 'nilas/src/ledger.rs' -/
def _root_.nilas.ledger.Ledger.Insts.CoreCloneClone.clone
  (self : ledger.Ledger) : Result ledger.Ledger := do
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.sums
  ok { sums := a }

/-- Trait implementation: [nilas::ledger::{impl core::clone::Clone for nilas::ledger::Ledger}]
    Source: 'nilas/src/ledger.rs' -/
@[reducible]
def _root_.nilas.ledger.Ledger.Insts.CoreCloneClone : core.clone.Clone ledger.Ledger := {
  clone := ledger.Ledger.Insts.CoreCloneClone.clone
}

end nilas
