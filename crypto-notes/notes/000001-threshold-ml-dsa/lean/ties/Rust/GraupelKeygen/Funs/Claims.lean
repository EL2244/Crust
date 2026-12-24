-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.GraupelCoreSrcTable
import Rust.GraupelKeygen.Funs.GraupelFheSrcDealer
import Rust.GraupelKeygen.Funs.Layout
import Rust.GraupelKeygen.Funs.Projection
import Rust.GraupelKeygen.Funs.Upload
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
import Rust.GraupelKeygen.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::claims::BARE_AT]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.claims.BARE_AT : Result Std.Usize := do
  let i ← draws.places.SECRETS
  i + 2#usize

/-- [graupel_keygen::claims::COIN]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.COIN : Std.Usize := 12#usize

/-- [graupel_keygen::claims::ON_T]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.ON_T : Std.Usize := 6#usize

/-- [graupel_keygen::claims::ON_SHARES_EACH]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.ON_SHARES_EACH : Std.Usize := 10#usize

/-- [graupel_keygen::claims::TIE_PRIMES]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.TIE_PRIMES : Std.Usize := 3#usize

/-- [graupel_keygen::claims::ON_SHARES]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.claims.ON_SHARES : Result Std.Usize :=
  graupel_fhe.opening.LIMBS * claims.ON_SHARES_EACH

/-- [graupel_keygen::claims::RUN]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.RUN : Std.Usize := 5#usize

/-- [graupel_keygen::claims::RUN_VALUES]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.RUN_VALUES : Std.Usize := 243#usize

/-- [graupel_keygen::claims::RUNS]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.RUNS : Std.Usize := 4#usize

/-- [graupel_keygen::claims::ROW]
    Source: 'graupel/keygen/src/claims.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.claims.ROW : Std.Usize := 256#usize

/-- [graupel_keygen::claims::numbers]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.numbers_loop.body
  (iter : core.ops.range.Range Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i + 1#u8
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::numbers]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.numbers_loop
  (iter : core.ops.range.Range Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => claims.numbers_loop.body iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::numbers]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.numbers (count : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← count % 256#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← lift (UScalar.cast .U8 count)
  claims.numbers_loop { start := 0#u8, «end» := i1 } out

/-- [graupel_keygen::claims::primes]: loop body 0:
    Source: 'core/src/macros/mod.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.primes_loop.body
  (rows : Slice graupel_fhe.table.Row) (r : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let r1 ← Slice.index_usize rows r
  match r1.kind with
  | graupel_fhe.table.RowKind.SigningKey => let r2 ← r + 1#usize
                                            ok (cont r2)
  | graupel_fhe.table.RowKind.Zero => let r2 ← r + 1#usize
                                      ok (cont r2)
  | graupel_fhe.table.RowKind.Lock => let r2 ← r + 1#usize
                                      ok (cont r2)
  | graupel_fhe.table.RowKind.Relinearize => ok (done r)
  | graupel_fhe.table.RowKind.ToOpening => let r2 ← r + 1#usize
                                           ok (cont r2)
  | graupel_fhe.table.RowKind.Rotate16 => let r2 ← r + 1#usize
                                          ok (cont r2)
  | graupel_fhe.table.RowKind.Frobenius => let r2 ← r + 1#usize
                                           ok (cont r2)
  | graupel_fhe.table.RowKind.InvertZeta5 => let r2 ← r + 1#usize
                                             ok (cont r2)
  | graupel_fhe.table.RowKind.RotateSource => let r2 ← r + 1#usize
                                              ok (cont r2)
  | graupel_fhe.table.RowKind.Zeta11Source => let r2 ← r + 1#usize
                                              ok (cont r2)
  | graupel_fhe.table.RowKind.InvertSource => let r2 ← r + 1#usize
                                              ok (cont r2)
  | graupel_fhe.table.RowKind.Seed => let r2 ← r + 1#usize
                                      ok (cont r2)
  | graupel_fhe.table.RowKind.ConjugateKey => let r2 ← r + 1#usize
                                              ok (cont r2)
  | graupel_fhe.table.RowKind.Gamma => let r2 ← r + 1#usize
                                       ok (cont r2)

/-- [graupel_keygen::claims::primes]: loop 0:
    Source: 'core/src/macros/mod.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.primes_loop
  (rows : Slice graupel_fhe.table.Row) (r : Std.Usize) : Result Std.Usize := do
  loop
    (fun r1 => claims.primes_loop.body rows r1)
    r

/-- [graupel_keygen::claims::primes]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.primes
  (rows : Slice graupel_fhe.table.Row) : Result (alloc.vec.Vec Std.U64) := do
  let r ← claims.primes_loop rows 0#usize
  let r1 ← Slice.index_usize rows r
  alloc.vec.CloneVec.clone core.clone.CloneU64 r1.primes

/-- [graupel_keygen::claims::digits]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digits_loop.body
  (p : Std.U64) (d : Std.Usize) (power : Std.U64) :
  Result (ControlFlow (Std.Usize × Std.U64) Std.Usize)
  := do
  if power < p
  then let d1 ← d + 1#usize
       let power1 ← 3#u64 * power
       ok (cont (d1, power1))
  else ok (done d)

/-- [graupel_keygen::claims::digits]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digits_loop
  (p : Std.U64) (d : Std.Usize) (power : Std.U64) : Result Std.Usize := do
  loop
    (fun (d1, power1) => claims.digits_loop.body p d1 power1)
    (d, power)

/-- [graupel_keygen::claims::digits]:
    Source: 'graupel/keygen/src/claims.rs' -/
@[reducible]
def _root_.graupel_keygen.claims.digits (p : Std.U64) : Result Std.Usize := do
  claims.digits_loop p 0#usize 1#u64

/-- [graupel_keygen::claims::on_rows]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.on_rows (p : Std.U64) : Result Std.Usize := do
  let i ← 1#u64 <<< 27#i32
  if p < i
  then ok 6#usize
  else ok 5#usize

/-- [graupel_keygen::claims::add]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.add_loop.body
  (prime : Std.U64) (on_shares : Bool) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec upload.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    upload.Claim)) (alloc.vec.Vec upload.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ←
      alloc.vec.Vec.push out ({ prime, digits := i, on_shares } : upload.Claim)
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::add]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.add_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec upload.Claim)
  (prime : Std.U64) (on_shares : Bool) (i : Std.Usize) :
  Result (alloc.vec.Vec upload.Claim)
  := do
  loop
    (fun (iter1, out1) => claims.add_loop.body prime on_shares i iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::add]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.add
  (out : alloc.vec.Vec upload.Claim) (prime : Std.U64) (count : Std.Usize)
  (on_shares : Bool) :
  Result (alloc.vec.Vec upload.Claim)
  := do
  let i ← claims.digits prime
  claims.add_loop { start := 0#usize, «end» := count } out prime on_shares i

/-- [graupel_keygen::claims::claims]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.claims_loop0.body
  (chain : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec upload.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    upload.Claim)) (alloc.vec.Vec upload.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) chain
        i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) chain
        i
    let i3 ← claims.on_rows i2
    let out1 ← claims.add out i1 i3 false
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::claims]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.claims_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec upload.Claim)
  (chain : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec upload.Claim)
  := do
  loop
    (fun (iter1, out1) => claims.claims_loop0.body chain iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::claims]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.claims_loop1.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec upload.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    upload.Claim)) (alloc.vec.Vec upload.Claim))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let out1 ← claims.add out i1 claims.ON_SHARES_EACH true
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::claims]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.claims_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec upload.Claim) :
  Result (alloc.vec.Vec upload.Claim)
  := do
  loop
    (fun (iter1, out1) => claims.claims_loop1.body iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::claims]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.claims : Result (alloc.vec.Vec upload.Claim) := do
  let v ← ext.rows_in_order
  let s := alloc.vec.Vec.deref v
  let chain ← claims.primes s
  let i := alloc.vec.Vec.len chain
  let out ←
    claims.claims_loop0 { start := 0#usize, «end» := i } (alloc.vec.Vec.new
      upload.Claim) chain
  let i1 ← graupel.fips.Q
  let out1 ← claims.add out i1 claims.ON_T false
  claims.claims_loop1 { start := 0#usize, «end» := graupel_fhe.opening.LIMBS }
    out1

/-- [graupel_keygen::claims::digit_counts]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digit_counts_loop.body
  (all : alloc.vec.Vec upload.Claim) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        all c
    let out1 ← alloc.vec.Vec.push out c1.digits
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::digit_counts]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digit_counts_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec upload.Claim)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => claims.digit_counts_loop.body all iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::digit_counts]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.digit_counts : Result (alloc.vec.Vec Std.Usize) := do
  let all ← claims.claims
  let i := alloc.vec.Vec.len all
  claims.digit_counts_loop { start := 0#usize, «end» := i } all
    (alloc.vec.Vec.new Std.Usize)

/-- [graupel_keygen::claims::digits_of]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digits_of_loop.body
  (claims1 : Slice upload.Claim) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let c1 ← Slice.index_usize claims1 c
    let sum1 ← sum + c1.digits
    ok (cont (iter1, sum1))

/-- [graupel_keygen::claims::digits_of]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digits_of_loop
  (iter : core.ops.range.Range Std.Usize) (claims1 : Slice upload.Claim)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => claims.digits_of_loop.body claims1 iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::claims::digits_of]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.digits_of (claims1 : Slice upload.Claim) : Result Std.Usize := do
  let i := Slice.len claims1
  claims.digits_of_loop { start := 0#usize, «end» := i } claims1 0#usize

/-- [graupel_keygen::claims::group]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.group
  (seed : Bool) (number : Std.Usize) (filled : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  if seed
  then
    let i ← draws.places.LONG_GROUPS + number
    ok (Array.make 2#usize [ i, 0#usize ])
  else
    let i ← filled / draws.places.MAIN
    let i1 ← filled % draws.places.MAIN
    let i2 ← i1 / draws.places.OPENING
    ok (Array.make 2#usize [ i, i2 ])

/-- [graupel_keygen::claims::groups]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.groups_loop.body
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (filled : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let seed : Bool ←
      match r1.kind with
      | graupel_fhe.table.RowKind.SigningKey => ok false
      | graupel_fhe.table.RowKind.Zero => ok false
      | graupel_fhe.table.RowKind.Lock => ok false
      | graupel_fhe.table.RowKind.Relinearize => ok false
      | graupel_fhe.table.RowKind.ToOpening => ok false
      | graupel_fhe.table.RowKind.Rotate16 => ok false
      | graupel_fhe.table.RowKind.Frobenius => ok false
      | graupel_fhe.table.RowKind.InvertZeta5 => ok false
      | graupel_fhe.table.RowKind.RotateSource => ok false
      | graupel_fhe.table.RowKind.Zeta11Source => ok false
      | graupel_fhe.table.RowKind.InvertSource => ok false
      | graupel_fhe.table.RowKind.Seed => ok true
      | graupel_fhe.table.RowKind.ConjugateKey => ok false
      | graupel_fhe.table.RowKind.Gamma => ok false
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let a ← claims.group seed r2.number filled
    let out1 ← alloc.vec.Vec.push out a
    let i ←
      if seed
      then ok 0#usize
      else
        do
        let r3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            graupel_fhe.table.Row) rows r
        ok r3.count
    let filled1 ← filled + i
    ok (cont (iter1, out1, filled1))

/-- [graupel_keygen::claims::groups]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.groups_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (filled : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1, filled1) => claims.groups_loop.body rows iter1 out1
      filled1)
    (iter, out, filled)

/-- [graupel_keygen::claims::groups]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.groups : Result (alloc.vec.Vec (Array Std.Usize 2#usize)) := do
  let rows ← ext.rows_in_order
  let i := alloc.vec.Vec.len rows
  claims.groups_loop { start := 0#usize, «end» := i } rows (alloc.vec.Vec.new
    (Array Std.Usize 2#usize)) 0#usize

/-- [graupel_keygen::claims::{graupel_keygen::claims::Public}::coin]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Public.coin
  (self : claims.Public) (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← claims.COIN * k
  let i1 ← k + 1#usize
  let i2 ← claims.COIN * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fp) self.omega { start := i, «end» := i2 }

/-- [graupel_keygen::claims::times]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.times
  (a : Std.U64) (b : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let i ← a * b
  i % p

/-- [graupel_keygen::claims::dot]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.dot_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← i1 * i2
    let i4 ← sum + i3
    let sum1 ← i4 % p
    ok (cont (iter1, sum1))

/-- [graupel_keygen::claims::dot]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (p : Std.U64) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => claims.dot_loop.body a b p iter1 sum1)
    (iter, sum)

/-- [graupel_keygen::claims::dot]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.dot
  (a : Slice Std.U64) (b : Slice Std.U64) (p : Std.U64) : Result Std.U64 := do
  let i := Slice.len a
  claims.dot_loop { start := 0#usize, «end» := i } a b p 0#u64

/-- [graupel_keygen::claims::reduced]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.reduced_loop.body
  (x : Slice Std.I64) (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.hcast .I64 p)
    let i3 ← core.num.I64.rem_euclid i1 i2
    let i4 ← lift (IScalar.hcast .U64 i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::reduced]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64) (p : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => claims.reduced_loop.body x p iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::reduced]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.reduced
  (x : Slice Std.I64) (p : Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len x
  claims.reduced_loop { start := 0#usize, «end» := i1 } x p out

/-- [graupel_keygen::claims::reduced_wide]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.reduced_wide_loop.body
  (x : Slice Std.I128) (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (UScalar.hcast .I64 p)
    let i4 ← core.num.I64.rem_euclid i2 i3
    let i5 ← lift (IScalar.hcast .U64 i4)
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::reduced_wide]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.reduced_wide_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I128) (p : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => claims.reduced_wide_loop.body x p iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::reduced_wide]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.reduced_wide
  (x : Slice Std.I128) (p : Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len x
  claims.reduced_wide_loop { start := 0#usize, «end» := i1 } x p out

/-- [graupel_keygen::claims::limb]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.limb
  (found : Option (Array (alloc.vec.Vec Std.U32) 2#usize))
  (bytes : Slice Std.U8) (seed : Slice Std.U8) (row : graupel_fhe.table.Row)
  (prime : Std.U64) (p : Std.U64) :
  Result (Option (Array (alloc.vec.Vec Std.U32) 2#usize))
  := do
  if prime != p
  then ok found
  else
    let r ← graupel.wire.read bytes row.count p
    match r with
    | core.result.Result.Ok c0 =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) c0
      let s := alloc.vec.Vec.deref v
      let v1 ← upload.narrow s
      let z ← upload.half seed row p
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) z
      let s1 := alloc.vec.Vec.deref v2
      let v3 ← upload.narrow s1
      ok (some (Array.make 2#usize [ v1, v3 ]))
    | core.result.Result.Err _ => fail panic

/-- [graupel_keygen::claims::limbs]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.limbs_loop0_loop0.body
  (table : Slice Std.U8) (rows : Slice graupel_fhe.table.Row) (p : Std.U64)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (halves : Option (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Option
    (Array (alloc.vec.Vec Std.U32) 2#usize))) (Std.Usize × (Option (Array
    (alloc.vec.Vec Std.U32) 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», halves))
  | some i =>
    let r1 ← Slice.index_usize rows r
    let r2 ← Slice.index_usize rows r
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        r2.primes i
    let i2 ← graupel.wire.length r1.count i1
    let «end» ← «at» + i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) table { start := «at», «end» }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) table
        { «end» := graupel.table.SEED }
    let r3 ← Slice.index_usize rows r
    let r4 ← Slice.index_usize rows r
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        r4.primes i
    let halves1 ← claims.limb halves s s1 r3 i3 p
    ok (cont (iter1, «end», halves1))

/-- [graupel_keygen::claims::limbs]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.limbs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U8)
  (rows : Slice graupel_fhe.table.Row) (p : Std.U64) («at» : Std.Usize)
  (r : Std.Usize) (halves : Option (Array (alloc.vec.Vec Std.U32) 2#usize)) :
  Result (Std.Usize × (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  := do
  loop
    (fun (iter1, at1, halves1) => claims.limbs_loop0_loop0.body table rows p r
      iter1 at1 halves1)
    (iter, «at», halves)

/-- [graupel_keygen::claims::limbs]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.limbs_loop0.body
  (table : Slice Std.U8) (rows : Slice graupel_fhe.table.Row) (p : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Array (alloc.vec.Vec Std.U32) 2#usize))) × Std.Usize)
    (alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let r1 ← Slice.index_usize rows r
    let i := alloc.vec.Vec.len r1.primes
    let (at1, halves) ←
      claims.limbs_loop0_loop0 { start := 0#usize, «end» := i } table rows p
        «at» r none
    let out1 ← alloc.vec.Vec.push out halves
    ok (cont (iter1, out1, at1))

/-- [graupel_keygen::claims::limbs]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.limbs_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U8)
  (rows : Slice graupel_fhe.table.Row) (p : Std.U64)
  (out : alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  := do
  loop
    (fun (iter1, out1, at1) => claims.limbs_loop0.body table rows p iter1 out1
      at1)
    (iter, out, «at»)

/-- [graupel_keygen::claims::limbs]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.limbs
  (table : Slice Std.U8) (rows : Slice graupel_fhe.table.Row) (p : Std.U64) :
  Result (alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  := do
  let i := Slice.len rows
  let out :=
    alloc.vec.Vec.with_capacity (Option (Array (alloc.vec.Vec Std.U32)
      2#usize)) i
  let i1 := Slice.len rows
  claims.limbs_loop0 { start := 0#usize, «end» := i1 } table rows p out
    graupel.table.SEED

/-- [graupel_keygen::claims::held]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.held_loop0.body
  (groups : Slice (Array Std.Usize 2#usize))
  (halves : Slice (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (iter : core.ops.range.Range Std.Usize) (held : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some r =>
    let o1 ← Slice.index_usize halves r
    let b := core.option.Option.is_some o1
    let a ← Slice.index_usize groups r
    let i ← Array.index_usize a 0#usize
    let (b1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) held
        i
    let held1 := index_mut_back (b1 || b)
    ok (cont (iter1, held1))

/-- [graupel_keygen::claims::held]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.held_loop0
  (iter : core.ops.range.Range Std.Usize)
  (groups : Slice (Array Std.Usize 2#usize))
  (halves : Slice (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (held : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, held1) => claims.held_loop0.body groups halves iter1 held1)
    (iter, held)

/-- [graupel_keygen::claims::held]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.held_loop1.body
  (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let i1 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let i2 ← draws.places.GROUPS
    let (b, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) held
        i2
    let held1 := index_mut_back (b || (i1 = p))
    ok (cont (iter1, held1))

/-- [graupel_keygen::claims::held]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.held_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Std.U64)
  (held : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, held1) => claims.held_loop1.body p iter1 held1)
    (iter, held)

/-- [graupel_keygen::claims::held]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.held
  (groups : Slice (Array Std.Usize 2#usize))
  (halves : Slice (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (p : Std.U64) :
  Result (alloc.vec.Vec Bool)
  := do
  let i ← draws.places.GROUPS
  let i1 ← i + 1#usize
  let held ← alloc.vec.from_elem core.clone.CloneBool false i1
  let i2 := Slice.len groups
  let held1 ←
    claims.held_loop0 { start := 0#usize, «end» := i2 } groups halves held
  claims.held_loop1 { start := 0#usize, «end» := claims.TIE_PRIMES } p held1

/-- [graupel_keygen::claims::count]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.count_loop.body
  (held : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some b =>
    let b1 ← Slice.index_usize held b
    let i ← lift (UScalar.cast_fromBool .Usize b1)
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [graupel_keygen::claims::count]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.count_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Bool)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => claims.count_loop.body held iter1 count1)
    (iter, count)

/-- [graupel_keygen::claims::count]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.count (held : Slice Bool) : Result Std.Usize := do
  let i := Slice.len held
  claims.count_loop { start := 0#usize, «end» := i } held 0#usize

/-- [graupel_keygen::claims::spaced]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.spaced_loop.body
  (held : Slice Bool) (drawn : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (alpha : alloc.vec.Vec Std.U64)
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done alpha)
  | some b =>
    let b1 ← Slice.index_usize held b
    if b1
    then
      let i ← Slice.index_usize drawn next
      let alpha1 ← alloc.vec.Vec.push alpha i
      let b2 ← Slice.index_usize held b
      let i1 ← lift (UScalar.cast_fromBool .Usize b2)
      let next1 ← next + i1
      ok (cont (iter1, alpha1, next1))
    else
      let alpha1 ← alloc.vec.Vec.push alpha 0#u64
      let b2 ← Slice.index_usize held b
      let i ← lift (UScalar.cast_fromBool .Usize b2)
      let next1 ← next + i
      ok (cont (iter1, alpha1, next1))

/-- [graupel_keygen::claims::spaced]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.spaced_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Bool)
  (drawn : Slice Std.U64) (alpha : alloc.vec.Vec Std.U64) (next : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, alpha1, next1) => claims.spaced_loop.body held drawn iter1
      alpha1 next1)
    (iter, alpha, next)

/-- [graupel_keygen::claims::spaced]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.spaced
  (held : Slice Bool) (drawn : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len held
  let alpha := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len held
  claims.spaced_loop { start := 0#usize, «end» := i1 } held drawn alpha 0#usize

/-- [graupel_keygen::claims::on_secrets]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.on_secrets_loop.body
  (v : alloc.vec.Vec Std.U64) (eta : Slice Std.U64) (tie : Std.U64)
  (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let i ← Slice.index_usize eta k
    let tie1 ← claims.times tie i p
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v k
    let i2 ← 1#u64 <<< 24#i32
    let i3 ← i2 % p
    let i4 ← claims.times tie1 i3 p
    let i5 ← i1 + i4
    let on_gamma ← i5 % p
    let i6 ← lift (UScalar.cast_fromBool .Usize (k > 0#usize))
    let i7 ← Array.index_usize upload.GAMMA_WEIGHT i6
    let i8 ← lift (IScalar.hcast .U64 i7)
    let i9 ← i8 % p
    let i10 ← claims.times tie1 i9 p
    let i11 ← p - i10
    let on_a ← i11 % p
    let r ← draws.places.BARE_GAMMA
    let i12 ← claims.BARE_AT
    let i13 ← i12 + r.start
    let i14 ← i13 + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights i14
    let weights1 := index_mut_back on_gamma
    let r1 ← draws.places.A
    let i15 ← r1.start + k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights1 i15
    let weights2 := index_mut_back1 on_a
    ok (cont (iter1, weights2))

/-- [graupel_keygen::claims::on_secrets]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.on_secrets_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (eta : Slice Std.U64) (tie : Std.U64) (p : Std.U64)
  (weights : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, weights1) => claims.on_secrets_loop.body v eta tie p iter1
      weights1)
    (iter, weights)

/-- [graupel_keygen::claims::on_secrets]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.on_secrets
  (pulled : graupel_fhe.adjoint.Weights) (eta : Slice Std.U64) (tie : Std.U64)
  (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let weights ← alloc.vec.from_elem core.clone.CloneU64 0#u64 layout.LONG_MASKS
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights draws.places.SK
  let s1 := alloc.vec.Vec.deref pulled.main
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  let weights1 := index_mut_back s2
  let r ← draws.places.SK2
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights1 r
  let s4 := alloc.vec.Vec.deref pulled.square
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s4
  let weights2 := index_mut_back1 s5
  let r1 ← draws.places.OK
  let (s6, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights2 r1
  let s7 := alloc.vec.Vec.deref pulled.opening
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s6 s7
  let weights3 := index_mut_back2 s8
  let r2 ← draws.places.G
  let (s9, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights3 r2
  let s10 := alloc.vec.Vec.deref pulled.lock_keys
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s9 s10
  let weights4 := index_mut_back3 s11
  let r3 ← draws.places.G_OK
  let (s12, index_mut_back4) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights4 r3
  let s13 := alloc.vec.Vec.deref pulled.lock_products
  let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s12 s13
  let weights5 := index_mut_back4 s14
  let r4 ← draws.places.S
  let (s15, index_mut_back5) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights5 r4
  let s16 := alloc.vec.Vec.deref pulled.signing
  let s17 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s15 s16
  let weights6 := index_mut_back5 s17
  claims.on_secrets_loop { start := 0#usize, «end» := draws.places.GAMMA }
    pulled.gamma eta tie p weights6

/-- [graupel_keygen::claims::on_masks]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.on_masks_loop0.body
  (alpha : Slice Std.U64) (beta : Slice Std.U64) (p : Std.U64)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let i1 ← i / draws.places.PROJECTION
    let i2 ← Slice.index_usize alpha i1
    let i3 ← i % draws.places.PROJECTION
    let i4 ← Slice.index_usize beta i3
    let i5 ← claims.times i2 i4 p
    let i6 ← first + i
    let s ← Slice.update weights i6 i5
    ok (cont (iter1, s))

/-- [graupel_keygen::claims::on_masks]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.on_masks_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U64)
  (alpha : Slice Std.U64) (beta : Slice Std.U64) (p : Std.U64)
  (first : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, weights1) => claims.on_masks_loop0.body alpha beta p first
      iter1 weights1)
    (iter, weights)

/-- [graupel_keygen::claims::on_masks]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.on_masks_loop1.body
  (p : Std.U64) (high : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let i ← high - draws.places.PROJECTION
    let i1 ← i + k
    let i2 ← Slice.index_usize weights i1
    let i3 ← projection.HIGH
    let i4 ← lift (IScalar.hcast .U64 i3)
    let i5 ← claims.times i2 i4 p
    let i6 ← high + k
    let s ← Slice.update weights i6 i5
    ok (cont (iter1, s))

/-- [graupel_keygen::claims::on_masks]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.on_masks_loop1
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U64)
  (p : Std.U64) (high : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, weights1) => claims.on_masks_loop1.body p high iter1 weights1)
    (iter, weights)

/-- [graupel_keygen::claims::on_masks]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.on_masks
  (weights : Slice Std.U64) (alpha : Slice Std.U64) (beta : Slice Std.U64)
  (p : Std.U64) :
  Result (Slice Std.U64)
  := do
  let r ← draws.places.BARE_M
  let i ← claims.BARE_AT
  let first ← i + r.start
  let r1 ← draws.places.BARE_M
  let i1 ← claims.BARE_AT
  let i2 ← i1 + r1.end
  let high ← i2 - draws.places.PROJECTION
  let i3 ← draws.places.GROUPS
  let i4 ← i3 + 1#usize
  let i5 ← i4 * draws.places.PROJECTION
  let weights1 ←
    claims.on_masks_loop0 { start := 0#usize, «end» := i5 } weights alpha beta
      p first
  claims.on_masks_loop1 { start := 0#usize, «end» := draws.places.PROJECTION }
    weights1 p high

/-- [graupel_keygen::claims::columns]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.columns_loop.body
  (a : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize))) (alloc.vec.Vec (Array (Array Std.U32
    256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some column =>
    let a1 := Array.repeat 256#usize 0#u32
    let unit := Array.repeat 5#usize a1
    let a2 := Array.repeat 256#usize 0#u32
    let image := Array.repeat 6#usize a2
    let (a3, index_mut_back) ← Array.index_mut_usize unit column
    let a4 ← Array.update a3 0#usize 1#u32
    let unit1 := index_mut_back a4
    let s ← lift (Array.to_slice unit1)
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut image)
    let s2 ← mldsa.ring.Matrix.times a s s1
    let image1 := to_slice_mut_back s2
    let out1 ← alloc.vec.Vec.push out image1
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::columns]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.columns_loop
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (out : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, out1) => claims.columns_loop.body a iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::columns]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.columns
  (rho : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let a ← graupel.hash.matrix rho
  let i ← graupel.fips.LEN_L
  let i1 ← i / claims.ROW
  claims.columns_loop { start := 0#usize, «end» := i1 } a (alloc.vec.Vec.new
    (Array (Array Std.U32 256#usize) 6#usize))

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::new]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.Tables.new_loop.body
  (all : alloc.vec.Vec upload.Claim) (iter : core.ops.range.Range Std.Usize)
  (starts : alloc.vec.Vec Std.Usize) (last : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.U64) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        all c
    let starts1 ←
      if c1.prime != last
      then alloc.vec.Vec.push starts c
      else ok starts
    let c2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        all c
    ok (cont (iter1, starts1, c2.prime))

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::new]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.Tables.new_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec upload.Claim)
  (starts : alloc.vec.Vec Std.Usize) (last : Std.U64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, starts1, last1) => claims.Tables.new_loop.body all iter1
      starts1 last1)
    (iter, starts, last)

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::new]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Tables.new
  (rho : Array Std.U8 32#usize) : Result claims.Tables := do
  let all ← claims.claims
  let i := alloc.vec.Vec.len all
  let starts ←
    claims.Tables.new_loop { start := 0#usize, «end» := i } all
      (alloc.vec.Vec.new Std.Usize) 0#u64
  let i1 := alloc.vec.Vec.len all
  let starts1 ← alloc.vec.Vec.push starts i1
  let rows ← ext.rows_in_order
  let groups ← claims.groups
  let adjoint ← ext.adjoint
  let v ← claims.columns rho
  ok { all, starts := starts1, rows, groups, adjoint, columns := v }

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::halves]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Tables.halves
  (self : claims.Tables) («public» : claims.Public) (c : Std.Usize) :
  Result (alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  := do
  let i := alloc.vec.Vec.len self.all
  let i1 ← claims.ON_SHARES
  let i2 ← i - i1
  let i3 ← i2 - claims.ON_T
  if c < i3
  then
    let s := alloc.vec.Vec.deref «public».table
    let s1 := alloc.vec.Vec.deref self.rows
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        self.all c
    claims.limbs s s1 c1.prime
  else ok (alloc.vec.Vec.new (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::on_rows]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.Tables.on_rows_loop.body
  (v : alloc.vec.Vec Std.I128) (p : Std.U64) (alpha : alloc.vec.Vec Std.U64)
  (beta : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (total : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some b =>
    let i ← b * draws.places.PROJECTION
    let i1 ← b + 1#usize
    let i2 ← i1 * draws.places.PROJECTION
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I128)
        v { start := i, «end» := i2 }
    let projected ← claims.reduced_wide s p
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) alpha
        b
    let s1 := alloc.vec.Vec.deref projected
    let i4 ← claims.dot beta s1 p
    let i5 ← claims.times i3 i4 p
    let total1 ← total + i5
    ok (cont (iter1, total1))

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::on_rows]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.Tables.on_rows_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  (p : Std.U64) (alpha : alloc.vec.Vec Std.U64) (beta : Slice Std.U64)
  (total : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, total1) => claims.Tables.on_rows_loop.body v p alpha beta
      iter1 total1)
    (iter, total)

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::on_rows]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Tables.on_rows
  (self : claims.Tables) («public» : claims.Public)
  (pi : projection.Projection)
  (halves : Slice (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (c : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.U64)
  := do
  let c1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
      self.all c
  let s := alloc.vec.Vec.deref self.groups
  let held ← claims.held s halves c1.prime
  let s1 := alloc.vec.Vec.deref held
  let count ← claims.count s1
  let s2 ← claims.Public.coin «public» 2#usize
  let i ← count + draws.places.PROJECTION
  let drawn ← hash.claim_weights «public».sid s2 c i c1.prime
  let s3 := alloc.vec.Vec.deref held
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) drawn
  let s4 := alloc.vec.Vec.deref v
  let alpha ← claims.spaced s3 s4
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) drawn
  let beta ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U64) v1 { start := count }
  let v2 ← projection.Projection.transposed pi beta draws.places.MAIN
  let s5 := alloc.vec.Vec.deref v2
  let eta ← claims.reduced s5 c1.prime
  let s6 := alloc.vec.Vec.deref eta
  let s7 := alloc.vec.Vec.deref self.rows
  let s8 := alloc.vec.Vec.deref self.groups
  let s9 := alloc.vec.Vec.deref alpha
  let pulled ← ext.pull_back self.adjoint c1.prime s6 s7 s8 halves s9
  let s10 := alloc.vec.Vec.deref eta
  let i1 ← draws.places.GROUPS
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) alpha
      i1
  let weights ← claims.on_secrets pulled s10 i2 c1.prime
  let (s11, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
  let s12 := alloc.vec.Vec.deref alpha
  let s13 ← claims.on_masks s11 s12 beta c1.prime
  let total ← c1.prime - pulled.constant
  let i3 ← draws.places.GROUPS
  let i4 ← i3 + 1#usize
  let weights1 := deref_mut_back s13
  let total1 ←
    claims.Tables.on_rows_loop { start := 0#usize, «end» := i4 }
      «public».projected c1.prime alpha beta total
  let i5 ← total1 % c1.prime
  ok (weights1, i5)

/-- [graupel_keygen::claims::on_shares]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.on_shares
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (first : Std.Usize) (k : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.Usize)
  := do
  let limb ← k / claims.ON_SHARES_EACH
  let i ← first + k
  let i1 ← Array.index_usize graupel_fhe.opening.PRIMES limb
  let z ← hash.claim_weights sid coin i draws.places.OPENING i1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  ok (v1, limb)

/-- [graupel_keygen::claims::shifted]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.shifted
  (entry : Array Std.U32 256#usize) (i : Std.Usize) (j : Std.Usize) :
  Result Std.U64
  := do
  if i >= j
  then
    let i1 ← i - j
    let i2 ← Array.index_usize entry i1
    ok (UScalar.cast .U64 i2)
  else
    let i1 ← claims.ROW + i
    let i2 ← i1 - j
    let i3 ← Array.index_usize entry i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← graupel.fips.Q
    i5 - i4

/-- [graupel_keygen::claims::on_t]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.on_t_loop0_loop0.body
  (columns : Slice (Array (Array Std.U32 256#usize) 6#usize))
  (beta : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some ri =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) beta
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v ri
    let i1 ← «at» / claims.ROW
    let i2 ← ri / claims.ROW
    let a ← Slice.index_usize columns i1
    let a1 ← Array.index_usize a i2
    let i3 ← ri % claims.ROW
    let i4 ← «at» % claims.ROW
    let i5 ← claims.shifted a1 i3 i4
    let i6 ← i * i5
    let sum1 ← sum + i6
    ok (cont (iter1, sum1))

/-- [graupel_keygen::claims::on_t]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.on_t_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (Array (Array Std.U32 256#usize) 6#usize))
  (beta : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) («at» : Std.Usize)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => claims.on_t_loop0_loop0.body columns beta «at» iter1
      sum1)
    (iter, sum)

/-- [graupel_keygen::claims::on_t]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.on_t_loop0.body
  (columns : Slice (Array (Array Std.U32 256#usize) 6#usize))
  (beta : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some «at» =>
    let i ← graupel.fips.LEN_K
    let sum ←
      claims.on_t_loop0_loop0 { start := 0#usize, «end» := i } columns beta
        «at» 0#u64
    let i1 ← graupel.fips.Q
    let sum1 ← sum % i1
    let r ← draws.places.S
    let i2 ← r.start + «at»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights i2
    let weights1 := index_mut_back sum1
    ok (cont (iter1, weights1))

/-- [graupel_keygen::claims::on_t]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.on_t_loop0
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (Array (Array Std.U32 256#usize) 6#usize))
  (beta : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (weights : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, weights1) => claims.on_t_loop0.body columns beta iter1
      weights1)
    (iter, weights)

/-- [graupel_keygen::claims::on_t]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.on_t
  («public» : claims.Public)
  (columns : Slice (Array (Array Std.U32 256#usize) 6#usize)) (c : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.U64)
  := do
  let s ← claims.Public.coin «public» 2#usize
  let i ← graupel.fips.LEN_K
  let i1 ← graupel.fips.Q
  let beta ← hash.claim_weights «public».sid s c i i1
  let weights ← alloc.vec.from_elem core.clone.CloneU64 0#u64 layout.LONG_MASKS
  let i2 ← graupel.fips.LEN_L
  let weights1 ←
    claims.on_t_loop0 { start := 0#usize, «end» := i2 } columns beta weights
  let r ← draws.places.S
  let i3 ← graupel.fips.LEN_L
  let i4 ← r.start + i3
  let r1 ← draws.places.S
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) weights1 { r1 with start := i4 }
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) beta
  let s2 := alloc.vec.Vec.deref v
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
  let weights2 := index_mut_back s3
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) beta
  let s4 := alloc.vec.Vec.deref v1
  let s5 := alloc.vec.Vec.deref «public».t
  let v2 ← upload.widen s5
  let s6 := alloc.vec.Vec.deref v2
  let i5 ← graupel.fips.Q
  let i6 ← claims.dot s4 s6 i5
  ok (weights2, i6)

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::drawn]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Tables.drawn
  (self : claims.Tables) («public» : claims.Public)
  (pi : projection.Projection)
  (halves : Slice (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (c : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.U64)
  := do
  let i := alloc.vec.Vec.len self.all
  let i1 ← claims.ON_SHARES
  let on_shares_from ← i - i1
  let i2 ← on_shares_from - claims.ON_T
  if c < i2
  then claims.Tables.on_rows self «public» pi halves c
  else
    if c < on_shares_from
    then let s := alloc.vec.Vec.deref self.columns
         claims.on_t «public» s c
    else
      let weights ←
        alloc.vec.from_elem core.clone.CloneU64 0#u64 layout.LONG_MASKS
      let k ← c - on_shares_from
      let r ← draws.places.OK
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) weights r
      let s1 ← claims.Public.coin «public» 2#usize
      let (v, _) ← claims.on_shares «public».sid s1 on_shares_from k
      let s2 := alloc.vec.Vec.deref v
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
      let weights1 := index_mut_back s3
      ok (weights1, 0#u64)

/-- [graupel_keygen::claims::raised]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.raised
  (weight : Std.U64) (claim : upload.Claim) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 claim.digits)
  let i1 ← core.num.I64.pow 3#i64 i
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← i2 - 1#u64
  let half ← i3 / 2#u64
  let i4 ← claim.prime / 2#u64
  let i5 ←
    if weight > i4
    then do
         let i6 ← half + weight
         i6 - claim.prime
    else half + weight
  ok (UScalar.cast .U32 i5)

/-- [graupel_keygen::claims::add_value]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.add_value_loop.body
  (value : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U64) (rest : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.Usize) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some run =>
    let i ← run * claims.RUN_VALUES
    let i1 ← rest % claims.RUN_VALUES
    let «at» ← i + i1
    let i2 ← Slice.index_usize sums «at»
    let i3 ← moulin_core.field.Fp.value value
    let i4 ← lift (core.num.U64.wrapping_add i2 i3)
    let s ← Slice.update sums «at» i4
    let rest1 ← rest / claims.RUN_VALUES
    ok (cont (iter1, s, rest1))

/-- [graupel_keygen::claims::add_value]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.add_value_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (value : moulin_core.field.Fp) (rest : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1, rest1) => claims.add_value_loop.body value iter1 sums1
      rest1)
    (iter, sums, rest)

/-- [graupel_keygen::claims::add_value]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.add_value
  (sums : Slice Std.U64) (weight : Std.U64) (claim : upload.Claim)
  (value : moulin_core.field.Fp) :
  Result (Slice Std.U64)
  := do
  if weight != 0#u64
  then
    let i ← claims.raised weight claim
    let rest ← lift (UScalar.cast .Usize i)
    claims.add_value_loop { start := 0#usize, «end» := claims.RUNS } sums value
      rest
  else ok sums

/-- [graupel_keygen::claims::digit]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.digit (run : Std.Usize) (k : Std.Usize) : Result Std.I64 := do
  let i ← k % claims.RUN
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← core.num.I64.pow 3#i64 i1
  let i3 ← lift (IScalar.hcast .Usize i2)
  let i4 ← run / i3
  let i5 ← i4 % 3#usize
  let i6 ← lift (UScalar.hcast .I64 i5)
  i6 - 1#i64

/-- [graupel_keygen::claims::digit_sums]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digit_sums_loop0.body
  (claim : upload.Claim) (weights : Slice Std.U64)
  (values : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i1 ← Slice.index_usize weights i
    let f ← Slice.index_usize values i
    let s1 ← claims.add_value s i1 claim f
    let v1 := deref_mut_back1 s1
    let sums1 := deref_mut_back v1
    ok (cont (iter1, sums1))

/-- [graupel_keygen::claims::digit_sums]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digit_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (claim : upload.Claim)
  (weights : Slice Std.U64) (values : Slice moulin_core.field.Fp)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => claims.digit_sums_loop0.body claim weights values
      iter1 sums1)
    (iter, sums)

/-- [graupel_keygen::claims::digit_sums]: loop body 2:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digit_sums_loop1_loop0.body
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) out k
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i ← k / claims.RUN
    let i1 ← i * claims.RUN_VALUES
    let i2 ← i1 + v
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i2
    let f1 ← moulin_core.field.Fp.reduce i3
    let i4 ← claims.digit v k
    let f2 ← moulin_core.field.Fp.from_i64 i4
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) out k
    let out1 := index_mut_back f4
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::digit_sums]: loop 2:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digit_sums_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (out : alloc.vec.Vec moulin_core.field.Fp) (k : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => claims.digit_sums_loop1_loop0.body sums k iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::digit_sums]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digit_sums_loop1.body
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let out1 ←
      claims.digit_sums_loop1_loop0
        { start := 0#usize, «end» := claims.RUN_VALUES } sums out k
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::digit_sums]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digit_sums_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => claims.digit_sums_loop1.body sums iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::digit_sums]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.digit_sums
  (claim : upload.Claim) (weights : Slice Std.U64)
  (values : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let i ← claims.RUNS * claims.RUN_VALUES
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len weights
  let sums1 ←
    claims.digit_sums_loop0 { start := 0#usize, «end» := i1 } claim weights
      values sums
  let out ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO claim.digits
  claims.digit_sums_loop1 { start := 0#usize, «end» := claim.digits } sums1 out

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::sums]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.Tables.sums_loop.body
  (v : alloc.vec.Vec upload.Claim) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec graupel_fhe.table.Row)
  (v3 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : graupel_fhe.adjoint.Adjoint)
  (v4 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  («public» : claims.Public) (pi : projection.Projection)
  (values : Slice moulin_core.field.Fp)
  (halves : alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (totals : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.U64)) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, totals))
  | some c =>
    let s := alloc.vec.Vec.deref halves
    let (weights, total) ←
      claims.Tables.drawn
        {
          all := v,
          starts := v1,
          rows := v2,
          groups := v3,
          adjoint := a,
          columns := v4
        } «public» pi s c
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        v c
    let s1 := alloc.vec.Vec.deref weights
    let v5 ← claims.digit_sums c1 s1 values
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v6
    let sums1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes sums s3
    let totals1 ← alloc.vec.Vec.push totals total
    ok (cont (iter1, sums1, totals1))

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::sums]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.Tables.sums_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec upload.Claim)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec graupel_fhe.table.Row)
  (v3 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : graupel_fhe.adjoint.Adjoint)
  (v4 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  («public» : claims.Public) (pi : projection.Projection)
  (values : Slice moulin_core.field.Fp)
  (sums : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (totals : alloc.vec.Vec Std.U64)
  (halves : alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize))) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1, totals1) => claims.Tables.sums_loop.body v v1 v2 v3 a
      v4 «public» pi values halves iter1 sums1 totals1)
    (iter, sums, totals)

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::sums]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Tables.sums
  (self : claims.Tables) («public» : claims.Public)
  (pi : projection.Projection) (values : Slice moulin_core.field.Fp)
  (j : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.U64))
  := do
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp draws.places.DIGITS
  let sums ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts j
  let halves ← claims.Tables.halves self «public» i
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts j
  let i2 ← j + 1#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i2
  claims.Tables.sums_loop { start := i1, «end» := i3 } self.all self.starts
    self.rows self.groups self.adjoint self.columns «public» pi values sums
    (alloc.vec.Vec.new Std.U64) halves

/-- [graupel_keygen::claims::add_factor]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.add_factor_loop.body
  (sums : Slice moulin_core.field.F3) (iter : core.ops.range.Range Std.Usize)
  (factor : moulin_core.field.F3) (rest : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.F3
    × Std.Usize) moulin_core.field.F3)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factor)
  | some run =>
    let i ← run * claims.RUN_VALUES
    let i1 ← rest % claims.RUN_VALUES
    let i2 ← i + i1
    let f ← Slice.index_usize sums i2
    let factor1 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add factor f
    let rest1 ← rest / claims.RUN_VALUES
    ok (cont (iter1, factor1, rest1))

/-- [graupel_keygen::claims::add_factor]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.add_factor_loop
  (iter : core.ops.range.Range Std.Usize) (factor : moulin_core.field.F3)
  (sums : Slice moulin_core.field.F3) (rest : Std.Usize) :
  Result moulin_core.field.F3
  := do
  loop
    (fun (iter1, factor1, rest1) => claims.add_factor_loop.body sums iter1
      factor1 rest1)
    (iter, factor, rest)

/-- [graupel_keygen::claims::add_factor]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.add_factor
  (factor : moulin_core.field.F3) (weight : Std.U64) (claim : upload.Claim)
  (sums : Slice moulin_core.field.F3) :
  Result moulin_core.field.F3
  := do
  if weight != 0#u64
  then
    let i ← claims.raised weight claim
    let rest ← lift (UScalar.cast .Usize i)
    claims.add_factor_loop { start := 0#usize, «end» := claims.RUNS } factor
      sums rest
  else ok factor

/-- [graupel_keygen::claims::add_factors]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.add_factors_loop0_loop0.body
  (forms : Slice moulin_core.field.F3) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some v =>
    let i ← k / claims.RUN
    let i1 ← i * claims.RUN_VALUES
    let «at» ← i1 + v
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) sums «at»
    let f1 ← Slice.index_usize forms k
    let i2 ← claims.digit v k
    let f2 ← moulin_core.field.Fp.from_i64 i2
    let f3 ← moulin_core.field.F3.scale f1 f2
    let f4 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add f f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) sums «at»
    let sums1 := index_mut_back f4
    ok (cont (iter1, sums1))

/-- [graupel_keygen::claims::add_factors]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.add_factors_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (forms : Slice moulin_core.field.F3)
  (sums : alloc.vec.Vec moulin_core.field.F3) (k : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, sums1) => claims.add_factors_loop0_loop0.body forms k iter1
      sums1)
    (iter, sums)

/-- [graupel_keygen::claims::add_factors]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.add_factors_loop0.body
  (forms : Slice moulin_core.field.F3) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let sums1 ←
      claims.add_factors_loop0_loop0
        { start := 0#usize, «end» := claims.RUN_VALUES } forms sums k
    ok (cont (iter1, sums1))

/-- [graupel_keygen::claims::add_factors]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.add_factors_loop0
  (iter : core.ops.range.Range Std.Usize) (forms : Slice moulin_core.field.F3)
  (sums : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, sums1) => claims.add_factors_loop0.body forms iter1 sums1)
    (iter, sums)

/-- [graupel_keygen::claims::add_factors]: loop body 2:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.add_factors_loop1.body
  (i : Std.U64) (i1 : Std.Usize) (b : Bool) (weights : Slice Std.U64)
  (sums : alloc.vec.Vec moulin_core.field.F3)
  (iter : core.ops.range.Range Std.Usize)
  (factors : Slice moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.F3)) (Slice moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i2 =>
    let f ← Slice.index_usize factors i2
    let i3 ← Slice.index_usize weights i2
    let s := alloc.vec.Vec.deref sums
    let f1 ←
      claims.add_factor f i3 { prime := i, digits := i1, on_shares := b } s
    let s1 ← Slice.update factors i2 f1
    ok (cont (iter1, s1))

/-- [graupel_keygen::claims::add_factors]: loop 2:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.add_factors_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (i1 : Std.Usize)
  (b : Bool) (weights : Slice Std.U64) (factors : Slice moulin_core.field.F3)
  (sums : alloc.vec.Vec moulin_core.field.F3) :
  Result (Slice moulin_core.field.F3)
  := do
  loop
    (fun (iter1, factors1) => claims.add_factors_loop1.body i i1 b weights sums
      iter1 factors1)
    (iter, factors)

/-- [graupel_keygen::claims::add_factors]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.add_factors
  (claim : upload.Claim) (weights : Slice Std.U64)
  (forms : Slice moulin_core.field.F3) (factors : Slice moulin_core.field.F3) :
  Result (Slice moulin_core.field.F3)
  := do
  let i ← claims.RUNS * claims.RUN_VALUES
  let sums ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO i
  let sums1 ←
    claims.add_factors_loop0 { start := 0#usize, «end» := claim.digits } forms
      sums
  let i1 := Slice.len weights
  claims.add_factors_loop1 { start := 0#usize, «end» := i1 } claim.prime
    claim.digits claim.on_shares weights factors sums1

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::factors]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.Tables.factors_loop.body
  (v : alloc.vec.Vec upload.Claim) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec graupel_fhe.table.Row)
  (v3 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : graupel_fhe.adjoint.Adjoint)
  (v4 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  («public» : claims.Public) (pi : projection.Projection)
  (forms : Slice moulin_core.field.F3)
  (halves : alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec moulin_core.field.F3) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3) × Std.Usize) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let claim ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        v c
    let s := alloc.vec.Vec.deref halves
    let (weights, _) ←
      claims.Tables.drawn
        {
          all := v,
          starts := v1,
          rows := v2,
          groups := v3,
          adjoint := a,
          columns := v4
        } «public» pi s c
    let s1 := alloc.vec.Vec.deref weights
    let i ← first + claim.digits
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.F3) forms { start := first, «end» := i }
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s4 ← claims.add_factors claim s1 s2 s3
    let first1 ← first + claim.digits
    let sums1 := deref_mut_back s4
    ok (cont (iter1, sums1, first1))

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::factors]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.Tables.factors_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec upload.Claim)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec graupel_fhe.table.Row)
  (v3 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a : graupel_fhe.adjoint.Adjoint)
  (v4 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  («public» : claims.Public) (pi : projection.Projection)
  (forms : Slice moulin_core.field.F3)
  (sums : alloc.vec.Vec moulin_core.field.F3) (first : Std.Usize)
  (halves : alloc.vec.Vec (Option (Array (alloc.vec.Vec Std.U32) 2#usize))) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, sums1, first1) => claims.Tables.factors_loop.body v v1 v2 v3 a
      v4 «public» pi forms halves iter1 sums1 first1)
    (iter, sums, first)

/-- [graupel_keygen::claims::{graupel_keygen::claims::Tables}::factors]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.Tables.factors
  (self : claims.Tables) («public» : claims.Public)
  (pi : projection.Projection) (forms : Slice moulin_core.field.F3)
  (j : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  let sums ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO layout.LONG_MASKS
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts j
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      upload.Claim) self.all { «end» := i }
  let first ← claims.digits_of s
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts j
  let halves ← claims.Tables.halves self «public» i1
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts j
  let i3 ← j + 1#usize
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.starts i3
  claims.Tables.factors_loop { start := i2, «end» := i4 } self.all self.starts
    self.rows self.groups self.adjoint self.columns «public» pi forms sums
    first halves

/-- [graupel_keygen::claims::all_sums]: loop body 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.all_sums_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec moulin_core.field.Fp)
  (a1 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.I128)
  (pi : projection.Projection) (values : Slice moulin_core.field.Fp)
  (v4 : alloc.vec.Vec upload.Claim) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec graupel_fhe.table.Row)
  (v7 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a2 : graupel_fhe.adjoint.Adjoint)
  (v8 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec ((moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec Std.U64)))) (alloc.vec.Vec ((moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let p ←
      claims.Tables.sums
        {
          all := v4,
          starts := v5,
          rows := v6,
          groups := v7,
          adjoint := a2,
          columns := v8
        }
        {
          sid := a,
          omega := v,
          rho := a1,
          table := v1,
          t := v2,
          projected := v3
        } pi values j
    let all1 ← alloc.vec.Vec.push all p
    ok (cont (iter1, all1))

/-- [graupel_keygen::claims::all_sums]: loop 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.all_sums_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (a1 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.I128) (pi : projection.Projection)
  (values : Slice moulin_core.field.Fp) (v4 : alloc.vec.Vec upload.Claim)
  (v5 : alloc.vec.Vec Std.Usize) (v6 : alloc.vec.Vec graupel_fhe.table.Row)
  (v7 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a2 : graupel_fhe.adjoint.Adjoint)
  (v8 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (all : alloc.vec.Vec ((moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64))) :
  Result (alloc.vec.Vec ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, all1) => claims.all_sums_loop.body a v a1 v1 v2 v3 pi values
      v4 v5 v6 v7 a2 v8 iter1 all1)
    (iter, all)

/-- [graupel_keygen::claims::all_sums]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.all_sums
  («public» : claims.Public) (pi : projection.Projection)
  (values : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64)))
  := do
  let tables ← claims.Tables.new «public».rho
  let i := alloc.vec.Vec.len tables.starts
  let i1 ← i - 1#usize
  let all :=
    alloc.vec.Vec.with_capacity ((moulin_core.secret.Secret (alloc.vec.Vec
      moulin_core.field.Fp)) × (alloc.vec.Vec Std.U64)) i1
  let i2 := alloc.vec.Vec.len tables.starts
  let i3 ← i2 - 1#usize
  claims.all_sums_loop { start := 0#usize, «end» := i3 } «public».sid
    «public».omega «public».rho «public».table «public».t «public».projected pi
    values tables.all tables.starts tables.rows tables.groups tables.adjoint
    tables.columns all

/-- [graupel_keygen::claims::all_factors]: loop body 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.all_factors_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec moulin_core.field.Fp)
  (a1 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.I128)
  (pi : projection.Projection) (forms : Slice moulin_core.field.F3)
  (v4 : alloc.vec.Vec upload.Claim) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec graupel_fhe.table.Row)
  (v7 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a2 : graupel_fhe.adjoint.Adjoint)
  (v8 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.F3))) (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let v9 ←
      claims.Tables.factors
        {
          all := v4,
          starts := v5,
          rows := v6,
          groups := v7,
          adjoint := a2,
          columns := v8
        }
        {
          sid := a,
          omega := v,
          rho := a1,
          table := v1,
          t := v2,
          projected := v3
        } pi forms j
    let all1 ← alloc.vec.Vec.push all v9
    ok (cont (iter1, all1))

/-- [graupel_keygen::claims::all_factors]: loop 0:
    Source: 'graupel/keygen/src/parallel.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.all_factors_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (a1 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.I128) (pi : projection.Projection)
  (forms : Slice moulin_core.field.F3) (v4 : alloc.vec.Vec upload.Claim)
  (v5 : alloc.vec.Vec Std.Usize) (v6 : alloc.vec.Vec graupel_fhe.table.Row)
  (v7 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (a2 : graupel_fhe.adjoint.Adjoint)
  (v8 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (all : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3))
  := do
  loop
    (fun (iter1, all1) => claims.all_factors_loop.body a v a1 v1 v2 v3 pi forms
      v4 v5 v6 v7 a2 v8 iter1 all1)
    (iter, all)

/-- [graupel_keygen::claims::all_factors]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.all_factors
  («public» : claims.Public) (pi : projection.Projection)
  (forms : Slice moulin_core.field.F3) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.F3))
  := do
  let tables ← claims.Tables.new «public».rho
  let i := alloc.vec.Vec.len tables.starts
  let i1 ← i - 1#usize
  let all :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec moulin_core.field.F3) i1
  let i2 := alloc.vec.Vec.len tables.starts
  let i3 ← i2 - 1#usize
  claims.all_factors_loop { start := 0#usize, «end» := i3 } «public».sid
    «public».omega «public».rho «public».table «public».t «public».projected pi
    forms tables.all tables.starts tables.rows tables.groups tables.adjoint
    tables.columns all

/-- [graupel_keygen::claims::joined]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.joined_loop.body
  (p : Std.U64) (sums : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← 3#u64 * x
    let i1 := Slice.len sums
    let i2 ← i1 - 1#usize
    let i3 ← i2 - k
    let f ← Slice.index_usize sums i3
    let i4 ← moulin_core.field.Fp.centred f
    let i5 ← lift (UScalar.hcast .I64 p)
    let i6 ← core.num.I64.rem_euclid i4 i5
    let i7 ← lift (IScalar.hcast .U64 i6)
    let i8 ← i + i7
    let x1 ← i8 % p
    ok (cont (iter1, x1))

/-- [graupel_keygen::claims::joined]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.joined_loop
  (iter : core.ops.range.Range Std.Usize) (p : Std.U64)
  (sums : Slice moulin_core.field.Fp) (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => claims.joined_loop.body p sums iter1 x1)
    (iter, x)

/-- [graupel_keygen::claims::joined]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.joined
  (claim : upload.Claim) (sums : Slice moulin_core.field.Fp) :
  Result Std.U64
  := do
  let i := Slice.len sums
  claims.joined_loop { start := 0#usize, «end» := i } claim.prime sums 0#u64

/-- [graupel_keygen::claims::digit_sums_hold]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digit_sums_hold_loop0.body
  (opened : Slice moulin_core.field.Fp) (bound : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some k =>
    let f ← Slice.index_usize opened k
    let i ← moulin_core.field.Fp.centred f
    let j ← lift (IScalar.cast .I128 i)
    if holds
    then let i1 ← j * j
         ok (cont (iter1, i1 <= bound))
    else ok (cont (iter1, false))

/-- [graupel_keygen::claims::digit_sums_hold]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digit_sums_hold_loop0
  (iter : core.ops.range.Range Std.Usize) (opened : Slice moulin_core.field.Fp)
  (bound : Std.I128) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => claims.digit_sums_hold_loop0.body opened bound
      iter1 holds1)
    (iter, holds)

/-- [graupel_keygen::claims::digit_sums_hold]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.digit_sums_hold_loop1.body
  (opened : Slice moulin_core.field.Fp) (totals : Slice Std.U64)
  (all : alloc.vec.Vec upload.Claim) (iter : core.ops.range.Range Std.Usize)
  (holds : Bool) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        all c
    let «end» ← «at» + c1.digits
    if holds
    then
      let c2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          upload.Claim) all c
      if c2.on_shares
      then ok (cont (iter1, true, «end»))
      else
        let c3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            upload.Claim) all c
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp)
            opened { start := «at», «end» }
        let i ← claims.joined c3 s
        let i1 ← Slice.index_usize totals c
        ok (cont (iter1, i = i1, «end»))
    else ok (cont (iter1, false, «end»))

/-- [graupel_keygen::claims::digit_sums_hold]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.digit_sums_hold_loop1
  (iter : core.ops.range.Range Std.Usize) (opened : Slice moulin_core.field.Fp)
  (totals : Slice Std.U64) (holds : Bool) (all : alloc.vec.Vec upload.Claim)
  («at» : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1, at1) => claims.digit_sums_hold_loop1.body opened
      totals all iter1 holds1 at1)
    (iter, holds, «at»)

/-- [graupel_keygen::claims::digit_sums_hold]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.digit_sums_hold
  (opened : Slice moulin_core.field.Fp) (totals : Slice Std.U64)
  (uploaders : Std.Usize) :
  Result Bool
  := do
  let i ← lift (UScalar.hcast .I128 uploaders)
  let i1 ← 183#i128 * i
  let bound ← i1 <<< 70#i32
  let i2 := Slice.len opened
  let holds ←
    claims.digit_sums_hold_loop0 { start := 0#usize, «end» := i2 } opened bound
      true
  let all ← claims.claims
  let i3 := alloc.vec.Vec.len all
  claims.digit_sums_hold_loop1 { start := 0#usize, «end» := i3 } opened totals
    holds all 0#usize

/-- [graupel_keygen::claims::listed]: loop body 2:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.listed_loop0_loop0_loop0.body
  (beta : alloc.vec.Vec Std.U64) (point : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) beta
        i
    let i2 ← Slice.index_usize point i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.U64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [graupel_keygen::claims::listed]: loop 2:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.listed_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (beta : alloc.vec.Vec Std.U64)
  (point : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => claims.listed_loop0_loop0_loop0.body beta point iter1
      sum1)
    (iter, sum)

/-- [graupel_keygen::claims::listed]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.listed_loop0_loop0.body
  (beta : alloc.vec.Vec Std.U64) (limb : Std.Usize) (point : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some run =>
    let i ← 32#usize * run
    let i1 ← run + 1#usize
    let i2 ← 32#usize * i1
    let sum1 ←
      claims.listed_loop0_loop0_loop0 { start := i, «end» := i2 } beta point
        sum
    let i3 ← lift (UScalar.hcast .I64 sum1)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
    let i4 ← Array.index_usize graupel_fhe.opening.PRIMES limb
    let z ← graupel_fhe.dealer.residues s i4
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        0#usize
    let sum2 ← lift (UScalar.cast .U64 i5)
    ok (cont (iter1, sum2))

/-- [graupel_keygen::claims::listed]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.listed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (beta : alloc.vec.Vec Std.U64)
  (limb : Std.Usize) (point : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => claims.listed_loop0_loop0.body beta limb point iter1
      sum1)
    (iter, sum)

/-- [graupel_keygen::claims::listed]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.listed_loop0.body
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (points : Slice Std.U32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (beta, limb) ← claims.on_shares sid coin first k
    let i ← claims.ON_SHARES
    let i1 ← draws.places.OPENING + i
    let i2 ← limb * i1
    let i3 ← limb + 1#usize
    let i4 ← claims.ON_SHARES
    let i5 ← draws.places.OPENING + i4
    let i6 ← i3 * i5
    let point ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) points { start := i2, «end» := i6 }
    let i7 ← draws.places.OPENING + k
    let i8 ← Slice.index_usize point i7
    let sum ← lift (UScalar.cast .U64 i8)
    let i9 ← draws.places.OPENING / 32#usize
    let sum1 ←
      claims.listed_loop0_loop0 { start := 0#usize, «end» := i9 } beta limb
        point sum
    let out1 ← alloc.vec.Vec.push out sum1
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::listed]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.listed_loop0
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (coin : Slice moulin_core.field.Fp) (points : Slice Std.U32)
  (first : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => claims.listed_loop0.body sid coin points first iter1
      out1)
    (iter, out)

/-- [graupel_keygen::claims::listed]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.listed
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (points : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let v ← claims.claims
  let i := alloc.vec.Vec.len v
  let i1 ← claims.ON_SHARES
  let first ← i - i1
  let i2 ← claims.ON_SHARES
  let out := alloc.vec.Vec.with_capacity Std.U64 i2
  let i3 ← claims.ON_SHARES
  claims.listed_loop0 { start := 0#usize, «end» := i3 } sid coin points first
    out

/-- [graupel_keygen::claims::weights_at]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.weights_at_loop.body
  (points : Slice Std.U8) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 6#usize))) (alloc.vec.Vec (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U8 x)
    let i2 ← Slice.index_usize points i
    let a ← graupel.sharing.lagrange points i1 i2
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [graupel_keygen::claims::weights_at]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.weights_at_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U8)
  (x : Std.Usize) (out : alloc.vec.Vec (Array Std.U64 6#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, out1) => claims.weights_at_loop.body points x iter1 out1)
    (iter, out)

/-- [graupel_keygen::claims::weights_at]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.weights_at
  (points : Slice Std.U8) (x : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 6#usize))
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 6#usize) i
  let i1 := Slice.len points
  claims.weights_at_loop { start := 0#usize, «end» := i1 } points x out

/-- [graupel_keygen::claims::fit_at]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.fit_at_loop0_loop0.body
  (lists : Slice Std.U64) (weights : alloc.vec.Vec (Array Std.U64 6#usize))
  (k : Std.Usize) (limb : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (value : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        6#usize)) weights i
    let i1 ← Array.index_usize a limb
    let i2 ← claims.ON_SHARES
    let i3 ← i * i2
    let i4 ← i3 + k
    let i5 ← Slice.index_usize lists i4
    let i6 ← i1 * i5
    let i7 ← value + i6
    let i8 ← Array.index_usize graupel_fhe.opening.PRIMES limb
    let value1 ← i7 % i8
    ok (cont (iter1, value1))

/-- [graupel_keygen::claims::fit_at]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.fit_at_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lists : Slice Std.U64)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) (k : Std.Usize)
  (limb : Std.Usize) (value : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, value1) => claims.fit_at_loop0_loop0.body lists weights k limb
      iter1 value1)
    (iter, value)

/-- [graupel_keygen::claims::fit_at]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.fit_at_loop0.body
  (points : Slice Std.U8) (lists : Slice Std.U64) (due : Slice Std.U64)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize))
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some k =>
    let limb ← k / claims.ON_SHARES_EACH
    let i := Slice.len points
    let value ←
      claims.fit_at_loop0_loop0 { start := 0#usize, «end» := i } lists weights
        k limb 0#u64
    if holds
    then let i1 ← Slice.index_usize due k
         ok (cont (iter1, value = i1))
    else ok (cont (iter1, false))

/-- [graupel_keygen::claims::fit_at]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.fit_at_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U8)
  (lists : Slice Std.U64) (due : Slice Std.U64)
  (weights : alloc.vec.Vec (Array Std.U64 6#usize)) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => claims.fit_at_loop0.body points lists due weights
      iter1 holds1)
    (iter, holds)

/-- [graupel_keygen::claims::fit_at]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.fit_at
  (points : Slice Std.U8) (x : Std.Usize) (lists : Slice Std.U64)
  (due : Slice Std.U64) :
  Result Bool
  := do
  let weights ← claims.weights_at points x
  let i ← claims.ON_SHARES
  claims.fit_at_loop0 { start := 0#usize, «end» := i } points lists due weights
    true

/-- [graupel_keygen::claims::shares_fit]: loop body 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.shares_fit_loop0.body
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (sums : Slice moulin_core.field.Fp) (opened_ok : Slice Std.I64)
  (all : alloc.vec.Vec upload.Claim) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (due : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done due)
  | some k =>
    let i ← first + k
    let claim ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice upload.Claim)
        all i
    let (beta, _) ← claims.on_shares sid coin first k
    let s := alloc.vec.Vec.deref beta
    let v ← claims.reduced opened_ok claim.prime
    let s1 := alloc.vec.Vec.deref v
    let opened ← claims.dot s s1 claim.prime
    let i1 ← «at» + claim.digits
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := «at», «end» := i1 }
    let i2 ← claims.joined claim s2
    let i3 ← i2 + claim.prime
    let i4 ← i3 - opened
    let i5 ← i4 % claim.prime
    let due1 ← alloc.vec.Vec.push due i5
    let at1 ← «at» + claim.digits
    ok (cont (iter1, at1, due1))

/-- [graupel_keygen::claims::shares_fit]: loop 0:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.shares_fit_loop0
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (coin : Slice moulin_core.field.Fp) (sums : Slice moulin_core.field.Fp)
  (opened_ok : Slice Std.I64) (all : alloc.vec.Vec upload.Claim)
  (first : Std.Usize) («at» : Std.Usize) (due : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, at1, due1) => claims.shares_fit_loop0.body sid coin sums
      opened_ok all first iter1 at1 due1)
    (iter, «at», due)

/-- [graupel_keygen::claims::shares_fit]: loop body 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.claims.shares_fit_loop1.body
  (lists : Slice Std.U64) (points : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some x =>
    if holds
    then
      let s := alloc.vec.Vec.deref points
      let i ← x + 1#usize
      let i1 ← claims.ON_SHARES
      let i2 ← x * i1
      let i3 ← x + 1#usize
      let i4 ← claims.ON_SHARES
      let i5 ← i3 * i4
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) lists
          { start := i2, «end» := i5 }
      let holds1 ← claims.fit_at s i lists s1
      ok (cont (iter1, holds1))
    else ok (cont (iter1, false))

/-- [graupel_keygen::claims::shares_fit]: loop 1:
    Source: 'graupel/keygen/src/claims.rs' -/
@[rust_loop]
def _root_.graupel_keygen.claims.shares_fit_loop1
  (iter : core.ops.range.Range Std.Usize) (lists : Slice Std.U64)
  (points : alloc.vec.Vec Std.U8) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => claims.shares_fit_loop1.body lists points iter1
      holds1)
    (iter, holds)

/-- [graupel_keygen::claims::shares_fit]:
    Source: 'graupel/keygen/src/claims.rs' -/
def _root_.graupel_keygen.claims.shares_fit
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (sums : Slice moulin_core.field.Fp) (opened_ok : Slice Std.I64)
  (lists : Slice Std.U64) (threshold : Std.Usize) :
  Result Bool
  := do
  let all ← claims.claims
  let i := Slice.len lists
  let i1 ← claims.ON_SHARES
  let parties ← i / i1
  let points ← claims.numbers threshold
  let i2 := alloc.vec.Vec.len all
  let i3 ← claims.ON_SHARES
  let first ← i2 - i3
  let i4 := Slice.len sums
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      upload.Claim) all { start := first }
  let i5 ← claims.digits_of s
  let «at» ← i4 - i5
  let i6 ← claims.ON_SHARES
  let due := alloc.vec.Vec.with_capacity Std.U64 i6
  let i7 ← claims.ON_SHARES
  let due1 ←
    claims.shares_fit_loop0 { start := 0#usize, «end» := i7 } sid coin sums
      opened_ok all first «at» due
  let s1 := alloc.vec.Vec.deref points
  let s2 := alloc.vec.Vec.deref due1
  let holds ← claims.fit_at s1 0#usize lists s2
  claims.shares_fit_loop1 { start := threshold, «end» := parties } lists points
    holds

end graupel_keygen
