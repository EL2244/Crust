-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::prime::PRIME]
    Source: 'rime-earned/src/prime.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.prime.PRIME : Result Std.U32 := do let i ← 1#u32 <<< 20#i32
                                                          i - 3#u32

/-- [rime_earned::prime::P]
    Source: 'rime-earned/src/prime.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.prime.P : Result Std.U64 := do let i ← prime.PRIME
                                                      ok (UScalar.cast .U64 i)

/-- [rime_earned::prime::LOW]
    Source: 'rime-earned/src/prime.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.prime.LOW : Result Std.U64 := do let i ← 1#u64 <<< 20#i32
                                                        i - 1#u64

/-- [rime_earned::prime::fold]:
    Source: 'rime-earned/src/prime.rs' -/
def _root_.rime_earned.prime.fold (x : Std.U64) : Result Std.U64 := do
  let i ← x >>> 20#i32
  let i1 ← lift (core.num.U64.wrapping_mul i 3#u64)
  let i2 ← prime.LOW
  let i3 ← lift (x &&& i2)
  ok (core.num.U64.wrapping_add i1 i3)

/-- [rime_earned::prime::reduce]:
    Source: 'rime-earned/src/prime.rs' -/
def _root_.rime_earned.prime.reduce (x : Std.U64) : Result Std.U32 := do
  let i ← prime.fold x
  let i1 ← prime.fold i
  let i2 ← prime.fold i1
  let i3 ← prime.P
  let less ← lift (core.num.U64.wrapping_sub i2 i3)
  let i4 ← less >>> 63#i32
  let i5 ← core.hint.black_box i4
  let i6 ← core.num.U64.wrapping_neg i5
  let i7 ← prime.P
  let i8 ← lift (i7 &&& i6)
  let i9 ← lift (core.num.U64.wrapping_add less i8)
  ok (UScalar.cast .U32 i9)

/-- [rime_earned::prime::reduce_signed]:
    Source: 'rime-earned/src/prime.rs' -/
def _root_.rime_earned.prime.reduce_signed (x : Std.I64) : Result Std.U32 := do
  let i ← prime.P
  let i1 ← i <<< 42#i32
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← lift (core.num.I64.wrapping_add x i2)
  let i4 ← lift (IScalar.hcast .U64 i3)
  prime.reduce i4

/-- [rime_earned::prime::mul]:
    Source: 'rime-earned/src/prime.rs' -/
def _root_.rime_earned.prime.mul (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.convert.num.FromU64U32.from a)
  let i1 ← lift (core.convert.num.FromU64U32.from b)
  let i2 ← lift (core.num.U64.wrapping_mul i i1)
  prime.reduce i2

/-- [rime_earned::prime::inverse]: loop body 0:
    Source: 'rime-earned/src/prime.rs' -/
@[rust_loop_body]
def _root_.rime_earned.prime.inverse_loop.body
  (base : Std.U32) (e : Std.U64) (acc : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U64 × Std.U32) Std.U32)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let acc1 ← if i = 1#u64
               then prime.mul acc base
               else ok acc
    let base1 ← prime.mul base base
    let e1 ← e >>> 1#i32
    ok (cont (base1, e1, acc1))
  else ok (done acc)

/-- [rime_earned::prime::inverse]: loop 0:
    Source: 'rime-earned/src/prime.rs' -/
@[rust_loop]
def _root_.rime_earned.prime.inverse_loop
  (base : Std.U32) (e : Std.U64) (acc : Std.U32) : Result Std.U32 := do
  loop
    (fun (base1, e1, acc1) => prime.inverse_loop.body base1 e1 acc1)
    (base, e, acc)

/-- [rime_earned::prime::inverse]:
    Source: 'rime-earned/src/prime.rs' -/
def _root_.rime_earned.prime.inverse (x : Std.U32) : Result Std.U32 := do
  let i ← prime.P
  let e ← i - 2#u64
  prime.inverse_loop x e 1#u32

end rime_earned
