-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MldsaListed.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::listed::MOST]
    Source: 'common/mldsa/src/listed.rs' -/
@[global_simps, irreducible] def _root_.mldsa.listed.MOST : Std.U32 := 96#u32

/-- [mldsa::listed::ends]: loop body 0:
    Source: 'common/mldsa/src/listed.rs' -/
@[rust_loop_body]
def _root_.mldsa.listed.ends_loop.body
  (row : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some j =>
    let i ← Array.index_usize row j
    if i = 0#u32
    then let n1 ← n + 1#u32
         ok (cont (iter1, n1))
    else
      let i1 ← Array.index_usize row j
      if i1 = 1023#u32
      then let n1 ← n + 1#u32
           ok (cont (iter1, n1))
      else ok (cont (iter1, n))

/-- [mldsa::listed::ends]: loop 0:
    Source: 'common/mldsa/src/listed.rs' -/
@[rust_loop]
def _root_.mldsa.listed.ends_loop
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U32 256#usize)
  (n : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, n1) => listed.ends_loop.body row iter1 n1)
    (iter, n)

/-- [mldsa::listed::ends]:
    Source: 'common/mldsa/src/listed.rs' -/
@[reducible]
def _root_.mldsa.listed.ends (row : Array Std.U32 256#usize) : Result Std.U32 := do
  listed.ends_loop { start := 0#usize, «end» := 256#usize } row 0#u32

/-- [mldsa::listed::filled]: loop body 0:
    Source: 'common/mldsa/src/listed.rs' -/
@[rust_loop_body]
def _root_.mldsa.listed.filled_loop.body
  (pk : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some r =>
    let i ← 320#usize * r
    let i1 ← 32#usize + i
    let a ← encode.unpack pk i1 10#u32
    let i2 ← listed.ends a
    let n1 ← n + i2
    ok (cont (iter1, n1))

/-- [mldsa::listed::filled]: loop 0:
    Source: 'common/mldsa/src/listed.rs' -/
@[rust_loop]
def _root_.mldsa.listed.filled_loop
  (iter : core.ops.range.Range Std.Usize) (pk : Slice Std.U8) (n : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, n1) => listed.filled_loop.body pk iter1 n1)
    (iter, n)

/-- [mldsa::listed::filled]:
    Source: 'common/mldsa/src/listed.rs' -/
def _root_.mldsa.listed.filled (set : params.Set) (pk : Slice Std.U8) : Result Bool := do
  let i := Slice.len pk
  let i1 ← params.Set.pk_len set
  if i != i1
  then ok false
  else
    let p ← params.Set.params set
    let n ← listed.filled_loop { start := 0#usize, «end» := p.k } pk 0#u32
    ok (n <= listed.MOST)

end mldsa
