-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.CoreSrcArrayMod
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::register::MODE]
    Source: 'aggregate/verify/src/register.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.register.MODE : Std.U64 := 3#u64

/-- [aggregate_verify::register::prefix]:
    Source: 'aggregate/verify/src/register.rs' -/
def _root_.aggregate_verify.register.prefix
  (par : Array Std.U64 7#usize) : Result (Array Std.U64 9#usize) := do
  let n ← Array.index_usize par 0#usize
  let nc ← Array.index_usize par 1#usize
  let t ← Array.index_usize par 2#usize
  let g ← Array.index_usize par 3#usize
  let cap_log ← Array.index_usize par 4#usize
  let arity_log ← Array.index_usize par 5#usize
  let level ← Array.index_usize par 6#usize
  ok
    (Array.make 9#usize [
      n, register.MODE, n, nc, t, g, cap_log, arity_log, level
      ])

/-- [aggregate_verify::register::first_repeat]: loop body 0:
    Source: 'aggregate/verify/src/register.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.register.first_repeat_loop.body
  {T : Type} (corecmpOrdInst : core.cmp.Ord T) (values : Slice T)
  (iter : core.ops.range.Range Std.Usize)
  (seen : alloc.collections.btree.map.BTreeMap T Std.Usize Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap T Std.Usize Global)) (Option
    (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some j =>
    let t ← Slice.index_usize values j
    let (o1, seen1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        corecmpOrdInst seen t j
    match o1 with
    | none => ok (cont (iter1, seen1))
    | some i => ok (done (some (i, j)))

/-- [aggregate_verify::register::first_repeat]: loop 0:
    Source: 'aggregate/verify/src/register.rs' -/
@[rust_loop]
def _root_.aggregate_verify.register.first_repeat_loop
  {T : Type} (corecmpOrdInst : core.cmp.Ord T)
  (iter : core.ops.range.Range Std.Usize) (values : Slice T)
  (seen : alloc.collections.btree.map.BTreeMap T Std.Usize Global) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, seen1) => register.first_repeat_loop.body corecmpOrdInst
      values iter1 seen1)
    (iter, seen)

/-- [aggregate_verify::register::first_repeat]:
    Source: 'aggregate/verify/src/register.rs' -/
def _root_.aggregate_verify.register.first_repeat
  {T : Type} (corecmpOrdInst : core.cmp.Ord T) (coremarkerCopyInst :
  core.marker.Copy T) (values : Slice T) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let seen ← alloc.collections.btree.map.BTreeMapKVGlobal.new T Std.Usize
  let i := Slice.len values
  register.first_repeat_loop corecmpOrdInst { start := 0#usize, «end» := i }
    values seen

/-- [aggregate_verify::register::duplicate]:
    Source: 'aggregate/verify/src/register.rs' -/
def _root_.aggregate_verify.register.duplicate
  (trs : Slice (Array Std.U8 64#usize)) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  register.first_repeat (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8)
    (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) trs

end aggregate_verify
