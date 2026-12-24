-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::place]: loop body 0:
    Source: 'prepared/src/desk/mod.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.place_loop.body
  {P : Type} (corecmpOrdInst : core.cmp.Ord P) (names : Slice P) (peer : P)
  (iter : core.ops.range.Range Std.Usize) (found : Option Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.U16))
    (Option Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let b := core.option.Option.is_none found
    if b
    then
      let t ← Slice.index_usize names i
      let b1 ← corecmpOrdInst.eqInst.partialEqInst.eq t peer
      if b1
      then
        let i1 ← lift (UScalar.cast .U16 i)
        let i2 ← i1 + 1#u16
        ok (cont (iter1, some i2))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [chain_prepared::desk::place]: loop 0:
    Source: 'prepared/src/desk/mod.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.place_loop
  {P : Type} (corecmpOrdInst : core.cmp.Ord P)
  (iter : core.ops.range.Range Std.Usize) (names : Slice P) (peer : P)
  (found : Option Std.U16) :
  Result (Option Std.U16)
  := do
  loop
    (fun (iter1, found1) => desk.place_loop.body corecmpOrdInst names peer
      iter1 found1)
    (iter, found)

/-- [chain_prepared::desk::place]:
    Source: 'prepared/src/desk/mod.rs' -/
def _root_.chain_prepared.desk.place
  {P : Type} (corecmpOrdInst : core.cmp.Ord P) (names : Slice P) (peer : P) :
  Result (Option Std.U16)
  := do
  let i := Slice.len names
  desk.place_loop corecmpOrdInst { start := 0#usize, «end» := i } names peer
    none

/-- [chain_prepared::desk::RECENT]
    Source: 'prepared/src/desk/mod.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.desk.RECENT : Std.Usize := 64#usize

end chain_prepared
