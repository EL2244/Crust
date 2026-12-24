-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FreshetStored.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : freshet.Ext]

/-- [freshet::stored::CHECK]
    Source: 'freshet/src/stored.rs' -/
@[global_simps, irreducible] def _root_.freshet.stored.CHECK : Std.Usize := 32#usize

/-- [freshet::stored::check]:
    Source: 'freshet/src/stored.rs' -/
def _root_.freshet.stored.check (body : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        116#u8, 111#u8, 114#u8, 101#u8, 100#u8
        ]))
  nilas.hash.g s body stored.CHECK

/-- [freshet::stored::whole]: loop body 0:
    Source: 'freshet/src/stored.rs' -/
@[rust_loop_body]
def _root_.freshet.stored.whole_loop.body
  (bytes : Slice Std.U8) (len : Std.Usize) (due : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) due k
    let i1 ← len + k
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (i ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [freshet::stored::whole]: loop 0:
    Source: 'freshet/src/stored.rs' -/
@[rust_loop]
def _root_.freshet.stored.whole_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (len : Std.Usize) (due : alloc.vec.Vec Std.U8) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => stored.whole_loop.body bytes len due iter1
      differ1)
    (iter, differ)

/-- [freshet::stored::whole]:
    Source: 'freshet/src/stored.rs' -/
def _root_.freshet.stored.whole (bytes : Slice Std.U8) (len : Std.Usize) : Result Bool := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := len }
  let due ← stored.check s
  let differ ←
    stored.whole_loop { start := 0#usize, «end» := stored.CHECK } bytes len due
      0#u8
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) due
  ct.open core.core.marker.CopyBool (differ = 0#u8)

/-- [freshet::stored::sealed]:
    Source: 'freshet/src/stored.rs' -/
def _root_.freshet.stored.sealed
  (fresh : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let last ← stored.check fresh
  let i := Slice.len fresh
  let i1 ← i + stored.CHECK
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 fresh
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let s := alloc.vec.Vec.deref last
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) last
  ok (deref_mut_back1 v4)

/-- [freshet::stored::seal]:
    Source: 'freshet/src/stored.rs' -/
def _root_.freshet.stored.seal
  (done1 : prepare.party.Finished) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) done1.holding
  let s := alloc.vec.Vec.deref v
  stored.sealed s

/-- [freshet::stored::load]:
    Source: 'freshet/src/stored.rs' -/
def _root_.freshet.stored.load
  (table1 : table.Table) (me : Std.Usize) (bytes : Slice Std.U8) :
  Result (core.result.Result holding.Holding Abort)
  := do
  let i := Slice.len bytes
  if i < stored.CHECK
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - stored.CHECK
    let b ← stored.whole bytes i2
    if b
    then
      let i3 := Slice.len bytes
      let i4 ← i3 - stored.CHECK
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := i4 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let r ← holding.Holding.load table1 z
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 ← holding.Holding.impl.me val
        if i5 = me
        then ok (core.result.Result.Ok val)
        else ok (core.result.Result.Err Abort.Members)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          holding.Holding (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Malformed)

end freshet
