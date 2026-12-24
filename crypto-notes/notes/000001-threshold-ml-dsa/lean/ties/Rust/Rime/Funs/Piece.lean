-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Keycheck
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sample
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::piece::short]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.short
  (row : params.Row) («at» : Std.Usize) (x : arith.Pair) : Result Bool := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
      row.places «at»
  let b ← params.Suite.shaped row.suite
  if b
  then shaped.math.key_check row x
  else
    let b1 ← alloc.vec.Vec.is_empty Global row.bases
    if b1
    then keycheck.key_check row.level p.nb p.nom row.tilt row.off x
    else keycheck.worst_case_check row.level p.nb p.nom row.off row.filter x

/-- [rime::piece::tries]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.tries (row : params.Row) : Result Std.U8 := do
  if row.n = row.t
  then let b ← params.Suite.stock row.suite
       if b
       then ok 1#u8
       else ok 64#u8
  else ok 1#u8

/-- [rime::piece::keeps]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.keeps (row : params.Row) (e : arith.Pair) : Result Bool := do
  let scaled ← arith.zero row.level
  let p ← arith.add_scaled 1#i32 e scaled
  piece.short row 0#usize p

/-- [rime::piece::attempt]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.attempt
  (row : params.Row) (shape : gauss.Shape) (key : Slice Std.U8)
  (sid : Slice Std.U8) (c : Std.U16) (r : Std.U8) :
  Result ((wipe.Wiped arith.Pair) × Bool)
  := do
  let k ← wipe.cut 32#usize key 0#usize
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 112#u8, 105#u8, 101#u8, 99#u8, 101#u8 ]))
  let f ← frame.h row s
  let f1 ← frame.Framed.part f sid
  let f2 ← frame.Framed.word f1 c
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ r ]))
  let f3 ← frame.Framed.part f2 s1
  let label ← frame.Framed.public 64#usize f3
  let b ← params.Suite.stock row.suite
  if b
  then sample.bounded row.level k label
  else sample.gaussian row.level shape k frame.PIECE label

/-- [rime::piece::try_piece]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.try_piece
  (row : params.Row) (shape : gauss.Shape) (key : Slice Std.U8)
  (sid : Slice Std.U8) (c : Std.U16) (r : Std.U8) (tries : Std.U8) :
  Result ((Option (wipe.Wiped arith.Pair)) × Bool)
  := do
  let (e, good) ← piece.attempt row shape key sid c r
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then
    if tries = 1#u8
    then ok (some e, true)
    else
      let b1 ← piece.keeps row e
      let b2 ← ct.open core.core.marker.CopyBool b1
      if b2
      then ok (some e, true)
      else ok (none, false)
  else ok (none, true)

/-- [rime::piece::search]: loop body 0:
    Source: 'rime/src/piece.rs' -/
@[rust_loop_body]
def _root_.rime.piece.search_loop.body
  (row : params.Row) (shape : gauss.Shape) (key : Slice Std.U8)
  (sid : Slice Std.U8) (c : Std.U16) (tries : Std.U8)
  (iter : core.ops.range.Range Std.U8) (found : Option (wipe.Wiped arith.Pair))
  (ended : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (Option (wipe.Wiped
    arith.Pair)) × Bool) (Option (wipe.Wiped arith.Pair)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done found)
  | some r =>
    if ended
    then ok (cont (iter1, found, true))
    else
      let (e, «end») ← piece.try_piece row shape key sid c r tries
      ok (cont (iter1, e, «end»))

/-- [rime::piece::search]: loop 0:
    Source: 'rime/src/piece.rs' -/
@[rust_loop]
def _root_.rime.piece.search_loop
  (iter : core.ops.range.Range Std.U8) (row : params.Row) (shape : gauss.Shape)
  (key : Slice Std.U8) (sid : Slice Std.U8) (c : Std.U16) (tries : Std.U8)
  (found : Option (wipe.Wiped arith.Pair)) (ended : Bool) :
  Result (Option (wipe.Wiped arith.Pair))
  := do
  loop
    (fun (iter1, found1, ended1) => piece.search_loop.body row shape key sid c
      tries iter1 found1 ended1)
    (iter, found, ended)

/-- [rime::piece::search]:
    Source: 'rime/src/piece.rs' -/
@[reducible]
def _root_.rime.piece.search
  (row : params.Row) (shape : gauss.Shape) (key : Slice Std.U8)
  (sid : Slice Std.U8) (c : Std.U16) (tries : Std.U8) :
  Result (Option (wipe.Wiped arith.Pair))
  := do
  piece.search_loop { start := 0#u8, «end» := tries } row shape key sid c tries
    none false

/-- [rime::piece::piece]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.piece
  (row : params.Row) (shape : gauss.Shape) (seed : Slice Std.U8)
  (sid : Slice Std.U8) (c : Std.U16) :
  Result (Option (wipe.Wiped arith.Pair))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 105#u8, 101#u8, 99#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.h row s
  let f1 ← frame.Framed.part f seed
  let f2 ← frame.Framed.part f1 sid
  let f3 ← frame.Framed.word f2 c
  let key ← frame.Framed.secret 32#usize f3
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key ()
  let i ← piece.tries row
  piece.search row shape s1 sid c i

/-- [rime::piece::piece_shape]:
    Source: 'rime/src/piece.rs' -/
def _root_.rime.piece.piece_shape (row : params.Row) : Result gauss.Shape := do
  let i ← Array.index_usize row.piece 0#usize
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 i 64#u64
  let i2 ← Array.index_usize row.piece 1#usize
  let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 i2 64#u64
  gauss.Shape.new (i1, 256#u64) (i3, 256#u64) row.level.l row.level.k

end rime
