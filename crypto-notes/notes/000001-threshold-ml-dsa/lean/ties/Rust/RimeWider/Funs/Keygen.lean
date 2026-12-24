-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.CoreSrcSliceCmp
import Rust.RimeWider.Funs.Family
import Rust.RimeWider.Funs.Group
import Rust.RimeWider.Funs.Pack
import Rust.RimeWider.Funs.Padded
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Party
import Rust.RimeWider.Funs.Piece
import Rust.RimeWider.Funs.Sets
import Rust.RimeWider.Funs.Share
import Rust.RimeWider.Funs.Wipe
import Rust.RimeWider.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::keygen::SIGNATURE]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.keygen.SIGNATURE : Std.Usize := 4627#usize

/-- [rime_wider::keygen::ENROLMENT]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.keygen.ENROLMENT : Result Std.Usize := keygen.IDENTITY + params.KEM

/-- [rime_wider::keygen::NAME]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.keygen.NAME : Result Std.Usize := 5#usize + 64#usize

/-- [rime_wider::keygen::IMAGE]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.keygen.IMAGE : Result Std.Usize := 736#usize * params.K

/-- [rime_wider::keygen::SEED_DIGEST]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.keygen.SEED_DIGEST : Std.Usize := 64#usize

/-- [rime_wider::keygen::enrol]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.enrol
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← keygen.ENROLMENT
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8, 116#u8, 121#u8
        ]))
  let w ← hash.sub_seed seed s
  let v ← ext.identity w
  let w1 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s1 := alloc.vec.Vec.deref w1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ←
    lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
  let w2 ← hash.sub_seed64 seed s2
  let v1 ← ext.kem_public w2
  let w3 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let s3 := alloc.vec.Vec.deref w3
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3

/-- [rime_wider::keygen::repeats]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.repeats_loop.body
  (description : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let i ← keygen.ENROLMENT
    let i1 ← i * k
    let i2 ← keygen.NAME
    let other ← i2 + i1
    let i3 ← «at» + keygen.IDENTITY
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) description { start := «at», «end» := i3 }
    let i4 ← other + keygen.IDENTITY
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) description { start := other, «end» := i4 }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    let i5 ← «at» + keygen.IDENTITY
    let i6 ← keygen.ENROLMENT
    let i7 ← «at» + i6
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) description { start := i5, «end» := i7 }
    let i8 ← other + keygen.IDENTITY
    let i9 ← keygen.ENROLMENT
    let i10 ← other + i9
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) description { start := i8, «end» := i10 }
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 s3
    ok (cont (iter1, (found || b) || b1))

/-- [rime_wider::keygen::repeats]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.repeats_loop
  (iter : core.ops.range.Range Std.Usize) (description : Slice Std.U8)
  («at» : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => keygen.repeats_loop.body description «at» iter1
      found1)
    (iter, found)

/-- [rime_wider::keygen::repeats]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.repeats
  (description : Slice Std.U8) (j : Std.Usize) : Result Bool := do
  let i ← keygen.ENROLMENT
  let i1 ← i * j
  let i2 ← keygen.NAME
  let «at» ← i2 + i1
  keygen.repeats_loop { start := 0#usize, «end» := j } description «at» false

/-- [rime_wider::keygen::enrolled]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.enrolled
  (description : Slice Std.U8) (j : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← keygen.ENROLMENT
  let i1 ← i * j
  let i2 ← keygen.NAME
  let «at» ← i2 + i1
  let i3 ← «at» + keygen.IDENTITY
  let i4 ← keygen.ENROLMENT
  let i5 ← «at» + i4
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) description { start := i3, «end» := i5 }
  let b ← ext.kem_valid s
  if b
  then
    let b1 ← keygen.repeats description j
    if b1
    then ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Ok ())
  else
    let i6 ← lift (UScalar.cast .U16 j)
    let i7 ← i6 + 1#u16
    ok (core.result.Result.Err (Abort.Party i7))

/-- [rime_wider::keygen::all_enrolled]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.all_enrolled_loop.body
  (description : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : core.result.Result Unit Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.result.Result
    Unit Abort)) (core.result.Result Unit Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let b ← core.result.Result.is_ok out
    if b
    then let out1 ← keygen.enrolled description j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_wider::keygen::all_enrolled]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.all_enrolled_loop
  (iter : core.ops.range.Range Std.Usize) (description : Slice Std.U8)
  (out : core.result.Result Unit Abort) :
  Result (core.result.Result Unit Abort)
  := do
  loop
    (fun (iter1, out1) => keygen.all_enrolled_loop.body description iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::all_enrolled]:
    Source: 'rime-wider/src/keygen.rs' -/
@[reducible]
def _root_.rime_wider.keygen.all_enrolled
  (description : Slice Std.U8) (n : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  keygen.all_enrolled_loop { start := 0#usize, «end» := n } description
    (core.result.Result.Ok ())

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::keys]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.keys
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Setup Abort)
  := do
  let i := Slice.len description
  let i1 ← keygen.NAME
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) description
        { «end» := 5#usize }
    let o ← params.Row.named s
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some row =>
      let i2 ← keygen.NAME
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) description
          { start := 5#usize, «end» := i2 }
      let a ← params.Row.digest row
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s1 s2
      if b
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i3 := Slice.len description
        let i4 ← params.Row.parties row
        let i5 ← keygen.ENROLMENT
        let i6 ← i5 * i4
        let i7 ← keygen.NAME
        let i8 ← i7 + i6
        if i3 != i8
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i9 ← params.Row.parties row
          let r ← keygen.all_enrolled description i9
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let did ← labels.description description
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 description
            ok (core.result.Result.Ok
              {
                row,
                did,
                description := v,
                holders := (alloc.vec.Vec.new Std.U64),
                places := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
                counts := (alloc.vec.Vec.new (Std.Usize × Std.Usize))
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.Setup (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::misfit]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.misfit_loop.body
  (enrolments : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    if first = 0#u16
    then
      let v ← Slice.index_usize enrolments j
      let i := alloc.vec.Vec.len v
      let i1 ← keygen.ENROLMENT
      if i != i1
      then
        let i2 ← lift (UScalar.cast .U16 j)
        let first1 ← i2 + 1#u16
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [rime_wider::keygen::misfit]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.misfit_loop
  (iter : core.ops.range.Range Std.Usize)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => keygen.misfit_loop.body enrolments iter1 first1)
    (iter, first)

/-- [rime_wider::keygen::misfit]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.misfit
  (enrolments : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len enrolments
  keygen.misfit_loop { start := 0#usize, «end» := i } enrolments 0#u16

/-- [rime_wider::keygen::describe]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.describe_loop.body
  (enrolments : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize enrolments j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::describe]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.describe_loop
  (iter : core.ops.range.Range Std.Usize)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.describe_loop.body enrolments iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::describe]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.describe
  (row : params.Row) (enrolments : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len enrolments
  let i1 ← params.Row.parties row
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let misfit ← keygen.misfit enrolments
    if misfit != 0#u16
    then ok (core.result.Result.Err (Abort.Party misfit))
    else
      let a ← params.Row.name row
      let s ← lift (Array.to_slice a)
      let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let a1 ← params.Row.digest row
      let s1 ← lift (Array.to_slice a1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      let i2 := Slice.len enrolments
      let out2 ←
        keygen.describe_loop { start := 0#usize, «end» := i2 } enrolments out1
      let s2 := alloc.vec.Vec.deref out2
      let r ← keygen.Setup.keys s2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok out2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::places_of]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.places_of_loop.body
  (holders : Slice Std.U64) (j : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (place : alloc.vec.Vec Std.U32)
  (count : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some m =>
    let i ← Slice.index_usize holders m
    let b ← sets.has i j
    if b
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          place m
      let count1 ← count + 1#u32
      let place1 := index_mut_back count
      ok (cont (iter1, place1, count1))
    else ok (cont (iter1, place, count))

/-- [rime_wider::keygen::places_of]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.places_of_loop
  (iter : core.ops.range.Range Std.Usize) (holders : Slice Std.U64)
  (j : Std.U16) (place : alloc.vec.Vec Std.U32) (count : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, place1, count1) => keygen.places_of_loop.body holders j iter1
      place1 count1)
    (iter, place, count)

/-- [rime_wider::keygen::places_of]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.places_of
  (holders : Slice Std.U64) (j : Std.U16) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len holders
  let place ← alloc.vec.from_elem core.clone.CloneU32 core.num.U32.MAX i
  let i1 := Slice.len holders
  keygen.places_of_loop { start := 0#usize, «end» := i1 } holders j place 0#u32

/-- [rime_wider::keygen::all_places]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.all_places_loop.body
  (holders : Slice Std.U64) (iter : core.ops.range.Range Std.U16)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done places)
  | some j =>
    let v ← keygen.places_of holders j
    let places1 ← alloc.vec.Vec.push places v
    ok (cont (iter1, places1))

/-- [rime_wider::keygen::all_places]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.all_places_loop
  (iter : core.ops.range.Range Std.U16) (holders : Slice Std.U64)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, places1) => keygen.all_places_loop.body holders iter1 places1)
    (iter, places)

/-- [rime_wider::keygen::all_places]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.all_places
  (holders : Slice Std.U64) (n : Std.U16) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i ← n + 1#u16
  keygen.all_places_loop { start := 1#u16, «end» := i } holders
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::held]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.held_loop.body
  (v : alloc.vec.Vec Std.U64) (j : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let b ← sets.has i j
    let i1 ← lift (core.convert.num.FromUsizeBool.from b)
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::held]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.held_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (j : Std.U16) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => keygen.Setup.held_loop.body v j iter1 count1)
    (iter, count)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::held]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.held
  (self : keygen.Setup) (j : Std.U16) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.holders
  keygen.Setup.held_loop { start := 0#usize, «end» := i } self.holders j
    0#usize

/-- [rime_wider::keygen::least]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.least (s : Std.U64) : Result Std.U16 := do
  let i ← core.num.U64.trailing_zeros s
  let i1 ← lift (UScalar.cast .U16 i)
  i1 + 1#u16

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::dealt_by]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.dealt_by_loop.body
  (v : alloc.vec.Vec Std.U64) (j : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i1 ← keygen.least i
    if i1 = j
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
      let i3 ← sets.size i2
      let i4 ← i3 - 1#usize
      let count1 ← count + i4
      ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::dealt_by]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.dealt_by_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (j : Std.U16) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => keygen.Setup.dealt_by_loop.body v j iter1 count1)
    (iter, count)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::dealt_by]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.dealt_by
  (self : keygen.Setup) (j : Std.U16) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.holders
  keygen.Setup.dealt_by_loop { start := 0#usize, «end» := i } self.holders j
    0#usize

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::counted]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.counted_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i10 ←
      keygen.Setup.dealt_by
        {
          row :=
            {
              form := i,
              t := i1,
              n := i2,
              f := i3,
              family := i4,
              grid := i5,
              piece := a,
              noise := a1,
              estimates := e,
              test := t,
              variance := i6,
              bits := i7,
              hidden := i8,
              attempts := i9,
              proved := b
            },
          did := a2,
          description := v,
          holders := v1,
          places := v2,
          counts := v3
        } j
    let i11 ←
      keygen.Setup.held
        {
          row :=
            {
              form := i,
              t := i1,
              n := i2,
              f := i3,
              family := i4,
              grid := i5,
              piece := a,
              noise := a1,
              estimates := e,
              test := t,
              variance := i6,
              bits := i7,
              hidden := i8,
              attempts := i9,
              proved := b
            },
          did := a2,
          description := v,
          holders := v1,
          places := v2,
          counts := v3
        } j
    let out1 ← alloc.vec.Vec.push out (i10, i11)
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::counted]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.counted_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => keygen.Setup.counted_loop.body i i1 i2 i3 i4 i5 a a1
      e t i6 i7 i8 i9 b a2 v v1 v2 v3 iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::counted]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.counted
  (self : keygen.Setup) : Result (alloc.vec.Vec (Std.Usize × Std.Usize)) := do
  let i ← self.row.n + 1#u16
  keygen.Setup.counted_loop { start := 1#u16, «end» := i } self.row.form
    self.row.t self.row.n self.row.f self.row.family self.row.grid
    self.row.piece self.row.noise self.row.estimates self.row.test
    self.row.variance self.row.bits self.row.hidden self.row.attempts
    self.row.proved self.did self.description self.holders self.places
    self.counts (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::listed]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.listed (self : keygen.Setup) : Result keygen.Setup := do
  let v ← family.holders self.row
  let s := alloc.vec.Vec.deref v
  let v1 ← keygen.all_places s self.row.n
  let v2 ← keygen.Setup.counted { self with holders := v, places := v1 }
  ok { self with holders := v, places := v1, counts := v2 }

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::read]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.read
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Setup Abort)
  := do
  let r ← keygen.Setup.keys description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← keygen.Setup.listed val
    ok (core.result.Result.Ok s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Setup (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::identity]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.identity
  (self : keygen.Setup) (j : Std.U16) : Result (Slice Std.U8) := do
  let i ← j - 1#u16
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← keygen.ENROLMENT
  let i3 ← i2 * i1
  let i4 ← keygen.NAME
  let «at» ← i4 + i3
  let i5 ← «at» + keygen.IDENTITY
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.description { start := «at», «end» := i5 }

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::kem]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.kem
  (self : keygen.Setup) (j : Std.U16) : Result (Slice Std.U8) := do
  let i ← j - 1#u16
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← keygen.ENROLMENT
  let i3 ← i2 * i1
  let i4 ← keygen.NAME
  let i5 ← i4 + i3
  let «at» ← i5 + keygen.IDENTITY
  let i6 ← «at» + params.KEM
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.description { start := «at», «end» := i6 }

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::deal]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.deal_loop.body
  (v : alloc.vec.Vec Std.U64) (i : Std.U16) (l : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let u ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i1 ← keygen.least u
    if i1 = i
    then
      let b ← sets.has u l
      if b
      then
        if l != i
        then let out1 ← alloc.vec.Vec.push out m
             ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::deal]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.deal_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (i : Std.U16) (l : Std.U16) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => keygen.Setup.deal_loop.body v i l iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::deal]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.deal
  (self : keygen.Setup) (i : Std.U16) (l : Std.U16) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i1 := alloc.vec.Vec.len self.holders
  keygen.Setup.deal_loop { start := 0#usize, «end» := i1 } self.holders i l
    (alloc.vec.Vec.new Std.Usize)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::dealt_below]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.dealt_below_loop.body
  (self : keygen.Setup) (j : Std.U16) (iter : core.ops.range.Range Std.U16)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done count)
  | some l =>
    let v ← keygen.Setup.deal self j l
    let i := alloc.vec.Vec.len v
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::dealt_below]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.dealt_below_loop
  (iter : core.ops.range.Range Std.U16) (self : keygen.Setup) (j : Std.U16)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => keygen.Setup.dealt_below_loop.body self j iter1
      count1)
    (iter, count)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::dealt_below]:
    Source: 'rime-wider/src/keygen.rs' -/
@[reducible]
def _root_.rime_wider.keygen.Setup.dealt_below
  (self : keygen.Setup) (j : Std.U16) («end» : Std.U16) :
  Result Std.Usize
  := do
  keygen.Setup.dealt_below_loop { start := 1#u16, «end» } self j 0#usize

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::body_len]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.body_len
  (self : keygen.Setup) (r : Std.U8) (j : Std.U16) : Result Std.Usize := do
  let n ← params.Row.parties self.row
  match r with
  | 1#uscalar => let i ← n - 1#usize
                 let i1 ← params.KEM * i
                 64#usize + i1
  | 2#uscalar =>
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 ← i - 1#usize
    let (i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) self.counts i1
    32#usize * i2
  | 3#uscalar =>
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 ← i - 1#usize
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) self.counts i1
    keygen.SEED_DIGEST * i2
  | 4#uscalar => ok 32#usize
  | 5#uscalar =>
    let i ← params.Row.fraction_len self.row
    let i1 ← 64#usize + i
    let i2 ← keygen.IMAGE
    i1 + i2
  | 7#uscalar => ok 32#usize
  | _ => ok 0#usize

/-- [rime_wider::keygen::digest_of]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.digest_of (b : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := 64#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [rime_wider::keygen::digests_of]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.digests_of_loop.body
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize bodies j
    let s := alloc.vec.Vec.deref v
    let a ← keygen.digest_of s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::digests_of]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.digests_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => keygen.digests_of_loop.body bodies iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::digests_of]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.digests_of
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len bodies
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len bodies
  keygen.digests_of_loop { start := 0#usize, «end» := i1 } bodies out

/-- [rime_wider::keygen::tails_of]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.tails_of_loop.body
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize bodies j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := 64#usize }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::tails_of]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.tails_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.tails_of_loop.body bodies iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::tails_of]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.tails_of
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len bodies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len bodies
  keygen.tails_of_loop { start := 0#usize, «end» := i1 } bodies out

/-- [rime_wider::keygen::joined]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.joined_loop.body
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize bodies j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::joined]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.joined_loop.body bodies iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::joined]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.joined
  (bodies : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len bodies
  keygen.joined_loop { start := 0#usize, «end» := i } bodies (alloc.vec.Vec.new
    Std.U8)

/-- [rime_wider::keygen::both]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.both
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [rime_wider::keygen::CONTEXT]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.keygen.CONTEXT : Array Std.U8 17#usize :=
  Array.make 17#usize [
    114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
    114#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8
    ]

/-- [rime_wider::keygen::parted]: loop body 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.parted_loop0_loop0.body
  (grid : Std.U32) (dealt : alloc.vec.Vec (Array Std.I64 256#usize))
  (inverse : Std.U32) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fraction : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize)))) ((wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fraction, lifted))
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) dealt l
    let i ← Array.index_usize a j
    let i1 ← 1#i64 <<< grid
    let i2 ← i1 - 1#i64
    let i3 ← lift (i &&& i2)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) fraction l
    let i4 ← lift (IScalar.hcast .U32 i3)
    let a2 ← Array.update a1 j i4
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) dealt l
    let i5 ← Array.index_usize a3 j
    let i6 ← mldsa.ring.reduce_signed i5
    let i7 ← mldsa.ring.mul i6 inverse
    let (a4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted l
    let a5 ← Array.update a4 j i7
    let v := index_mut_back1 a5
    let v1 := index_mut_back a2
    ok (cont (iter1, v1, v))

/-- [rime_wider::keygen::parted]: loop 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.parted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (grid : Std.U32)
  (dealt : alloc.vec.Vec (Array Std.I64 256#usize)) (inverse : Std.U32)
  (fraction : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (l : Std.Usize) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, fraction1, lifted1) => keygen.parted_loop0_loop0.body grid
      dealt inverse l iter1 fraction1 lifted1)
    (iter, fraction, lifted)

/-- [rime_wider::keygen::parted]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.parted_loop0.body
  (grid : Std.U32) (dealt : alloc.vec.Vec (Array Std.I64 256#usize))
  (inverse : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (fraction : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize)))) ((wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fraction, lifted))
  | some l =>
    let (fraction1, lifted1) ←
      keygen.parted_loop0_loop0 { start := 0#usize, «end» := 256#usize } grid
        dealt inverse fraction lifted l
    ok (cont (iter1, fraction1, lifted1))

/-- [rime_wider::keygen::parted]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.parted_loop0
  (iter : core.ops.range.Range Std.Usize) (grid : Std.U32)
  (dealt : alloc.vec.Vec (Array Std.I64 256#usize)) (inverse : Std.U32)
  (fraction : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (lifted : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, fraction1, lifted1) => keygen.parted_loop0.body grid dealt
      inverse iter1 fraction1 lifted1)
    (iter, fraction, lifted)

/-- [rime_wider::keygen::parted]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.parted
  (grid : Std.U32) (dealt : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let i ← 1#u32 <<< grid
  let i1 ← mldsa.ring.Q - 2#u32
  let inverse ← group.power i i1
  let a := Array.repeat 256#usize 0#u32
  let i2 ← params.L + params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i2
  let fraction ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#u32
  let i3 ← params.L + params.K
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 i3
  let lifted ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i4 ← params.L + params.K
  keygen.parted_loop0 { start := 0#usize, «end» := i4 } grid dealt inverse
    fraction lifted

/-- [rime_wider::keygen::mask_fraction]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.mask_fraction_loop.body
  (masks : Slice Std.U8) (up : Bool) (grid : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (fraction : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fraction)
  | some p =>
    let i ← 2#usize * p
    let i1 ← Slice.index_usize masks i
    let i2 ← lift (core.convert.num.FromU32U8.from i1)
    let i3 ← 2#usize * p
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize masks i4
    let i6 ← lift (core.convert.num.FromU32U8.from i5)
    let i7 ← i6 <<< 8#i32
    let m ← lift (i2 ||| i7)
    let i8 ← p / 256#usize
    let i9 ← p % 256#usize
    let a ← Slice.index_usize fraction i8
    let f ← Array.index_usize a i9
    let moved ←
      if up
      then ok (core.num.U32.wrapping_add f m)
      else ok (core.num.U32.wrapping_sub f m)
    let i10 ← 1#u32 <<< grid
    let i11 ← i10 - 1#u32
    let i12 ← p / 256#usize
    let i13 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize fraction i12
    let i14 ← lift (moved &&& i11)
    let a2 ← Array.update a1 i13 i14
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_wider::keygen::mask_fraction]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.mask_fraction_loop
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.U8) (up : Bool)
  (grid : Std.U32) (fraction : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, fraction1) => keygen.mask_fraction_loop.body masks up grid
      iter1 fraction1)
    (iter, fraction)

/-- [rime_wider::keygen::mask_fraction]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.mask_fraction
  (masks : Slice Std.U8) (up : Bool) (grid : Std.U32)
  (fraction : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i ← share.SIZE
  keygen.mask_fraction_loop { start := 0#usize, «end» := i } masks up grid
    fraction

/-- [rime_wider::keygen::add_fraction]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.add_fraction
  (grid : Std.U32) (opening : Slice Std.U8)
  (phi : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  if grid != 0#u32
  then
    let i ← params.L + params.K
    let v ← pack.take opening grid i
    let s := alloc.vec.Vec.deref v
    padded.add s grid phi
  else ok phi

/-- [rime_wider::keygen::openings]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.openings_loop.body
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (digests : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digests)
  | some j =>
    let v ← Slice.index_usize bodies j
    let s := alloc.vec.Vec.deref v
    let a ← labels.opening s
    let s1 ← lift (Array.to_slice a)
    let digests1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s1
    ok (cont (iter1, digests1))

/-- [rime_wider::keygen::openings]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.openings_loop
  (iter : core.ops.range.Range Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8)) (digests : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, digests1) => keygen.openings_loop.body bodies iter1 digests1)
    (iter, digests)

/-- [rime_wider::keygen::openings]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.openings
  (bodies : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len bodies
  keygen.openings_loop { start := 0#usize, «end» := i } bodies
    (alloc.vec.Vec.new Std.U8)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::draw]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.draw
  (self : keygen.KeyGen) («name» : Slice Std.U8) (x : Std.U64)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let a := self.run
  hash.draw a «name» x len

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::over]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.over
  (self : keygen.KeyGen) (r : Std.U8) : Result (Array Std.U8 64#usize) := do
  if r = 8#u8
  then ok self.kid
  else ok self.view

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::entry]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.entry
  (self : keygen.KeyGen) (r : Std.U8) (body : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let w ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) body
  let a ← keygen.KeyGen.over { self with body := w } r
  let s := alloc.vec.Vec.deref w
  let msg ← labels.entry self.s.did a r self.i s
  let a1 := self.run
  let s1 ←
    lift (Array.to_slice (Array.make 3#usize [ 115#u8, 105#u8, 103#u8 ]))
  let rnd ← labels.draw_on a1 s1 msg
  let a2 := self.id
  let s2 ← lift (Array.to_slice keygen.CONTEXT)
  let s3 ← lift (Array.to_slice msg)
  let o ← ext.sign a2 s2 s3 rnd
  match o with
  | none => ok (core.result.Result.Err Abort.Nobody, { self with body := w })
  | some sig =>
    let sig1 ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) sig
    let s4 := alloc.vec.Vec.deref w
    let s5 := alloc.vec.Vec.deref sig1
    let v ← keygen.both s4 s5
    ok (core.result.Result.Ok v, { self with body := w })

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::encapsulate]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.encapsulate_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (i10 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i11 : Std.U8)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v8 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a8 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (iter : core.ops.range.Range Std.U16)
  (v11 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (cts : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (wipe.Wiped (Array Std.U8 32#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.U8))) ((alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) ×
    (wipe.Wiped (alloc.vec.Vec Std.U8))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o1 with
  | none => ok (done (v11, cts))
  | some j =>
    if j != i10
    then
      let s ←
        lift (Array.to_slice
          (Array.make 9#usize [
            107#u8, 101#u8, 109#u8, 45#u8, 99#u8, 111#u8, 105#u8, 110#u8,
            115#u8
            ]))
      let i12 ← lift (core.convert.num.FromU64U16.from j)
      let w7 ←
        keygen.KeyGen.draw
          {
            s :=
              {
                row :=
                  {
                    form := i,
                    t := i1,
                    n := i2,
                    f := i3,
                    family := i4,
                    grid := i5,
                    piece := a,
                    noise := a1,
                    estimates := e,
                    test := t,
                    variance := i6,
                    bits := i7,
                    hidden := i8,
                    attempts := i9,
                    proved := b
                  },
                did := a2,
                description := v,
                holders := v1,
                places := v2,
                counts := v3
              },
            i := i10,
            run := w,
            kem := w1,
            id := w2,
            round := i11,
            view := a3,
            first := a4,
            sent := v11,
            pairs := v4,
            held := v5,
            seeds := w3,
            coin := w4,
            coins := v6,
            cts_of := v7,
            contributions := v8,
            padded := v9,
            commit_view := a5,
            salt := a6,
            rho := a7,
            sd := w5,
            body := w6,
            kid := a8,
            record := v10,
            signer := o
          } s i12 32#usize
      let s1 := alloc.vec.Vec.deref w7
      let coins ← wipe.cut 32#usize s1 0#usize
      let s2 ←
        keygen.Setup.kem
          {
            row :=
              {
                form := i,
                t := i1,
                n := i2,
                f := i3,
                family := i4,
                grid := i5,
                piece := a,
                noise := a1,
                estimates := e,
                test := t,
                variance := i6,
                bits := i7,
                hidden := i8,
                attempts := i9,
                proved := b
              },
            did := a2,
            description := v,
            holders := v1,
            places := v2,
            counts := v3
          } j
      let (ct1, shared) ← ext.encaps s2 coins
      let w8 ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) ct1
      let s3 := alloc.vec.Vec.deref w8
      let v12 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cts s3
      let v13 ← alloc.vec.Vec.push v11 shared
      ok (cont (iter1, v13, v12))
    else ok (cont (iter1, v11, cts))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::encapsulate]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.encapsulate_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (i10 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i11 : Std.U8)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v6 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a8 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (cts : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v12, cts1) => keygen.KeyGen.encapsulate_loop.body i i1 i2 i3
      i4 i5 a a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 i10 w w1 w2 i11 a3 a4 v5 v6 w3
      w4 v7 v8 v9 v10 a5 a6 a7 w5 w6 a8 v11 o iter1 v12 cts1)
    (iter, v4, cts)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::encapsulate]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.encapsulate
  (self : keygen.KeyGen) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × keygen.KeyGen)
  := do
  let i ← params.Row.parties self.s.row
  let i1 ← params.KEM * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let cts ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← self.s.row.n + 1#u16
  let (v1, cts1) ←
    keygen.KeyGen.encapsulate_loop { start := 1#u16, «end» := i2 }
      self.s.row.form self.s.row.t self.s.row.n self.s.row.f self.s.row.family
      self.s.row.grid self.s.row.piece self.s.row.noise self.s.row.estimates
      self.s.row.test self.s.row.variance self.s.row.bits self.s.row.hidden
      self.s.row.attempts self.s.row.proved self.s.did self.s.description
      self.s.holders self.s.places self.s.counts self.i self.run self.kem
      self.id self.round self.view self.first self.sent self.pairs self.held
      self.seeds self.coin self.coins self.cts_of self.contributions
      self.padded self.commit_view self.salt self.rho self.sd self.body
      self.kid self.record self.signer cts
  ok (cts1, { self with sent := v1 })

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::draw_seeds]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.draw_seeds_loop.body
  (s : keygen.Setup) (i : Std.U16) (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i1 : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v1 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (w5 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a5 : Array Std.U8 64#usize)
  (v7 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (iter : core.ops.range.Range Std.Usize)
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (keygen.Setup × (wipe.Wiped (alloc.vec.Vec
    Std.U8))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (s, w6))
  | some m =>
    let place ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        m
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        s.holders place
    let i3 ← keygen.least i2
    if i3 = i
    then
      let s1 ←
        lift (Array.to_slice
          (Array.make 4#usize [ 115#u8, 101#u8, 101#u8, 100#u8 ]))
      let i4 ← lift (UScalar.cast .U64 place)
      let seed ←
        keygen.KeyGen.draw
          {
            s,
            i,
            run := w,
            kem := w1,
            id := w2,
            round := i1,
            view := a,
            first := a1,
            sent := v,
            pairs := v1,
            held := v2,
            seeds := w6,
            coin := w3,
            coins := v3,
            cts_of := v4,
            contributions := v5,
            padded := v6,
            commit_view := a2,
            salt := a3,
            rho := a4,
            sd := w4,
            body := w5,
            kid := a5,
            record := v7,
            signer := o
          } s1 i4 32#usize
      let i5 ← 32#usize * m
      let i6 ← 32#usize * m
      let i7 ← i6 + 32#usize
      let (s2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) w6 { start := i5, «end» := i7 }
      let s3 := alloc.vec.Vec.deref seed
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
      let v8 := index_mut_back s4
      ok (cont (iter1, v8))
    else ok (cont (iter1, w6))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::draw_seeds]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.draw_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup) (i : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i1 : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v1 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a5 : Array Std.U8 64#usize)
  (v7 : alloc.vec.Vec Std.U8) (o : Option party.Signer) :
  Result (keygen.Setup × (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, w7) => keygen.KeyGen.draw_seeds_loop.body s i w w1 w2 i1 a a1
      v v1 v2 w4 v3 v4 v5 v6 a2 a3 a4 w5 w6 a5 v7 o iter1 w7)
    (iter, w3)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::draw_seeds]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.draw_seeds
  (self : keygen.KeyGen) : Result keygen.KeyGen := do
  let i := alloc.vec.Vec.len self.held
  let (s, w) ←
    keygen.KeyGen.draw_seeds_loop { start := 0#usize, «end» := i } self.s
      self.i self.run self.kem self.id self.round self.view self.first
      self.sent self.pairs self.held self.seeds self.coin self.coins
      self.cts_of self.contributions self.padded self.commit_view self.salt
      self.rho self.sd self.body self.kid self.record self.signer
  ok { self with s, seeds := w }

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::begin]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.begin
  (s : keygen.Setup) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  if i = 0#u16
  then ok (core.result.Result.Err Abort.Refused)
  else
    if i > s.row.n
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i1 ← i - 1#u16
      let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
      let i3 ← keygen.ENROLMENT
      let i4 ← i3 * i2
      let i5 ← keygen.NAME
      let «at» ← i5 + i4
      let i6 ← keygen.ENROLMENT
      let i7 ← «at» + i6
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          s.description { start := «at», «end» := i7 }
      let v ← keygen.enrol seed
      let w ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          w ()
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s1 s2
      if b
      then ok (core.result.Result.Err Abort.Refused)
      else
        let run ← hash.run seed s.did fresh
        let s3 := alloc.vec.Vec.deref s.holders
        let i8 ← sets.one i
        let held ← sets.holding s3 i8
        let s4 ←
          lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
        let w1 ← hash.sub_seed64 seed s4
        let s5 ←
          lift (Array.to_slice
            (Array.make 8#usize [
              105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8, 116#u8, 121#u8
              ]))
        let w2 ← hash.sub_seed seed s5
        let a := Array.repeat 64#usize 0#u8
        let i9 := alloc.vec.Vec.len held
        let i10 ← 32#usize * i9
        let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i10
        let w3 ←
          wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
        let a1 := Array.repeat 32#usize 0#u8
        let w4 ←
          wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
        let a2 := Array.repeat 64#usize 0#u8
        let a3 := Array.repeat 64#usize 0#u8
        let a4 := Array.repeat 32#usize 0#u8
        let a5 := Array.repeat 32#usize 0#u8
        let w5 ←
          wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a5
        let w6 ←
          wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            (alloc.vec.Vec.new Std.U8)
        let a6 := Array.repeat 64#usize 0#u8
        let s6 ←
          lift (Array.to_slice
            (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
        let w7 ←
          keygen.KeyGen.draw
            {
              s,
              i,
              run,
              kem := w1,
              id := w2,
              round := 1#u8,
              view := s.did,
              first := a,
              sent := (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize))),
              pairs := (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize))),
              held,
              seeds := w3,
              coin := w4,
              coins := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
              cts_of := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
              contributions := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
              padded := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
              commit_view := a2,
              salt := a3,
              rho := a4,
              sd := w5,
              body := w6,
              kid := a6,
              record := (alloc.vec.Vec.new Std.U8),
              signer := none
            } s6 0#u64 32#usize
        let s7 := alloc.vec.Vec.deref w7
        let w8 ← wipe.cut 32#usize s7 0#usize
        let (cts, k) ←
          keygen.KeyGen.encapsulate
            {
              s,
              i,
              run,
              kem := w1,
              id := w2,
              round := 1#u8,
              view := s.did,
              first := a,
              sent := (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize))),
              pairs := (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize))),
              held,
              seeds := w3,
              coin := w8,
              coins := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
              cts_of := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
              contributions := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
              padded := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
              commit_view := a2,
              salt := a3,
              rho := a4,
              sd := w5,
              body := w6,
              kid := a6,
              record := (alloc.vec.Vec.new Std.U8),
              signer := none
            }
        let s8 := alloc.vec.Vec.deref cts
        let a7 := k.coin
        let s9 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a7 ()
        let a8 ← hash.coin_commitment k.s.did i s8 s9
        let s10 ← lift (Array.to_slice a8)
        let s11 := alloc.vec.Vec.deref cts
        let body ← keygen.both s10 s11
        let k1 ← keygen.KeyGen.draw_seeds k
        let (r, k2) ← keygen.KeyGen.entry k1 1#u8 body
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (k2, val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::start]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.start
  (seed : Array Std.U8 64#usize) (i : Std.U16) (description : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (keygen.KeyGen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← keygen.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    keygen.KeyGen.begin val seed i fresh
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::unsigned]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.unsigned_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (request : Slice Std.U8)
  (r : Std.U8) (bodies : Slice (alloc.vec.Vec Std.U8))
  («over» : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.U16)
  (first : Std.U16) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16 × Std.Usize)
    Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done first)
  | some j =>
    if first = 0#u16
    then
      let i10 ← lift (core.convert.num.FromUsizeU16.from j)
      let i11 ← i10 - 1#usize
      let body ← Slice.index_usize bodies i11
      let i12 := alloc.vec.Vec.len body
      let at1 ← «at» + i12
      let s := alloc.vec.Vec.deref body
      let msg ← labels.entry a2 «over» r j s
      let s1 ←
        keygen.Setup.identity
          {
            row :=
              {
                form := i,
                t := i1,
                n := i2,
                f := i3,
                family := i4,
                grid := i5,
                piece := a,
                noise := a1,
                estimates := e,
                test := t,
                variance := i6,
                bits := i7,
                hidden := i8,
                attempts := i9,
                proved := b
              },
            did := a2,
            description := v,
            holders := v1,
            places := v2,
            counts := v3
          } j
      let s2 ← lift (Array.to_slice keygen.CONTEXT)
      let s3 ← lift (Array.to_slice msg)
      let i13 ← at1 + keygen.SIGNATURE
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := at1, «end» := i13 }
      let b1 ← ext.verify s1 s2 s3 s4
      let first1 ← if b1
                   then ok first
                   else ok j
      let at2 ← at1 + keygen.SIGNATURE
      ok (cont (iter1, first1, at2))
    else ok (cont (iter1, first, «at»))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::unsigned]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.unsigned_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (request : Slice Std.U8)
  (r : Std.U8) (bodies : Slice (alloc.vec.Vec Std.U8))
  («over» : Array Std.U8 64#usize) (first : Std.U16) («at» : Std.Usize) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1, at1) => keygen.KeyGen.unsigned_loop.body i i1 i2 i3 i4
      i5 a a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 request r bodies «over» iter1
      first1 at1)
    (iter, first, «at»)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::unsigned]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.unsigned
  (self : keygen.KeyGen) (request : Slice Std.U8) (r : Std.U8)
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let «over» ← keygen.KeyGen.over self r
  let i ← self.s.row.n + 1#u16
  keygen.KeyGen.unsigned_loop { start := 1#u16, «end» := i } self.s.row.form
    self.s.row.t self.s.row.n self.s.row.f self.s.row.family self.s.row.grid
    self.s.row.piece self.s.row.noise self.s.row.estimates self.s.row.test
    self.s.row.variance self.s.row.bits self.s.row.hidden self.s.row.attempts
    self.s.row.proved self.s.did self.s.description self.s.holders
    self.s.places self.s.counts request r bodies «over» 0#u16 0#usize

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::bodies]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.bodies_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (request : Slice Std.U8)
  (r : Std.U8) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (fits : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize × Bool) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (out, «at», fits))
  | some j =>
    if fits
    then
      let len ←
        keygen.Setup.body_len
          {
            row :=
              {
                form := i,
                t := i1,
                n := i2,
                f := i3,
                family := i4,
                grid := i5,
                piece := a,
                noise := a1,
                estimates := e,
                test := t,
                variance := i6,
                bits := i7,
                hidden := i8,
                attempts := i9,
                proved := b
              },
            did := a2,
            description := v,
            holders := v1,
            places := v2,
            counts := v3
          } r j
      let i10 := Slice.len request
      let i11 ← «at» + len
      let i12 ← i11 + keygen.SIGNATURE
      if i10 >= i12
      then
        let i13 ← «at» + len
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
            { start := «at», «end» := i13 }
        let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let out1 ← alloc.vec.Vec.push out v4
        let i14 ← len + keygen.SIGNATURE
        let at1 ← «at» + i14
        ok (cont (iter1, out1, at1, true))
      else ok (cont (iter1, out, «at», false))
    else ok (cont (iter1, out, «at», false))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::bodies]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.bodies_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (request : Slice Std.U8)
  (r : Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (fits : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, out1, at1, fits1) => keygen.KeyGen.bodies_loop.body i i1 i2 i3
      i4 i5 a a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 request r iter1 out1 at1
      fits1)
    (iter, out, «at», fits)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::bodies]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.bodies
  (self : keygen.KeyGen) (request : Slice Std.U8) (r : Std.U8) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i ← self.s.row.n + 1#u16
  let (out, «at», fits) ←
    keygen.KeyGen.bodies_loop { start := 1#u16, «end» := i } self.s.row.form
      self.s.row.t self.s.row.n self.s.row.f self.s.row.family self.s.row.grid
      self.s.row.piece self.s.row.noise self.s.row.estimates self.s.row.test
      self.s.row.variance self.s.row.bits self.s.row.hidden self.s.row.attempts
      self.s.row.proved self.s.did self.s.description self.s.holders
      self.s.places self.s.counts request r (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)) 0#usize true
  if fits
  then let i1 := Slice.len request
       if «at» = i1
       then ok (some out)
       else ok none
  else ok none

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::split]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.split
  (self : keygen.KeyGen) (request : Slice Std.U8) (r : Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let o ← keygen.KeyGen.bodies self request r
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some out =>
    let i ← lift (core.convert.num.FromUsizeU16.from self.i)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) out i1
    let s := alloc.vec.Vec.deref v
    let v1 := self.body
    let s1 := alloc.vec.Vec.deref v1
    let b ← wipe.same s s1
    if b
    then
      let s2 := alloc.vec.Vec.deref out
      let first ← keygen.KeyGen.unsigned self request r s2
      if first = 0#u16
      then ok (core.result.Result.Ok out)
      else ok (core.result.Result.Err (Abort.Party first))
    else ok (core.result.Result.Err Abort.Coordinator)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::fits]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.fits
  (self : keygen.KeyGen) (request : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← keygen.KeyGen.split self request self.round
  match r with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
  | core.result.Result.Err a =>
    match a with
    | Abort.Malformed => ok (core.result.Result.Err Abort.Malformed)
    | Abort.Coordinator => ok (core.result.Result.Err Abort.Nobody)
    | Abort.Party _ => ok (core.result.Result.Err Abort.Nobody)
    | Abort.Nobody => ok (core.result.Result.Err Abort.Nobody)
    | Abort.Check => ok (core.result.Result.Err Abort.Nobody)
    | Abort.Refused => ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::finished]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.finished
  (self : keygen.KeyGen) (request : Slice Std.U8) :
  Result (core.result.Result keygen.Next Abort)
  := do
  let s ← lift (Array.to_slice self.first)
  let certificate ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let certificate1 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 certificate request
  match self.signer with
  | none => ok (core.result.Result.Err Abort.Refused)
  | some signer =>
    ok (core.result.Result.Ok (keygen.Next.Done signer self.record
      certificate1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::sums]: loop body 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.sums_loop0_loop0.body
  (y : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) y l
    let a2 ← mldsa.ring.add_assign a a1
    let t1 := index_mut_back a2
    ok (cont (iter1, t1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::sums]: loop 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (y : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.Setup.sums_loop0_loop0.body y iter1 t1)
    (iter, t)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::sums]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.sums_loop0.body
  (self : keygen.Setup) (opened : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (phi : alloc.vec.Vec (Array Std.U32 256#usize))
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U32 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (phi, t))
  | some j =>
    let v ← Slice.index_usize opened j
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut phi)
    let s2 ← keygen.add_fraction self.row.grid s s1
    let v1 ← Slice.index_usize opened j
    let i ← keygen.IMAGE
    let i1 ← «at» + i
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := «at», «end» := i1 }
    let y ← pack.take s3 23#u32 params.K
    let phi1 := deref_mut_back s2
    let t1 ←
      keygen.Setup.sums_loop0_loop0 { start := 0#usize, «end» := params.K } t y
    ok (cont (iter1, phi1, t1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::sums]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.sums_loop0
  (self : keygen.Setup) (iter : core.ops.range.Range Std.Usize)
  (opened : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (phi : alloc.vec.Vec (Array Std.U32 256#usize))
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, phi1, t1) => keygen.Setup.sums_loop0.body self opened «at»
      iter1 phi1 t1)
    (iter, phi, t)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::sums]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.sums
  (self : keygen.Setup) (opened : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  let «at» ← params.Row.fraction_len self.row
  let a := Array.repeat 256#usize 0#u32
  let i ← params.L + params.K
  let phi ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let a1 := Array.repeat 256#usize 0#u32
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 params.K
  let i1 := Slice.len opened
  keygen.Setup.sums_loop0 self { start := 0#usize, «end» := i1 } opened «at»
    phi t

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::recorded]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.recorded_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (phi_image : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) phi_image l
    let a2 ← mldsa.ring.sub_assign a a1
    let t1 := index_mut_back a2
    ok (cont (iter1, t1, phi_image))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::recorded]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.recorded_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (phi_image : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1, phi_image1) => keygen.Setup.recorded_loop.body iter1 t1
      phi_image1)
    (iter, t, phi_image)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::recorded]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.recorded
  (self : keygen.Setup) (row : params.Row) (rho : Array Std.U8 32#usize)
  (salt : Array Std.U8 64#usize) (opened : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (phi, t) ← keygen.Setup.sums self opened
  let scaled ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) phi
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut scaled)
  let i ← 1#u32 <<< self.row.grid
  let i1 ← mldsa.ring.Q - 2#u32
  let i2 ← group.power i i1
  let s1 ← piece.scale_by s i2
  let (m, _) ← labels.matrix rho
  let scaled1 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref scaled1
  let phi_image ← piece.image m s2
  let s3 := alloc.vec.Vec.deref phi
  ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize core.marker.CopyU32) s3
  let t1 ←
    keygen.Setup.recorded_loop { start := 0#usize, «end» := params.K } t
      phi_image
  let s4 := alloc.vec.Vec.deref t1
  let s5 := alloc.vec.Vec.deref phi
  let v ← keygen.openings opened
  let s6 := alloc.vec.Vec.deref v
  group.record row rho s4 s5 salt self.did s6

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::opens]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.opens
  (self : keygen.Setup) (view : Array Std.U8 64#usize) (j : Std.U16)
  (commitment : Array Std.U8 64#usize) (opening : Slice Std.U8) :
  Result Bool
  := do
  let «at» ← params.Row.fraction_len self.row
  let i ← keygen.IMAGE
  let i1 ← «at» + i
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) opening
      { start := i1 }
  let again ← hash.contribution self.did view j s
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) again ()
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) commitment ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
  if b
  then
    let i2 ← keygen.IMAGE
    let i3 ← «at» + i2
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) opening { start := «at», «end» := i3 }
    let v ← pack.take s3 23#u32 params.K
    let s4 := alloc.vec.Vec.deref v
    pack.below_q s4
  else ok false

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::false_opening]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.false_opening_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (view : Array Std.U8 64#usize)
  (commitments : Slice (Array Std.U8 64#usize))
  (opened : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.U16)
  (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done first)
  | some j =>
    let i10 ← lift (core.convert.num.FromUsizeU16.from j)
    let «at» ← i10 - 1#usize
    if first = 0#u16
    then
      let a3 ← Slice.index_usize commitments «at»
      let v4 ← Slice.index_usize opened «at»
      let s := alloc.vec.Vec.deref v4
      let b1 ←
        keygen.Setup.opens
          {
            row :=
              {
                form := i,
                t := i1,
                n := i2,
                f := i3,
                family := i4,
                grid := i5,
                piece := a,
                noise := a1,
                estimates := e,
                test := t,
                variance := i6,
                bits := i7,
                hidden := i8,
                attempts := i9,
                proved := b
              },
            did := a2,
            description := v,
            holders := v1,
            places := v2,
            counts := v3
          } view j a3 s
      if b1
      then ok (cont (iter1, first))
      else ok (cont (iter1, j))
    else ok (cont (iter1, first))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::false_opening]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.false_opening_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (view : Array Std.U8 64#usize)
  (commitments : Slice (Array Std.U8 64#usize))
  (opened : Slice (alloc.vec.Vec Std.U8)) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => keygen.Setup.false_opening_loop.body i i1 i2 i3 i4
      i5 a a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 view commitments opened iter1
      first1)
    (iter, first)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::false_opening]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.false_opening
  (self : keygen.Setup) (view : Array Std.U8 64#usize)
  (commitments : Slice (Array Std.U8 64#usize))
  (opened : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i ← self.row.n + 1#u16
  keygen.Setup.false_opening_loop { start := 1#u16, «end» := i } self.row.form
    self.row.t self.row.n self.row.f self.row.family self.row.grid
    self.row.piece self.row.noise self.row.estimates self.row.test
    self.row.variance self.row.bits self.row.hidden self.row.attempts
    self.row.proved self.did self.description self.holders self.places
    self.counts view commitments opened 0#u16

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::unpad]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.unpad
  (self : keygen.Setup) (view : Array Std.U8 64#usize) (j : Std.U16)
  (padded1 : Slice Std.U8) (sd : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 padded1
  let i := alloc.vec.Vec.len out
  let pad ← labels.contribution_pad self.did view j sd i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 := alloc.vec.Vec.deref pad
  let s2 ← wipe.xor s s1
  let out1 := deref_mut_back s2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 sd

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::unpad_all]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Setup.unpad_all_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (view : Array Std.U8 64#usize)
  (padded1 : Slice (alloc.vec.Vec Std.U8))
  (bodies : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i10 ← lift (core.convert.num.FromUsizeU16.from j)
    let «at» ← i10 - 1#usize
    let v4 ← Slice.index_usize padded1 «at»
    let s := alloc.vec.Vec.deref v4
    let v5 ← Slice.index_usize bodies «at»
    let s1 := alloc.vec.Vec.deref v5
    let v6 ←
      keygen.Setup.unpad
        {
          row :=
            {
              form := i,
              t := i1,
              n := i2,
              f := i3,
              family := i4,
              grid := i5,
              piece := a,
              noise := a1,
              estimates := e,
              test := t,
              variance := i6,
              bits := i7,
              hidden := i8,
              attempts := i9,
              proved := b
            },
          did := a2,
          description := v,
          holders := v1,
          places := v2,
          counts := v3
        } view j s s1
    let out1 ← alloc.vec.Vec.push out v6
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::unpad_all]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Setup.unpad_all_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (view : Array Std.U8 64#usize)
  (padded1 : Slice (alloc.vec.Vec Std.U8))
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.Setup.unpad_all_loop.body i i1 i2 i3 i4 i5 a
      a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 view padded1 bodies iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::unpad_all]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.unpad_all
  (self : keygen.Setup) (view : Array Std.U8 64#usize)
  (padded1 : Slice (alloc.vec.Vec Std.U8))
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len bodies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 ← self.row.n + 1#u16
  keygen.Setup.unpad_all_loop { start := 1#u16, «end» := i1 } self.row.form
    self.row.t self.row.n self.row.f self.row.family self.row.grid
    self.row.piece self.row.noise self.row.estimates self.row.test
    self.row.variance self.row.bits self.row.hidden self.row.attempts
    self.row.proved self.did self.description self.holders self.places
    self.counts view padded1 bodies out

/-- [rime_wider::keygen::{rime_wider::keygen::Setup}::opened]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Setup.opened
  (self : keygen.Setup) (view : Array Std.U8 64#usize)
  (commitments : Slice (Array Std.U8 64#usize))
  (padded1 : Slice (alloc.vec.Vec Std.U8))
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let opened ← keygen.Setup.unpad_all self view padded1 bodies
  let s := alloc.vec.Vec.deref opened
  let first ← keygen.Setup.false_opening self view commitments s
  if first = 0#u16
  then ok (core.result.Result.Ok opened)
  else ok (core.result.Result.Err (Abort.Party first))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::load]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.load
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let s := alloc.vec.Vec.deref self.contributions
  let s1 := alloc.vec.Vec.deref self.padded
  let r ← keygen.Setup.opened self.s self.commit_view s s1 bodies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 := alloc.vec.Vec.deref val
    let v ← keygen.Setup.recorded self.s self.s.row self.rho self.salt s2
    let s3 := alloc.vec.Vec.deref v
    let r1 ← group.Group.read s3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← labels.key_identifier self.s.did self.first self.rho val1.gid
      let v1 := self.seeds
      let s4 := alloc.vec.Vec.deref v1
      let r2 ← party.Signer.assemble val1 self.i s4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
          { self with kid := a, record := v, signer := (some val2) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, { self with kid := a, record := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, { self with record := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::mask]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.mask_loop.body
  (i : Std.U32) (i1 : Std.U16)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (a : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.U16)
  (fraction : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (Slice (Array Std.U32
    256#usize)) × (Slice (Array Std.U32 256#usize))) ((Slice (Array Std.U32
    256#usize)) × (Slice (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (fraction, image))
  | some j =>
    if j != i1
    then
      let i2 ← lift (core.convert.num.FromUsizeU16.from j)
      let i3 ← i2 - 1#usize
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          (Array Std.U8 32#usize))) v i3
      let i4 ← share.SIZE
      let i5 ← 2#usize * i4
      let i6 ← 10#usize * 256#usize
      let i7 ← i6 * params.K
      let i8 ← i5 + i7
      let masks ← hash.keygen_mask w a i8
      let s := alloc.vec.Vec.deref masks
      let fraction1 ← keygen.mask_fraction s (i1 < j) i fraction
      let i9 ← share.SIZE
      let i10 ← 2#usize * i9
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) masks { start := i10 }
      let image1 ← party.add_mask s1 (i1 < j) image
      ok (cont (iter1, fraction1, image1))
    else ok (cont (iter1, fraction, image))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::mask]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.mask_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U32) (i1 : Std.U16)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (a : Array Std.U8 64#usize) (fraction : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result ((Slice (Array Std.U32 256#usize)) × (Slice (Array Std.U32
    256#usize)))
  := do
  loop
    (fun (iter1, fraction1, image1) => keygen.KeyGen.mask_loop.body i i1 v a
      iter1 fraction1 image1)
    (iter, fraction, image)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::mask]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.mask
  (self : keygen.KeyGen) (fraction : Slice (Array Std.U32 256#usize))
  (image : Slice (Array Std.U32 256#usize)) :
  Result ((Slice (Array Std.U32 256#usize)) × (Slice (Array Std.U32
    256#usize)))
  := do
  let i ← self.s.row.n + 1#u16
  keygen.KeyGen.mask_loop { start := 1#u16, «end» := i } self.s.row.grid 
    self.i self.pairs self.salt fraction image

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::dealt]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.dealt_loop.body
  (v : alloc.vec.Vec Std.U64) (i : Std.U16) (v1 : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (shape : gauss.Shape)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8))
  (dealt : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) (drawn : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize))) × Bool) ((wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dealt, drawn))
  | some m =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        m
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let i3 ← keygen.least i2
    if i3 = i
    then
      let i4 ← 32#usize * m
      let i5 ← 32#usize * m
      let i6 ← i5 + 32#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          w { start := i4, «end» := i6 }
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 m
      let (x, good) ← piece.piece shape s a i7
      let b ← ct.open core.core.marker.CopyBool good
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut dealt)
      let s2 := alloc.vec.Vec.deref x
      let s3 ← piece.add_small s1 s2
      let v2 := deref_mut_back s3
      ok (cont (iter1, w, v2, drawn && b))
    else ok (cont (iter1, w, dealt, drawn))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::dealt]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (i : Std.U16) (v1 : alloc.vec.Vec Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (shape : gauss.Shape)
  (dealt : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) (drawn : Bool)
  :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, w1, dealt1, drawn1) => keygen.KeyGen.dealt_loop.body v i v1 a
      shape iter1 w1 dealt1 drawn1)
    (iter, w, dealt, drawn)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::dealt]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.dealt
  (self : keygen.KeyGen) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool)
  := do
  let shape ← piece.piece_shape self.s.row
  let dealt ← piece.zero_long
  let i := alloc.vec.Vec.len self.held
  keygen.KeyGen.dealt_loop { start := 0#usize, «end» := i } self.s.holders
    self.i self.held self.seeds self.salt shape dealt true

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::contribution]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.contribution
  (self : keygen.KeyGen) :
  Result (core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (dealt, drawn) ← keygen.KeyGen.dealt self
  if drawn
  then
    let (fraction, lifted) ← keygen.parted self.s.row.grid dealt
    let (m, _) ← labels.matrix self.rho
    let s := alloc.vec.Vec.deref lifted
    let image ← piece.image m s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut fraction)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut image)
    let (s3, s4) ← keygen.KeyGen.mask self s1 s2
    let «at» ← params.Row.fraction_len self.s.row
    let i ← keygen.IMAGE
    let i1 ← «at» + i
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let out ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, out1) ←
      if self.s.row.grid != 0#u32
      then
        do
        let v2 := deref_mut_back s3
        let s5 := alloc.vec.Vec.deref v2
        let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out)
        let s7 ← pack.put s5 self.s.row.grid s6 0#usize
        let v3 := deref_mut_back2 s7
        let v4 := deref_mut_back1 s4
        ok (v4, v3)
      else let v2 := deref_mut_back1 s4
           ok (v2, out)
    let s5 := alloc.vec.Vec.deref v1
    let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out1)
    let s7 ← pack.put s5 23#u32 s6 «at»
    let v2 := deref_mut_back2 s7
    ok (core.result.Result.Ok v2)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::false_coin]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.false_coin_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (bodies : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.U16)
  (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done first)
  | some j =>
    if first = 0#u16
    then
      let i ← lift (core.convert.num.FromUsizeU16.from j)
      let «at» ← i - 1#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 «at»
      let s := alloc.vec.Vec.deref v2
      let v3 ← Slice.index_usize bodies «at»
      let s1 := alloc.vec.Vec.deref v3
      let again ← hash.coin_commitment a j s s1
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) again ()
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v «at»
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s2 s3
      if b
      then ok (cont (iter1, j))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::false_coin]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.false_coin_loop
  (iter : core.ops.range.Range Std.U16) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (bodies : Slice (alloc.vec.Vec Std.U8)) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => keygen.KeyGen.false_coin_loop.body a v v1 bodies
      iter1 first1)
    (iter, first)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::false_coin]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.false_coin
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i ← self.s.row.n + 1#u16
  keygen.KeyGen.false_coin_loop { start := 1#u16, «end» := i } self.s.did
    self.coins self.cts_of bodies 0#u16

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::commit]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.commit
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  let first ← keygen.KeyGen.false_coin self bodies
  if first != 0#u16
  then ok (core.result.Result.Err (Abort.Party first), self)
  else
    let v ← keygen.joined bodies
    let s := alloc.vec.Vec.deref v
    let (a, a1) ← labels.salt self.s.did self.first s
    let r ← keygen.KeyGen.contribution { self with salt := a, rho := a1 }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a2 := self.run
      let s1 ←
        lift (Array.to_slice
          (Array.make 12#usize [
            99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 45#u8, 102#u8,
            114#u8, 101#u8, 115#u8, 104#u8
            ]))
      let w ← labels.draw_on a2 s1 self.view
      let len := alloc.vec.Vec.len val
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let pad ← labels.contribution_pad self.s.did self.view self.i s2 len
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
      let s4 := alloc.vec.Vec.deref pad
      let s5 ← wipe.xor s3 s4
      let s6 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
      let a3 ← hash.contribution self.s.did self.view self.i s6
      let s7 ← lift (Array.to_slice a3)
      let v1 := deref_mut_back s5
      let s8 := alloc.vec.Vec.deref v1
      let v2 ← keygen.both s7 s8
      ok (core.result.Result.Ok v2,
        { self with commit_view := self.view, salt := a, rho := a1, sd := w })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, { self with salt := a, rho := a1 })

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::agreed]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.agreed_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.U16)
  (bodies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (own1 : Slice Std.U8) (holders : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some a =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        holders a
    if l != i
    then
      let i1 ← lift (core.convert.num.FromUsizeU16.from l)
      let i2 ← i1 - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v i2
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          place
      let «at» ← lift (UScalar.cast .Usize i3)
      let i4 ← lift (core.convert.num.FromUsizeU16.from l)
      let i5 ← i4 - 1#usize
      let v2 ← Slice.index_usize bodies i5
      let i6 ← keygen.SEED_DIGEST * «at»
      let i7 ← «at» + 1#usize
      let i8 ← keygen.SEED_DIGEST * i7
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v2 { start := i6, «end» := i8 }
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s own1
      ok (cont (iter1, same && b))
    else ok (cont (iter1, same))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::agreed]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.agreed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.U16)
  (bodies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (own1 : Slice Std.U8) (holders : alloc.vec.Vec Std.U16) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => keygen.KeyGen.agreed_loop.body v i bodies place own1
      holders iter1 same1)
    (iter, same)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::agreed]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.agreed
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8))
  (m : Std.Usize) :
  Result Bool
  := do
  let place ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.held m
  let i ← lift (core.convert.num.FromUsizeU16.from self.i)
  let i1 ← i - 1#usize
  let v ← Slice.index_usize bodies i1
  let i2 ← keygen.SEED_DIGEST * m
  let i3 ← m + 1#usize
  let i4 ← keygen.SEED_DIGEST * i3
  let own1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := i2, «end» := i4 }
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.s.holders place
  let holders ← sets.members i5
  let i6 := alloc.vec.Vec.len holders
  keygen.KeyGen.agreed_loop { start := 0#usize, «end» := i6 } self.s.places
    self.i bodies place own1 holders true

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::compare]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.compare_loop.body
  (s : keygen.Setup) (i : Std.U16) (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i1 : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v1 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a5 : Array Std.U8 64#usize)
  (v7 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done same)
  | some m =>
    let b ←
      keygen.KeyGen.agreed
        {
          s,
          i,
          run := w,
          kem := w1,
          id := w2,
          round := i1,
          view := a,
          first := a1,
          sent := v,
          pairs := v1,
          held := v2,
          seeds := w3,
          coin := w4,
          coins := v3,
          cts_of := v4,
          contributions := v5,
          padded := v6,
          commit_view := a2,
          salt := a3,
          rho := a4,
          sd := w5,
          body := w6,
          kid := a5,
          record := v7,
          signer := o
        } bodies m
    ok (cont (iter1, same && b))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::compare]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.compare_loop
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup) (i : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i1 : Std.U8)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v1 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v2 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a5 : Array Std.U8 64#usize)
  (v7 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (bodies : Slice (alloc.vec.Vec Std.U8)) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => keygen.KeyGen.compare_loop.body s i w w1 w2 i1 a a1
      v v1 v2 w3 w4 v3 v4 v5 v6 a2 a3 a4 w5 w6 a5 v7 o bodies iter1 same1)
    (iter, same)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::compare]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.compare
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := alloc.vec.Vec.len self.held
  let same ←
    keygen.KeyGen.compare_loop { start := 0#usize, «end» := i } self.s 
      self.i self.run self.kem self.id self.round self.view self.first
      self.sent self.pairs self.held self.seeds self.coin self.coins
      self.cts_of self.contributions self.padded self.commit_view self.salt
      self.rho self.sd self.body self.kid self.record self.signer bodies true
  if same
  then
    let s ← lift (Array.to_slice self.coin)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::unseal]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.unseal_loop.body
  (s : keygen.Setup) (i : Std.U16)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) (j : Std.U16)
  (body : Slice Std.U8) («at» : Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (keygen.Setup × (wipe.Wiped (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, w))
  | some a =>
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let i2 ← i1 - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) s.places i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i3
    let m ← lift (UScalar.cast .Usize i4)
    let i5 ← lift (core.convert.num.FromUsizeU16.from j)
    let i6 ← i5 - 1#usize
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (Array Std.U8 32#usize))) v i6
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let seed ← hash.seal w1 i7
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
    let i8 ← 32#usize * a
    let i9 ← «at» + i8
    let i10 ← 32#usize * a
    let i11 ← «at» + i10
    let i12 ← i11 + 32#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i9, «end» := i12 }
    let s3 ← wipe.xor s1 s2
    let i13 ← 32#usize * m
    let i14 ← 32#usize * m
    let i15 ← i14 + 32#usize
    let (s4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) w { start := i13, «end» := i15 }
    let a1 := index_mut_back s3
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
    let v2 := index_mut_back1 s6
    ok (cont (iter1, v2))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::unseal]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.unseal_loop
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup) (i : Std.U16)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (j : Std.U16) (body : Slice Std.U8)
  («at» : Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (keygen.Setup × (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, w1) => keygen.KeyGen.unseal_loop.body s i v j body «at» places
      iter1 w1)
    (iter, w)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::unseal]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.unseal
  (self : keygen.KeyGen) (j : Std.U16) (body : Slice Std.U8) :
  Result keygen.KeyGen
  := do
  let i ← keygen.Setup.dealt_below self.s j self.i
  let «at» ← 32#usize * i
  let places ← keygen.Setup.deal self.s j self.i
  let i1 := alloc.vec.Vec.len places
  let (s, w) ←
    keygen.KeyGen.unseal_loop { start := 0#usize, «end» := i1 } self.s 
      self.i self.pairs self.seeds j body «at» places
  ok { self with s, seeds := w }

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::take_seeds]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.take_seeds_loop0.body
  (bodies : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.U16)
  (self : keygen.KeyGen) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × keygen.KeyGen)
    keygen.KeyGen)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 ← i - 1#usize
    let v ← Slice.index_usize bodies i1
    let s := alloc.vec.Vec.deref v
    let self1 ← keygen.KeyGen.unseal self j s
    ok (cont (iter1, self1))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::take_seeds]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.take_seeds_loop0
  (iter : core.ops.range.Range Std.U16) (self : keygen.KeyGen)
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result keygen.KeyGen
  := do
  loop
    (fun (iter1, self1) => keygen.KeyGen.take_seeds_loop0.body bodies iter1
      self1)
    (iter, self)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::take_seeds]: loop body 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.take_seeds_loop1.body
  (s : keygen.Setup) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) (keygen.Setup ×
    (wipe.Wiped (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, w, body))
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) w
        { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v m
    let a1 ← labels.seed_digest s.did a i3 seed
    let s1 ← lift (Array.to_slice a1)
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s1
    ok (cont (iter1, w, body1))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::take_seeds]: loop 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.take_seeds_loop1
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (body : alloc.vec.Vec Std.U8) :
  Result (keygen.Setup × (wipe.Wiped (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, w1, body1) => keygen.KeyGen.take_seeds_loop1.body s a v iter1
      w1 body1)
    (iter, w, body)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::take_seeds]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.take_seeds
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × keygen.KeyGen)
  := do
  let self1 ←
    keygen.KeyGen.take_seeds_loop0 { start := 1#u16, «end» := self.i } self
      bodies
  let i := alloc.vec.Vec.len self1.held
  let i1 ← keygen.SEED_DIGEST * i
  let body := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len self1.held
  let (s, w, body1) ←
    keygen.KeyGen.take_seeds_loop1 { start := 0#usize, «end» := i2 } 
      self1.s self1.first self1.held self1.seeds body
  ok (body1, { self1 with s, seeds := w })

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::seal_for]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.seal_for_loop.body
  (s : keygen.Setup) (i : Std.U16)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) (l : Std.U16)
  (places : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some a =>
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let i2 ← i1 - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) s.places i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i3
    let m ← lift (UScalar.cast .Usize i4)
    let i5 ← lift (core.convert.num.FromUsizeU16.from l)
    let i6 ← i5 - 1#usize
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (Array Std.U8 32#usize))) v i6
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places a
    let sealed ← hash.seal w1 i7
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) sealed ()
    let i8 ← 32#usize * m
    let i9 ← 32#usize * m
    let i10 ← i9 + 32#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) w
        { start := i8, «end» := i10 }
    let s3 ← wipe.xor s1 s2
    let a1 := index_mut_back s3
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s4
    ok (cont (iter1, w, body1))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::seal_for]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.seal_for_loop
  (iter : core.ops.range.Range Std.Usize) (s : keygen.Setup) (i : Std.U16)
  (v : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (w : wipe.Wiped (alloc.vec.Vec Std.U8)) (l : Std.U16)
  (body : alloc.vec.Vec Std.U8) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w1, body1) => keygen.KeyGen.seal_for_loop.body s i v l places
      iter1 w1 body1)
    (iter, w, body)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::seal_for]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.seal_for
  (self : keygen.KeyGen) (l : Std.U16) (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let places ← keygen.Setup.deal self.s self.i l
  let i := alloc.vec.Vec.len places
  keygen.KeyGen.seal_for_loop { start := 0#usize, «end» := i } self.s 
    self.i self.pairs self.seeds l body places

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::pair_with]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.pair_with
  (self : keygen.KeyGen) (j : Std.U16) (body : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  if j = self.i
  then
    let a := Array.repeat 32#usize 0#u8
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  else
    let i ← if self.i < j
            then ok self.i
            else self.i - 1#u16
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let place ← i1 - 1#usize
    let a := self.kem
    let i2 ← params.KEM * place
    let i3 ← 64#usize + i2
    let i4 ← place + 1#usize
    let i5 ← params.KEM * i4
    let i6 ← 64#usize + i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) body { start := i3, «end» := i6 }
    let received ← ext.decaps a s
    let j1 ← if j < self.i
             then ok j
             else j - 1#u16
    let i7 ← lift (core.convert.num.FromUsizeU16.from j1)
    let mine ← i7 - 1#usize
    if self.i < j
    then
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          (Array Std.U8 32#usize))) self.sent mine
      labels.pair self.s.did self.first self.i j w received
    else
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          (Array Std.U8 32#usize))) self.sent mine
      labels.pair self.s.did self.first j self.i received w

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::pair_keys]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.pair_keys_loop0.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (i10 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i11 : Std.U8)
  (a3 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v6 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (bodies : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.U16)
  (pairs : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (wipe.Wiped (Array Std.U8 32#usize)))) (alloc.vec.Vec (wipe.Wiped (Array
    Std.U8 32#usize))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o1 with
  | none => ok (done pairs)
  | some j =>
    let i12 ← lift (core.convert.num.FromUsizeU16.from j)
    let i13 ← i12 - 1#usize
    let v12 ← Slice.index_usize bodies i13
    let s := alloc.vec.Vec.deref v12
    let w7 ←
      keygen.KeyGen.pair_with
        {
          s :=
            {
              row :=
                {
                  form := i,
                  t := i1,
                  n := i2,
                  f := i3,
                  family := i4,
                  grid := i5,
                  piece := a,
                  noise := a1,
                  estimates := e,
                  test := t,
                  variance := i6,
                  bits := i7,
                  hidden := i8,
                  attempts := i9,
                  proved := b
                },
              did := a2,
              description := v,
              holders := v1,
              places := v2,
              counts := v3
            },
          i := i10,
          run := w,
          kem := w1,
          id := w2,
          round := i11,
          view := a3,
          first := a3,
          sent := v4,
          pairs := v5,
          held := v6,
          seeds := w3,
          coin := w4,
          coins := v7,
          cts_of := v8,
          contributions := v9,
          padded := v10,
          commit_view := a4,
          salt := a5,
          rho := a6,
          sd := w5,
          body := w6,
          kid := a7,
          record := v11,
          signer := o
        } j s
    let pairs1 ← alloc.vec.Vec.push pairs w7
    ok (cont (iter1, pairs1))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::pair_keys]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.pair_keys_loop0
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (i10 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i11 : Std.U8)
  (a3 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v6 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (pairs : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) :
  Result (alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, pairs1) => keygen.KeyGen.pair_keys_loop0.body i i1 i2 i3 i4 i5
      a a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 i10 w w1 w2 i11 a3 v4 v5 v6 w3 w4 v7
      v8 v9 v10 a4 a5 a6 w5 w6 a7 v11 o bodies iter1 pairs1)
    (iter, pairs)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::pair_keys]: loop body 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.KeyGen.pair_keys_loop1.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (i10 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i11 : Std.U8)
  (a3 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (pairs : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v8 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (iter : core.ops.range.Range Std.U16) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o1 with
  | none => ok (done body)
  | some l =>
    let body1 ←
      keygen.KeyGen.seal_for
        {
          s :=
            {
              row :=
                {
                  form := i,
                  t := i1,
                  n := i2,
                  f := i3,
                  family := i4,
                  grid := i5,
                  piece := a,
                  noise := a1,
                  estimates := e,
                  test := t,
                  variance := i6,
                  bits := i7,
                  hidden := i8,
                  attempts := i9,
                  proved := b
                },
              did := a2,
              description := v,
              holders := v1,
              places := v2,
              counts := v3
            },
          i := i10,
          run := w,
          kem := w1,
          id := w2,
          round := i11,
          view := a3,
          first := a3,
          sent := v4,
          pairs,
          held := v5,
          seeds := w3,
          coin := w4,
          coins := v6,
          cts_of := v7,
          contributions := v8,
          padded := v9,
          commit_view := a4,
          salt := a5,
          rho := a6,
          sd := w5,
          body := w6,
          kid := a7,
          record := v10,
          signer := o
        } l body
    ok (cont (iter1, body1))

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::pair_keys]: loop 1:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.KeyGen.pair_keys_loop1
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (i10 : Std.U16)
  (w : wipe.Wiped (Array Std.U8 64#usize))
  (w1 : wipe.Wiped (Array Std.U8 64#usize))
  (w2 : wipe.Wiped (Array Std.U8 32#usize)) (i11 : Std.U8)
  (a3 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (pairs : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))
  (v5 : alloc.vec.Vec Std.Usize) (w3 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (w4 : wipe.Wiped (Array Std.U8 32#usize))
  (v6 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v8 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 32#usize)
  (w5 : wipe.Wiped (Array Std.U8 32#usize))
  (w6 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a7 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec Std.U8) (o : Option party.Signer)
  (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => keygen.KeyGen.pair_keys_loop1.body i i1 i2 i3 i4 i5
      a a1 e t i6 i7 i8 i9 b a2 v v1 v2 v3 i10 w w1 w2 i11 a3 v4 pairs v5 w3 w4
      v6 v7 v8 v9 a4 a5 a6 w5 w6 a7 v10 o iter1 body1)
    (iter, body)

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::pair_keys]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.pair_keys
  (self : keygen.KeyGen) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × keygen.KeyGen)
  := do
  let v ← keygen.digests_of bodies
  let v1 ← keygen.tails_of bodies
  let i ← self.s.row.n + 1#u16
  let pairs ←
    keygen.KeyGen.pair_keys_loop0 { start := 1#u16, «end» := i }
      self.s.row.form self.s.row.t self.s.row.n self.s.row.f self.s.row.family
      self.s.row.grid self.s.row.piece self.s.row.noise self.s.row.estimates
      self.s.row.test self.s.row.variance self.s.row.bits self.s.row.hidden
      self.s.row.attempts self.s.row.proved self.s.did self.s.description
      self.s.holders self.s.places self.s.counts self.i self.run self.kem
      self.id self.round self.view self.sent self.pairs self.held self.seeds
      self.coin v v1 self.contributions self.padded self.commit_view 
      self.salt self.rho self.sd self.body self.kid self.record self.signer
      bodies (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize)))
  let i1 ← keygen.Setup.body_len self.s 2#u8 self.i
  let body := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← self.s.row.n + 1#u16
  let body1 ←
    keygen.KeyGen.pair_keys_loop1 { start := 1#u16, «end» := i2 }
      self.s.row.form self.s.row.t self.s.row.n self.s.row.f self.s.row.family
      self.s.row.grid self.s.row.piece self.s.row.noise self.s.row.estimates
      self.s.row.test self.s.row.variance self.s.row.bits self.s.row.hidden
      self.s.row.attempts self.s.row.proved self.s.did self.s.description
      self.s.holders self.s.places self.s.counts self.i self.run self.kem
      self.id self.round self.view self.sent pairs self.held self.seeds
      self.coin v v1 self.contributions self.padded self.commit_view 
      self.salt self.rho self.sd self.body self.kid self.record self.signer
      body
  ok (body1, { self with first := self.view, pairs, coins := v, cts_of := v1 })

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::step]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.step
  (self : keygen.KeyGen) (r : Std.U8) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.KeyGen)
  := do
  match r with
  | 1#uscalar =>
    let (v, self1) ← keygen.KeyGen.pair_keys self bodies
    ok (core.result.Result.Ok v, self1)
  | 2#uscalar =>
    let (v, self1) ← keygen.KeyGen.take_seeds self bodies
    ok (core.result.Result.Ok v, self1)
  | 3#uscalar => let r1 ← keygen.KeyGen.compare self bodies
                 ok (r1, self)
  | 4#uscalar => keygen.KeyGen.commit self bodies
  | 5#uscalar =>
    let v ← keygen.digests_of bodies
    let v1 ← keygen.tails_of bodies
    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
      { self with contributions := v, padded := v1 })
  | 6#uscalar =>
    let a := self.sd
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v, self)
  | _ => keygen.KeyGen.load self bodies

/-- [rime_wider::keygen::{rime_wider::keygen::KeyGen}::reply]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.KeyGen.reply
  (self : keygen.KeyGen) (request : Slice Std.U8) :
  Result (core.result.Result keygen.Next Abort)
  := do
  if self.round > 8#u8
  then ok (core.result.Result.Err Abort.Refused)
  else
    let r ← keygen.KeyGen.split self request self.round
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if self.round = 8#u8
      then keygen.KeyGen.finished self request
      else
        let a ← labels.view self.view self.round request
        let s := alloc.vec.Vec.deref val
        let (r1, self1) ←
          keygen.KeyGen.step { self with view := a } self.round s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i ← self.round + 1#u8
          let i1 ← self.round + 1#u8
          let (r2, self2) ←
            keygen.KeyGen.entry { self1 with round := i } i1 val1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            ok (core.result.Result.Ok (keygen.Next.Send self2 val2))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              keygen.Next (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.Next (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Next (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::certified]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.certified_loop.body
  (i : Std.U8) (i1 : Std.U16) (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize)
  (i5 : Std.U32) (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) (iter : core.ops.range.Range Std.U16)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some j =>
    if fine
    then
      let i10 ← j - 1#u16
      let i11 ← lift (core.convert.num.FromUsizeU16.from i10)
      let i12 ← keygen.SIGNATURE * i11
      let «at» ← 64#usize + i12
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let msg ← labels.entry a2 kid 8#u8 j s
      let s1 ←
        keygen.Setup.identity
          {
            row :=
              {
                form := i,
                t := i1,
                n := i2,
                f := i3,
                family := i4,
                grid := i5,
                piece := a,
                noise := a1,
                estimates := e,
                test := t,
                variance := i6,
                bits := i7,
                hidden := i8,
                attempts := i9,
                proved := b
              },
            did := a2,
            description := v,
            holders := v1,
            places := v2,
            counts := v3
          } j
      let s2 ← lift (Array.to_slice keygen.CONTEXT)
      let s3 ← lift (Array.to_slice msg)
      let i13 ← «at» + keygen.SIGNATURE
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) certificate
          { start := «at», «end» := i13 }
      let fine1 ← ext.verify s1 s2 s3 s4
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime_wider::keygen::certified]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.certified_loop
  (iter : core.ops.range.Range Std.U16) (i : Std.U8) (i1 : Std.U16)
  (i2 : Std.U16) (i3 : Std.U16) (i4 : Std.Usize) (i5 : Std.U32)
  (a : Array (Std.U64 × Std.U64) 2#usize)
  (a1 : Array (Std.U64 × Std.U64) 2#usize) (e : params.Estimates)
  (t : params.Test) (i6 : Std.U64) (i7 : Std.U32) (i8 : Std.U64)
  (i9 : Std.Usize) (b : Bool) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Std.Usize × Std.Usize)) (kid : Array Std.U8 64#usize)
  (certificate : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => keygen.certified_loop.body i i1 i2 i3 i4 i5 a a1 e t
      i6 i7 i8 i9 b a2 v v1 v2 v3 kid certificate iter1 fine1)
    (iter, fine)

/-- [rime_wider::keygen::certified]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.certified
  (s : keygen.Setup) (kid : Array Std.U8 64#usize) (certificate : Slice Std.U8)
  :
  Result Bool
  := do
  let i ← s.row.n + 1#u16
  keygen.certified_loop { start := 1#u16, «end» := i } s.row.form s.row.t
    s.row.n s.row.f s.row.family s.row.grid s.row.piece s.row.noise
    s.row.estimates s.row.test s.row.variance s.row.bits s.row.hidden
    s.row.attempts s.row.proved s.did s.description s.holders s.places 
    s.counts kid certificate true

/-- [rime_wider::keygen::checked]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.checked
  (s : keygen.Setup) (row : params.Row) (record : Slice Std.U8)
  (certificate : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← group.comes_from row record s.did
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len certificate
    let i1 ← params.Row.parties s.row
    let i2 ← keygen.SIGNATURE * i1
    let i3 ← 64#usize + i2
    if i != i3
    then ok (core.result.Result.Err Abort.Refused)
    else
      let first := Array.repeat 64#usize 0#u8
      let rho := Array.repeat 32#usize 0#u8
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut first)
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) certificate
          { «end» := 64#usize }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut rho)
      let i4 ← keygen.NAME
      let i5 ← i4 + 32#usize
      let i6 ← keygen.NAME
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record
          { start := i6, «end» := i5 }
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let first1 := to_slice_mut_back s3
      let rho1 := to_slice_mut_back1 s6
      let a ← group.id row record
      let kid ← labels.key_identifier s.did first1 rho1 a
      let b ← keygen.certified s kid certificate
      if b
      then group.Group.read_row record row
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::check_record]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.check_record
  (description : Slice Std.U8) (record : Slice Std.U8)
  (certificate : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← keygen.Setup.keys description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← params.Row.Insts.CoreCloneClone.clone val.row
    keygen.checked val r1 record certificate
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::bodies_of]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.bodies_of_loop.body
  (entries : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize entries j
    let v1 ← Slice.index_usize entries j
    let i := alloc.vec.Vec.len v1
    let i1 ← i - keygen.SIGNATURE
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := i1 }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, out1))

/-- [rime_wider::keygen::bodies_of]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.bodies_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (entries : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.bodies_of_loop.body entries iter1 out1)
    (iter, out)

/-- [rime_wider::keygen::bodies_of]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.bodies_of
  (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len entries
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len entries
  keygen.bodies_of_loop { start := 0#usize, «end» := i1 } entries out

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::on]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.on
  (s : keygen.Setup) (row : params.Row) : Result keygen.Relay := do
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 64#usize 0#u8
  let a3 := Array.repeat 32#usize 0#u8
  let a4 := Array.repeat 64#usize 0#u8
  ok
    {
      s,
      row,
      round := 1#u8,
      view := s.did,
      first := a,
      commit_view := a1,
      salt := a2,
      rho := a3,
      contributions := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
      padded := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
      kid := a4
    }

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::new]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.new
  (description : Slice Std.U8) :
  Result (core.result.Result keygen.Relay Abort)
  := do
  let r ← keygen.Setup.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let row ← params.Row.Insts.CoreCloneClone.clone val.row
    let r1 ← keygen.Relay.on val row
    ok (core.result.Result.Ok r1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Relay (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::takes]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.takes
  (self : keygen.Relay) (j : Std.U16) (entry : Slice Std.U8) :
  Result Bool
  := do
  if j = 0#u16
  then ok false
  else
    if j > self.s.row.n
    then ok false
    else
      if self.round > 8#u8
      then ok false
      else
        let len ← keygen.Setup.body_len self.s self.round j
        let i := Slice.len entry
        let i1 ← len + keygen.SIGNATURE
        if i != i1
        then ok false
        else
          let «over» ← if self.round = 8#u8
                     then ok self.kid
                     else ok self.view
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) entry
              { «end» := len }
          let msg ← labels.entry self.s.did «over» self.round j s
          let s1 ← keygen.Setup.identity self.s j
          let s2 ← lift (Array.to_slice keygen.CONTEXT)
          let s3 ← lift (Array.to_slice msg)
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
              { start := len }
          ext.verify s1 s2 s3 s4

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::takes_all]: loop body 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop_body]
def _root_.rime_wider.keygen.Relay.takes_all_loop.body
  (self : keygen.Relay) (entries : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    if fine
    then
      let i ← lift (UScalar.cast .U16 a)
      let i1 ← i + 1#u16
      let v ← Slice.index_usize entries a
      let s := alloc.vec.Vec.deref v
      let fine1 ← keygen.Relay.takes self i1 s
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::takes_all]: loop 0:
    Source: 'rime-wider/src/keygen.rs' -/
@[rust_loop]
def _root_.rime_wider.keygen.Relay.takes_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Relay)
  (entries : Slice (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => keygen.Relay.takes_all_loop.body self entries iter1
      fine1)
    (iter, fine)

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::takes_all]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.takes_all
  (self : keygen.Relay) (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len entries
  keygen.Relay.takes_all_loop { start := 0#usize, «end» := i } self entries
    true

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::identifier]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.identifier
  (self : keygen.Relay) (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let bodies ← keygen.bodies_of entries
  let s := alloc.vec.Vec.deref self.contributions
  let s1 := alloc.vec.Vec.deref self.padded
  let s2 := alloc.vec.Vec.deref bodies
  let r ← keygen.Setup.opened self.s self.commit_view s s1 s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s3 := alloc.vec.Vec.deref val
    let record ← keygen.Setup.recorded self.s self.row self.rho self.salt s3
    let s4 := alloc.vec.Vec.deref record
    let a ← group.id self.row s4
    let a1 ← labels.key_identifier self.s.did self.first self.rho a
    ok (core.result.Result.Ok a1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::keep]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.keep
  (self : keygen.Relay) (r : Std.U8) (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result keygen.Relay
  := do
  if r = 1#u8
  then ok { self with first := self.view }
  else
    if r = 4#u8
    then
      let v ← keygen.bodies_of entries
      let s := alloc.vec.Vec.deref v
      let v1 ← keygen.joined s
      let s1 := alloc.vec.Vec.deref v1
      let (a, a1) ← labels.salt self.s.did self.first s1
      ok { self with commit_view := self.view, salt := a, rho := a1 }
    else
      if r = 5#u8
      then
        let bodies ← keygen.bodies_of entries
        let s := alloc.vec.Vec.deref bodies
        let v ← keygen.digests_of s
        let s1 := alloc.vec.Vec.deref bodies
        let v1 ← keygen.tails_of s1
        ok { self with contributions := v, padded := v1 }
      else ok self

/-- [rime_wider::keygen::{rime_wider::keygen::Relay}::round]:
    Source: 'rime-wider/src/keygen.rs' -/
def _root_.rime_wider.keygen.Relay.impl.round
  (self : keygen.Relay) (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × keygen.Relay)
  := do
  let i := Slice.len entries
  let i1 ← params.Row.parties self.s.row
  if i != i1
  then ok (core.result.Result.Err Abort.Refused, self)
  else
    if self.round > 8#u8
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let b ← keygen.Relay.takes_all self entries
      if b
      then
        if self.round = 7#u8
        then
          let r ← keygen.Relay.identifier self entries
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let all ← keygen.joined entries
            let s := alloc.vec.Vec.deref all
            let a ← labels.view self.view self.round s
            let self1 ←
              keygen.Relay.keep { self with view := a, kid := val } self.round
                entries
            let i2 ← self.round + 1#u8
            ok (core.result.Result.Ok all, { self1 with round := i2 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r1, self)
        else
          let all ← keygen.joined entries
          let s := alloc.vec.Vec.deref all
          let a ← labels.view self.view self.round s
          let self1 ←
            keygen.Relay.keep { self with view := a } self.round entries
          let i2 ← self.round + 1#u8
          ok (core.result.Result.Ok all, { self1 with round := i2 })
      else ok (core.result.Result.Err Abort.Nobody, self)

end rime_wider
