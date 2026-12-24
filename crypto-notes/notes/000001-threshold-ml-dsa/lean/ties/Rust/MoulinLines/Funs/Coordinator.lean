-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Batch
import Rust.MoulinLines.Funs.CoreSrcSliceCmp
import Rust.MoulinLines.Funs.Hash
import Rust.MoulinLines.Funs.PackedDesk
import Rust.MoulinLines.Funs.PackedLayout
import Rust.MoulinLines.Funs.PackedMod
import Rust.MoulinLines.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::coordinator::rows]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.rows_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (cuts : Slice moulin_majority.wire.Cut)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let c ← Slice.index_usize cuts j
    let s ← moulin_majority.wire.Cut.at c 0#usize
    let rows1 ← moulin_core.pack.read_into moulin_corefieldScalarInst s rows
    ok (cont (iter1, rows1))

/-- [moulin_lines::coordinator::rows]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.rows_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (cuts : Slice moulin_majority.wire.Cut) (rows : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => coordinator.rows_loop.body
      moulin_corefieldScalarInst cuts iter1 rows1)
    (iter, rows)

/-- [moulin_lines::coordinator::rows]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.rows
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (cuts : Slice moulin_majority.wire.Cut) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len cuts
  coordinator.rows_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } cuts (alloc.vec.Vec.new F)

/-- [moulin_lines::coordinator::consistent]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.consistent_loop0.body
  (k : moulin_majority.group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (fit : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (cuts : Slice moulin_majority.wire.Cut) (due : alloc.vec.Vec Std.U8)
  (row : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (found : moulin_majority.select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.select.Findings) moulin_majority.select.Findings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let c ← Slice.index_usize cuts j
    let s ← moulin_majority.wire.Cut.at c 0#usize
    let i3 ← row * j
    let i4 ← j + 1#usize
    let i5 ← row * i4
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        due { start := i3, «end» := i5 }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then
      let i6 ←
        moulin_majority.group.Group.point
          {
            kind := k,
            old := v,
            new := i,
            f := fit,
            new_f := i1,
            k := i2,
            holders := v1,
            joining := v2
          } j
      let v3 ← alloc.vec.Vec.push found.cheaters i6
      ok (cont (iter1, { found with cheaters := v3 }))
    else ok (cont (iter1, found))

/-- [moulin_lines::coordinator::consistent]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.consistent_loop0
  (iter : core.ops.range.Range Std.Usize) (k : moulin_majority.group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (fit : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (cuts : Slice moulin_majority.wire.Cut) (due : alloc.vec.Vec Std.U8)
  (found : moulin_majority.select.Findings) (row : Std.Usize) :
  Result moulin_majority.select.Findings
  := do
  loop
    (fun (iter1, found1) => coordinator.consistent_loop0.body k v i fit i1 i2
      v1 v2 cuts due row iter1 found1)
    (iter, found)

/-- [moulin_lines::coordinator::consistent]: loop body 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.consistent_loop1.body
  (cuts : Slice moulin_majority.wire.Cut)
  (rows : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (misfit : alloc.vec.Vec moulin_majority.decode.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_majority.decode.Column)) (alloc.vec.Vec
    moulin_majority.decode.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done misfit)
  | some k =>
    let s := alloc.vec.Vec.deref rows
    let i := Slice.len cuts
    let v ←
      moulin_majority.coordinator.column
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s i k
    let misfit1 ← alloc.vec.Vec.push misfit (moulin_majority.decode.Column.Q v)
    ok (cont (iter1, misfit1))

/-- [moulin_lines::coordinator::consistent]: loop 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.consistent_loop1
  (iter : core.ops.range.Range Std.Usize)
  (cuts : Slice moulin_majority.wire.Cut)
  (misfit : alloc.vec.Vec moulin_majority.decode.Column)
  (rows : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_majority.decode.Column)
  := do
  loop
    (fun (iter1, misfit1) => coordinator.consistent_loop1.body cuts rows iter1
      misfit1)
    (iter, misfit)

/-- [moulin_lines::coordinator::consistent]: loop body 2:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.consistent_loop2.body
  (cuts : Slice moulin_majority.wire.Cut)
  (rows : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (misfit : alloc.vec.Vec moulin_majority.decode.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_majority.decode.Column)) (alloc.vec.Vec
    moulin_majority.decode.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done misfit)
  | some k =>
    let s := alloc.vec.Vec.deref rows
    let i := Slice.len cuts
    let v ←
      moulin_majority.coordinator.column
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s i k
    let misfit1 ← alloc.vec.Vec.push misfit (moulin_majority.decode.Column.P v)
    ok (cont (iter1, misfit1))

/-- [moulin_lines::coordinator::consistent]: loop 2:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.consistent_loop2
  (iter : core.ops.range.Range Std.Usize)
  (cuts : Slice moulin_majority.wire.Cut)
  (misfit : alloc.vec.Vec moulin_majority.decode.Column)
  (rows : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_majority.decode.Column)
  := do
  loop
    (fun (iter1, misfit1) => coordinator.consistent_loop2.body cuts rows iter1
      misfit1)
    (iter, misfit)

/-- [moulin_lines::coordinator::consistent]: loop body 3:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.consistent_loop3.body
  (cuts : Slice moulin_majority.wire.Cut)
  (rows : alloc.vec.Vec moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize)
  (misfit : alloc.vec.Vec moulin_majority.decode.Column) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_majority.decode.Column)) (alloc.vec.Vec
    moulin_majority.decode.Column))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done misfit)
  | some k =>
    let s := alloc.vec.Vec.deref rows
    let i := Slice.len cuts
    let v ←
      moulin_majority.coordinator.column
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s i k
    let misfit1 ← alloc.vec.Vec.push misfit (moulin_majority.decode.Column.Q v)
    ok (cont (iter1, misfit1))

/-- [moulin_lines::coordinator::consistent]: loop 3:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.consistent_loop3
  (iter : core.ops.range.Range Std.Usize)
  (cuts : Slice moulin_majority.wire.Cut)
  (misfit : alloc.vec.Vec moulin_majority.decode.Column)
  (rows : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_majority.decode.Column)
  := do
  loop
    (fun (iter1, misfit1) => coordinator.consistent_loop3.body cuts rows iter1
      misfit1)
    (iter, misfit)

/-- [moulin_lines::coordinator::consistent]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.consistent
  (field : moulin_majority.wire.Field) (group : moulin_majority.group.Group)
  (cuts : Slice moulin_majority.wire.Cut) (due : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8)
    moulin_majority.coordinator.Failure) × (alloc.vec.Vec Std.U8))
  := do
  let found ← moulin_majority.select.Findings.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len due
  let i1 := Slice.len cuts
  let row ← i / i1
  let b ← alloc.vec.Vec.is_empty Global due
  let i2 ← if b
           then ok 0#usize
           else ok (Slice.len cuts)
  let found1 ←
    coordinator.consistent_loop0 { start := 0#usize, «end» := i2 } group.kind
      group.old group.new group.f group.new_f group.k group.holders
      group.joining cuts due found row
  let b1 ← alloc.vec.Vec.is_empty Global found1.cheaters
  if b1
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.pack.Vector)) field.entry 0#usize
    let b2 ← alloc.vec.Vec.is_empty Global v
    if b2
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.pack.Vector)) field.entry 0#usize
      let b3 ← alloc.vec.Vec.is_empty Global v1
      if b3
      then
        let b4 ←
          alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new
            moulin_majority.decode.Column)
        if b4
        then
          let b5 ←
            moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
              field.route moulin_majority.wire.Route.Spread
          if b5
          then
            let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
            let s1 ← moulin_majority.wire.Field.spread field group s
            let v2 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) s1
            let s2 := alloc.vec.Vec.deref v2
            let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
          else
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
              alloc.vec.Vec.new Std.U8)
        else
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
          ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
            {
              found1
                with
                misfit :=
                  (some
                    {
                      parties := v2,
                      degree := group.f,
                      values :=
                        (alloc.vec.Vec.new moulin_majority.decode.Column)
                    })
            }), due)
      else
        let rows ←
          coordinator.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
            cuts
        let s := alloc.vec.Vec.deref group.old
        let f ←
          moulin_core.shamir.Fit.at_zero
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s group.f
        let s1 := alloc.vec.Vec.deref rows
        let o ←
          moulin_core.shamir.Fit.open
            moulin_core.field.Fq.Insts.Moulin_coreFieldScalar f s1
        match o with
        | none =>
          let i3 := alloc.vec.Vec.len rows
          let i4 := Slice.len cuts
          let i5 ← i3 / i4
          let misfit ←
            coordinator.consistent_loop1 { start := 0#usize, «end» := i5 } cuts
              (alloc.vec.Vec.new moulin_majority.decode.Column) rows
          let b4 ← alloc.vec.Vec.is_empty Global misfit
          if b4
          then
            let b5 ←
              moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                field.route moulin_majority.wire.Route.Spread
            if b5
            then
              let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
              let s3 ← moulin_majority.wire.Field.spread field group s2
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s3
              let s4 := alloc.vec.Vec.deref v2
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
            else
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                alloc.vec.Vec.new Std.U8)
          else
            let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
            ok (core.result.Result.Err
              (moulin_majority.coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      { parties := v2, degree := group.f, values := misfit })
              }), due)
        | some opened =>
          let s2 := alloc.vec.Vec.deref opened
          let values ←
            moulin_core.pack.write_values
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
          let b4 ←
            alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new
              moulin_majority.decode.Column)
          if b4
          then
            let b5 ←
              moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                field.route moulin_majority.wire.Route.Spread
            if b5
            then
              let s3 := alloc.vec.Vec.deref values
              let s4 ← moulin_majority.wire.Field.spread field group s3
              let v2 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s4
              let s5 := alloc.vec.Vec.deref v2
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
              ok (core.result.Result.Ok values, due1)
            else ok (core.result.Result.Ok values, alloc.vec.Vec.new Std.U8)
          else
            let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
            ok (core.result.Result.Err
              (moulin_majority.coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      {
                        parties := v2,
                        degree := group.f,
                        values :=
                          (alloc.vec.Vec.new moulin_majority.decode.Column)
                      })
              }), due)
    else
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec moulin_core.pack.Vector)) field.entry 0#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.pack.Vector) v1 0#usize
      let i3 ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
      if v2.modulus = i3
      then
        let rows ←
          coordinator.rows moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
            cuts
        let s := alloc.vec.Vec.deref group.old
        let f ←
          moulin_core.shamir.Fit.at_zero
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s group.f
        let s1 := alloc.vec.Vec.deref rows
        let o ←
          moulin_core.shamir.Fit.open
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar f s1
        match o with
        | none =>
          let i4 := alloc.vec.Vec.len rows
          let i5 := Slice.len cuts
          let i6 ← i4 / i5
          let misfit ←
            coordinator.consistent_loop2 { start := 0#usize, «end» := i6 } cuts
              (alloc.vec.Vec.new moulin_majority.decode.Column) rows
          let b3 ← alloc.vec.Vec.is_empty Global misfit
          if b3
          then
            let b4 ←
              moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                field.route moulin_majority.wire.Route.Spread
            if b4
            then
              let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
              let s3 ← moulin_majority.wire.Field.spread field group s2
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s3
              let s4 := alloc.vec.Vec.deref v3
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
            else
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                alloc.vec.Vec.new Std.U8)
          else
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
            ok (core.result.Result.Err
              (moulin_majority.coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      { parties := v3, degree := group.f, values := misfit })
              }), due)
        | some opened =>
          let s2 := alloc.vec.Vec.deref opened
          let values ←
            moulin_core.pack.write_values
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
          let b3 ←
            alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new
              moulin_majority.decode.Column)
          if b3
          then
            let b4 ←
              moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                field.route moulin_majority.wire.Route.Spread
            if b4
            then
              let s3 := alloc.vec.Vec.deref values
              let s4 ← moulin_majority.wire.Field.spread field group s3
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s4
              let s5 := alloc.vec.Vec.deref v3
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
              ok (core.result.Result.Ok values, due1)
            else ok (core.result.Result.Ok values, alloc.vec.Vec.new Std.U8)
          else
            let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
            ok (core.result.Result.Err
              (moulin_majority.coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      {
                        parties := v3,
                        degree := group.f,
                        values :=
                          (alloc.vec.Vec.new moulin_majority.decode.Column)
                      })
              }), due)
      else
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec moulin_core.pack.Vector)) field.entry 0#usize
        let b3 ← alloc.vec.Vec.is_empty Global v3
        if b3
        then
          let b4 ←
            alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new
              moulin_majority.decode.Column)
          if b4
          then
            let b5 ←
              moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                field.route moulin_majority.wire.Route.Spread
            if b5
            then
              let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
              let s1 ← moulin_majority.wire.Field.spread field group s
              let v4 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  U8.Insts.ZeroizeDefaultIsZeroes) s1
              let s2 := alloc.vec.Vec.deref v4
              let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
            else
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                alloc.vec.Vec.new Std.U8)
          else
            let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
            ok (core.result.Result.Err
              (moulin_majority.coordinator.Failure.Found
              {
                found1
                  with
                  misfit :=
                    (some
                      {
                        parties := v4,
                        degree := group.f,
                        values :=
                          (alloc.vec.Vec.new moulin_majority.decode.Column)
                      })
              }), due)
        else
          let rows ←
            coordinator.rows moulin_core.field.Fq.Insts.Moulin_coreFieldScalar
              cuts
          let s := alloc.vec.Vec.deref group.old
          let f ←
            moulin_core.shamir.Fit.at_zero
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s group.f
          let s1 := alloc.vec.Vec.deref rows
          let o ←
            moulin_core.shamir.Fit.open
              moulin_core.field.Fq.Insts.Moulin_coreFieldScalar f s1
          match o with
          | none =>
            let i4 := alloc.vec.Vec.len rows
            let i5 := Slice.len cuts
            let i6 ← i4 / i5
            let misfit ←
              coordinator.consistent_loop3 { start := 0#usize, «end» := i6 }
                cuts (alloc.vec.Vec.new moulin_majority.decode.Column) rows
            let b4 ← alloc.vec.Vec.is_empty Global misfit
            if b4
            then
              let b5 ←
                moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                  field.route moulin_majority.wire.Route.Spread
              if b5
              then
                let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
                let s3 ← moulin_majority.wire.Field.spread field group s2
                let v4 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) s3
                let s4 := alloc.vec.Vec.deref v4
                let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), due1)
              else
                ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                  alloc.vec.Vec.new Std.U8)
            else
              let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
              ok (core.result.Result.Err
                (moulin_majority.coordinator.Failure.Found
                {
                  found1
                    with
                    misfit :=
                      (some
                        { parties := v4, degree := group.f, values := misfit })
                }), due)
          | some opened =>
            let s2 := alloc.vec.Vec.deref opened
            let values ←
              moulin_core.pack.write_values
                moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
            let b4 ←
              alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new
                moulin_majority.decode.Column)
            if b4
            then
              let b5 ←
                moulin_majority.wire.Route.Insts.CoreCmpPartialEqRoute.eq
                  field.route moulin_majority.wire.Route.Spread
              if b5
              then
                let s3 := alloc.vec.Vec.deref values
                let s4 ← moulin_majority.wire.Field.spread field group s3
                let v4 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    U8.Insts.ZeroizeDefaultIsZeroes) s4
                let s5 := alloc.vec.Vec.deref v4
                let due1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
                ok (core.result.Result.Ok values, due1)
              else ok (core.result.Result.Ok values, alloc.vec.Vec.new Std.U8)
            else
              let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 group.old
              ok (core.result.Result.Err
                (moulin_majority.coordinator.Failure.Found
                {
                  found1
                    with
                    misfit :=
                      (some
                        {
                          parties := v4,
                          degree := group.f,
                          values :=
                            (alloc.vec.Vec.new moulin_majority.decode.Column)
                        })
                }), due)
  else
    ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
      found1), due)

/-- [moulin_lines::coordinator::{impl core::ops::drop::Drop for moulin_lines::coordinator::Preparing<P>}::drop]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.Insts.CoreOpsDropDrop.drop
  {P : Type} (self : coordinator.Preparing P) :
  Result (coordinator.Preparing P)
  := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.strings
  ok { self with strings := a }

/-- Trait implementation: [moulin_lines::coordinator::{impl core::ops::drop::Drop for moulin_lines::coordinator::Preparing<P>}]
    Source: 'moulin/lines/src/coordinator.rs' -/
@[reducible]
def _root_.moulin_lines.coordinator.Preparing.Insts.CoreOpsDropDrop (P : Type) : core.ops.drop.Drop
  (coordinator.Preparing P) := {
  drop := coordinator.Preparing.Insts.CoreOpsDropDrop.drop
}

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::start]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.start
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (on : moulin_majority.committee.Shared)
  (task : moulin_majority.committee.Task) (suite1 : suite.Suite)
  (strings : Array (Array Std.U8 64#usize) 2#usize) :
  Result ((coordinator.Preparing P) × (alloc.vec.Vec Std.U8))
  := do
  let follower ←
    moulin_majority.prepare.Prepare.follow moulin_majorityprepareProgramInst
      task on.key
  let bytes ← moulin_majority.committee.Task.write task
  let desk ←
    if task.group.k = 0#usize
    then ok none
    else
      do
      let l ← packed.layout.Layout.of task suite1.profile
      let d ← packed.desk.Desk.new l
      ok (some d)
  let s ← moulin_majority.committee.Shared.Insts.CoreCloneClone.clone on
  ok
    ({
       task,
       on := s,
       follower,
       strings,
       nonces := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       seeds := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       commitments := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       digests := (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U8 64#usize))),
       replies := (alloc.vec.Vec.new moulin_majority.wire.Reply),
       rounded := (alloc.vec.Vec.new moulin_core.field.Fq),
       binds := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
       desk,
       due := (alloc.vec.Vec.new Std.U8),
       ended := false
     }, bytes)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::channel]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.channel
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P) :
  Result moulin_majority.channel.Channel
  := do
  let e ←
    moulin_majority.prepare.Prepare.impl.early
      moulin_majorityprepareProgramInst self.follower
  ok e.ch

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::group]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.group
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P) :
  Result moulin_majority.group.Group
  := do
  let e ←
    moulin_majority.prepare.Prepare.impl.early
      moulin_majorityprepareProgramInst self.follower
  ok e.ch.group

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::live]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.live
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (i : Std.Usize) :
  Result (Slice moulin_core.field.Fq)
  := do
  let e ←
    moulin_majority.prepare.Prepare.impl.early
      moulin_majorityprepareProgramInst self.follower
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      e.audit.live i
  let i1 ← moulin_core.dist.COORDINATES * c
  let i2 ← c + 1#usize
  let i3 ← moulin_core.dist.COORDINATES * i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fq) self.rounded { start := i1, «end» := i3 }

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::images]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.images_loop.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (g : moulin_majority.group.Group)
  (i : Std.Usize) (a : Array Std.Usize 2#usize) (i1 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v5 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v6 : alloc.vec.Vec moulin_core.field.Fq)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v8 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (images : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done images)
  | some i2 =>
    let s1 ←
      coordinator.Preparing.live moulin_majorityprepareProgramInst
        {
          task :=
            {
              group := g,
              attempts := i,
              extra := a,
              audits := i1,
              params := p,
              sealed := b,
              parts := v
            },
          on := s,
          follower := p1,
          strings := a1,
          nonces := v1,
          seeds := v2,
          commitments := v3,
          digests := v4,
          replies := v5,
          rounded := v6,
          binds := v7,
          desk := o,
          due := v8,
          ended := b1
        } i2
    let s2 ← moulin_majority.sign.image s.key s1
    let v9 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v9
    let images1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fq.Insts.CoreCloneClone
        images s3
    ok (cont (iter1, images1))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::images]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.images_loop
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (g : moulin_majority.group.Group) (i : Std.Usize)
  (a : Array Std.Usize 2#usize) (i1 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v5 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v6 : alloc.vec.Vec moulin_core.field.Fq)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v8 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (images : alloc.vec.Vec moulin_core.field.Fq) :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, images1) => coordinator.Preparing.images_loop.body
      moulin_majorityprepareProgramInst g i a i1 p b v s p1 a1 v1 v2 v3 v4 v5
      v6 v7 o v8 b1 iter1 images1)
    (iter, images)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::images]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.images
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let images ←
    coordinator.Preparing.images_loop moulin_majorityprepareProgramInst
      { start := 0#usize, «end» := self.task.attempts } self.task.group
      self.task.attempts self.task.extra self.task.audits self.task.params
      self.task.sealed self.task.parts self.on self.follower self.strings
      self.nonces self.seeds self.commitments self.digests self.replies
      self.rounded self.binds self.desk self.due self.ended (alloc.vec.Vec.new
      moulin_core.field.Fq)
  let s := alloc.vec.Vec.deref images
  moulin_core.pack.write_values
    moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::false_lists]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.false_lists_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (cuts : Slice moulin_majority.wire.Cut) (c : moulin_majority.channel.Channel)
  (group : moulin_majority.group.Group) (rounders : alloc.vec.Vec Std.Usize)
  (seeds : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (named : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done named)
  | some d =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        rounders d
    let s ← lift (Array.to_slice c.session)
    let a ← moulin_majority.group.Group.number group i
    let c1 ← Slice.index_usize cuts i
    let i1 ← 2#usize * batch.PIECE_FIELD
    let s1 ← moulin_majority.wire.Cut.at c1 i1
    let hash1 ← hash.bind s a s1
    let s2 := alloc.vec.Vec.deref seeds
    let b ← moulin_majority.group.has s2 i
    if b
    then
      let i2 ← moulin_majority.group.Group.point group i
      let named1 ← alloc.vec.Vec.push named i2
      ok (cont (iter1, named1))
    else
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v i
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 hash1 v1
      if b1
      then
        let i2 ← moulin_majority.group.Group.point group i
        let named1 ← alloc.vec.Vec.push named i2
        ok (cont (iter1, named1))
      else ok (cont (iter1, named))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::false_lists]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.false_lists_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (cuts : Slice moulin_majority.wire.Cut) (c : moulin_majority.channel.Channel)
  (group : moulin_majority.group.Group) (named : alloc.vec.Vec Std.U8)
  (rounders : alloc.vec.Vec Std.Usize) (seeds : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, named1) => coordinator.Preparing.false_lists_loop.body v cuts
      c group rounders seeds iter1 named1)
    (iter, named)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::false_lists]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.false_lists
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (cuts : Slice moulin_majority.wire.Cut) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let e ←
    moulin_majority.prepare.Prepare.impl.early
      moulin_majorityprepareProgramInst self.follower
  let rounders ← moulin_majority.group.Group.rounders self.task.group
  let s := alloc.vec.Vec.deref self.nonces
  let s1 := alloc.vec.Vec.deref self.seeds
  let seeds ←
    moulin_majority.rounding.Audit.false_seeds e.audit self.task.group s s1
      cuts
  let i := alloc.vec.Vec.len rounders
  coordinator.Preparing.false_lists_loop { start := 0#usize, «end» := i }
    self.binds cuts e.ch self.task.group (alloc.vec.Vec.new Std.U8) rounders
    seeds

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::early]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.early_loop.body
  (b : Bool) (fields : Slice moulin_majority.wire.Field)
  (cuts : alloc.vec.Vec moulin_majority.wire.Cut) (round : Std.Usize)
  (bound : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2, v3, digests))
  | some j =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_majority.wire.Cut) cuts j
    let i := Slice.len fields
    let a ← moulin_majority.coordinator.digest c i
    let digests1 ← alloc.vec.Vec.push digests a
    let (v4, v5, v6, iter2) ←
      if round = 1#usize
      then
        do
        let c1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_majority.wire.Cut) cuts j
        let s ← moulin_majority.wire.Cut.at c1 0#usize
        let v7 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v8 ← alloc.vec.Vec.push v v7
        ok (v8, v2, v3, iter1)
      else
        do
        let (v7, v8) ←
          if round = 2#usize
          then
            do
            let c1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_majority.wire.Cut) cuts j
            let i1 := Slice.len fields
            let i2 ← i1 - 2#usize
            let i3 ← 2#usize * i2
            let s ← moulin_majority.wire.Cut.at c1 i3
            let v9 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let v10 ← alloc.vec.Vec.push v2 v9
            let c2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_majority.wire.Cut) cuts j
            let i4 ← 2#usize * bound
            let s1 ← moulin_majority.wire.Cut.at c2 i4
            let v11 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            let v12 ← alloc.vec.Vec.push v3 v11
            ok (v10, v12)
          else ok (v2, v3)
        ok (v, v7, v8, iter1)
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← 1#usize + i1
    if round = i2
    then
      let c1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_majority.wire.Cut) cuts j
      if round = 1#usize
      then
        let s ← moulin_majority.wire.Cut.at c1 2#usize
        let v7 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v8 ← alloc.vec.Vec.push v1 v7
        ok (cont (iter2, v4, v8, v5, v6, digests1))
      else
        let i3 := Slice.len fields
        let i4 ← i3 - 3#usize
        let i5 ← 2#usize * i4
        let s ← moulin_majority.wire.Cut.at c1 i5
        let v7 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v8 ← alloc.vec.Vec.push v1 v7
        ok (cont (iter2, v4, v8, v5, v6, digests1))
    else ok (cont (iter2, v4, v1, v5, v6, digests1))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::early]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.early_loop
  (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (fields : Slice moulin_majority.wire.Field)
  (cuts : alloc.vec.Vec moulin_majority.wire.Cut) (round : Std.Usize)
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) (bound : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  loop
    (fun (iter1, v4, v5, v6, v7, digests1) =>
      coordinator.Preparing.early_loop.body b fields cuts round bound iter1 v4
      v5 v6 v7 digests1)
    (iter, v, v1, v2, v3, digests)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::early]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.early
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (fields : Slice moulin_majority.wire.Field)
  (cuts : alloc.vec.Vec moulin_majority.wire.Cut) :
  Result ((core.result.Result moulin_majority.wire.Reply
    moulin_majority.coordinator.Failure) × (coordinator.Preparing P))
  := do
  let i := alloc.vec.Vec.len self.digests
  let round ← i + 1#usize
  let bound ←
    if self.task.group.k = 0#usize
    then ok batch.BIND_FIELD
    else ok packed.BIND_FIELD
  let i1 := alloc.vec.Vec.len cuts
  let (v, v1, v2, v3, digests) ←
    coordinator.Preparing.early_loop { start := 0#usize, «end» := i1 }
      self.task.sealed self.nonces self.seeds self.commitments self.binds
      fields cuts round (alloc.vec.Vec.new (Array Std.U8 64#usize)) bound
  let v4 ← alloc.vec.Vec.push self.digests digests
  let e ←
    moulin_majority.prepare.Prepare.impl.early
      moulin_majorityprepareProgramInst self.follower
  if round = 3#usize
  then
    let s := alloc.vec.Vec.deref cuts
    let v5 ← moulin_majority.group.Group.rounders self.task.group
    let s1 := alloc.vec.Vec.deref v5
    let i2 ← moulin_majority.rounding.candidates self.task
    let i3 ← moulin_core.dist.COORDINATES * i2
    let v6 ← moulin_core.pack.Vector.values_q i3
    let v7 ←
      moulin_majority.wire.sum
        moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s s1 4#usize 0#usize
        v6
    match self.desk with
    | none =>
      let words ←
        if round = 2#usize
        then
          do
          let i4 ← round - 2#usize
          let a ← Array.index_usize self.strings i4
          let a1 ←
            ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
          let s2 ← lift (Array.to_slice a1)
          let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v8
        else
          if round = 3#usize
          then
            do
            let i4 ← round - 2#usize
            let a ← Array.index_usize self.strings i4
            let a1 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a
            let s2 ← lift (Array.to_slice a1)
            let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v8
          else
            if round = 4#usize
            then
              do
              let v8 ←
                coordinator.Preparing.images moulin_majorityprepareProgramInst
                  {
                    self
                      with
                      nonces := v,
                      seeds := v1,
                      commitments := v2,
                      digests := v4,
                      rounded := v7,
                      binds := v3
                  }
              alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v8
            else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let s2 := alloc.vec.Vec.deref cuts
      let s3 := alloc.vec.Vec.deref words
      let s4 := alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let r ← moulin_majority.wire.reply fields self.task.group s2 s3 s4
      ok (core.result.Result.Ok r,
        {
          self
            with
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v4,
            rounded := v7,
            binds := v3
        })
    | some desk =>
      let s2 := alloc.vec.Vec.deref cuts
      let (o, desk1) ← packed.desk.Desk.give desk e round s2
      match o with
      | none =>
        ok (core.result.Result.Err
          moulin_majority.coordinator.Failure.Disclose,
          {
            self
              with
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v4,
              rounded := v7,
              binds := v3,
              desk := (some desk1)
          })
      | some p =>
        let (clear1, points) := p
        let (d, words) ←
          if round != 2#usize
          then
            do
            let v8 ←
              if round != 4#usize
              then
                alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                  clear1
              else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
            ok (desk1, v8)
          else ok (desk1, alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        let words1 ←
          if round = 2#usize
          then
            do
            let i4 ← round - 2#usize
            let a ← Array.index_usize self.strings i4
            let a1 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a
            let s3 ← lift (Array.to_slice a1)
            let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
            alloc.vec.Vec.push words v8
          else
            if round = 3#usize
            then
              do
              let i4 ← round - 2#usize
              let a ← Array.index_usize self.strings i4
              let a1 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) a
              let s3 ← lift (Array.to_slice a1)
              let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
              alloc.vec.Vec.push words v8
            else
              if round = 4#usize
              then
                do
                let v8 ←
                  coordinator.Preparing.images
                    moulin_majorityprepareProgramInst
                    {
                      self
                        with
                        nonces := v,
                        seeds := v1,
                        commitments := v2,
                        digests := v4,
                        rounded := v7,
                        binds := v3,
                        desk := (some d)
                    }
                alloc.vec.Vec.push words v8
              else ok words
        let s3 := alloc.vec.Vec.deref cuts
        let s4 := alloc.vec.Vec.deref words1
        let s5 := alloc.vec.Vec.deref points
        let r ← moulin_majority.wire.reply fields self.task.group s3 s4 s5
        ok (core.result.Result.Ok r,
          {
            self
              with
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v4,
              rounded := v7,
              binds := v3,
              desk := (some d)
          })
  else
    if round = 4#usize
    then
      let found ←
        moulin_majority.select.Findings.Insts.CoreDefaultDefault.default
      let s := alloc.vec.Vec.deref cuts
      let v5 ←
        coordinator.Preparing.false_lists moulin_majorityprepareProgramInst
          {
            self
              with
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v4,
              binds := v3
          } s
      let b ← alloc.vec.Vec.is_empty Global v5
      if b
      then
        let s1 := alloc.vec.Vec.deref self.rounded
        let s2 := alloc.vec.Vec.deref cuts
        let b1 ←
          moulin_majority.rounding.Audit.passes e.audit self.task.group
            e.dithers s1 s2
        if b1
        then
          match self.desk with
          | none =>
            let words ←
              if round = 2#usize
              then
                do
                let i2 ← round - 2#usize
                let a ← Array.index_usize self.strings i2
                let a1 ←
                  ct.open (Array.Insts.CoreMarkerCopy 64#usize
                    core.marker.CopyU8) a
                let s3 ← lift (Array.to_slice a1)
                let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                  v6
              else
                if round = 3#usize
                then
                  do
                  let i2 ← round - 2#usize
                  let a ← Array.index_usize self.strings i2
                  let a1 ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a
                  let s3 ← lift (Array.to_slice a1)
                  let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
                  alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                    v6
                else
                  if round = 4#usize
                  then
                    do
                    let v6 ←
                      coordinator.Preparing.images
                        moulin_majorityprepareProgramInst
                        {
                          self
                            with
                            nonces := v,
                            seeds := v1,
                            commitments := v2,
                            digests := v4,
                            binds := v3
                        }
                    alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec
                      Std.U8)) v6
                  else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
            let s3 := alloc.vec.Vec.deref cuts
            let s4 := alloc.vec.Vec.deref words
            let s5 :=
              alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
            let r ← moulin_majority.wire.reply fields self.task.group s3 s4 s5
            ok (core.result.Result.Ok r,
              {
                self
                  with
                  nonces := v,
                  seeds := v1,
                  commitments := v2,
                  digests := v4,
                  binds := v3
              })
          | some desk =>
            let s3 := alloc.vec.Vec.deref cuts
            let (o, desk1) ← packed.desk.Desk.give desk e round s3
            match o with
            | none =>
              ok (core.result.Result.Err
                moulin_majority.coordinator.Failure.Disclose,
                {
                  self
                    with
                    nonces := v,
                    seeds := v1,
                    commitments := v2,
                    digests := v4,
                    binds := v3,
                    desk := (some desk1)
                })
            | some p =>
              let (clear1, points) := p
              let (d, words) ←
                if round != 2#usize
                then
                  do
                  let v6 ←
                    if round != 4#usize
                    then
                      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec
                        Std.U8)) clear1
                    else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                  ok (desk1, v6)
                else ok (desk1, alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
              let words1 ←
                if round = 2#usize
                then
                  do
                  let i2 ← round - 2#usize
                  let a ← Array.index_usize self.strings i2
                  let a1 ←
                    ct.open (Array.Insts.CoreMarkerCopy 64#usize
                      core.marker.CopyU8) a
                  let s4 ← lift (Array.to_slice a1)
                  let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                  alloc.vec.Vec.push words v6
                else
                  if round = 3#usize
                  then
                    do
                    let i2 ← round - 2#usize
                    let a ← Array.index_usize self.strings i2
                    let a1 ←
                      ct.open (Array.Insts.CoreMarkerCopy 64#usize
                        core.marker.CopyU8) a
                    let s4 ← lift (Array.to_slice a1)
                    let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                    alloc.vec.Vec.push words v6
                  else
                    if round = 4#usize
                    then
                      do
                      let v6 ←
                        coordinator.Preparing.images
                          moulin_majorityprepareProgramInst
                          {
                            self
                              with
                              nonces := v,
                              seeds := v1,
                              commitments := v2,
                              digests := v4,
                              binds := v3,
                              desk := (some d)
                          }
                      alloc.vec.Vec.push words v6
                    else ok words
              let s4 := alloc.vec.Vec.deref cuts
              let s5 := alloc.vec.Vec.deref words1
              let s6 := alloc.vec.Vec.deref points
              let r ←
                moulin_majority.wire.reply fields self.task.group s4 s5 s6
              ok (core.result.Result.Ok r,
                {
                  self
                    with
                    nonces := v,
                    seeds := v1,
                    commitments := v2,
                    digests := v4,
                    binds := v3,
                    desk := (some d)
                })
        else
          ok (core.result.Result.Err
            moulin_majority.coordinator.Failure.Disclose,
            {
              self
                with
                nonces := v,
                seeds := v1,
                commitments := v2,
                digests := v4,
                binds := v3
            })
      else
        ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
          { found with cheaters := v5 }),
          {
            self
              with
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v4,
              binds := v3
          })
    else
      match self.desk with
      | none =>
        let words ←
          if round = 2#usize
          then
            do
            let i2 ← round - 2#usize
            let a ← Array.index_usize self.strings i2
            let a1 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a
            let s ← lift (Array.to_slice a1)
            let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v5
          else
            if round = 3#usize
            then
              do
              let i2 ← round - 2#usize
              let a ← Array.index_usize self.strings i2
              let a1 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) a
              let s ← lift (Array.to_slice a1)
              let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) v5
            else
              if round = 4#usize
              then
                do
                let v5 ←
                  coordinator.Preparing.images
                    moulin_majorityprepareProgramInst
                    {
                      self
                        with
                        nonces := v,
                        seeds := v1,
                        commitments := v2,
                        digests := v4,
                        binds := v3
                    }
                alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                  v5
              else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        let s := alloc.vec.Vec.deref cuts
        let s1 := alloc.vec.Vec.deref words
        let s2 :=
          alloc.vec.Vec.deref (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        let r ← moulin_majority.wire.reply fields self.task.group s s1 s2
        ok (core.result.Result.Ok r,
          {
            self
              with
              nonces := v,
              seeds := v1,
              commitments := v2,
              digests := v4,
              binds := v3
          })
      | some desk =>
        let s := alloc.vec.Vec.deref cuts
        let (o, desk1) ← packed.desk.Desk.give desk e round s
        match o with
        | none =>
          ok (core.result.Result.Err
            moulin_majority.coordinator.Failure.Disclose,
            {
              self
                with
                nonces := v,
                seeds := v1,
                commitments := v2,
                digests := v4,
                binds := v3,
                desk := (some desk1)
            })
        | some p =>
          let (clear1, points) := p
          let (d, words) ←
            if round != 2#usize
            then
              do
              let v5 ←
                if round != 4#usize
                then
                  alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                    clear1
                else ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
              ok (desk1, v5)
            else ok (desk1, alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          let words1 ←
            if round = 2#usize
            then
              do
              let i2 ← round - 2#usize
              let a ← Array.index_usize self.strings i2
              let a1 ←
                ct.open (Array.Insts.CoreMarkerCopy 64#usize
                  core.marker.CopyU8) a
              let s1 ← lift (Array.to_slice a1)
              let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
              alloc.vec.Vec.push words v5
            else
              if round = 3#usize
              then
                do
                let i2 ← round - 2#usize
                let a ← Array.index_usize self.strings i2
                let a1 ←
                  ct.open (Array.Insts.CoreMarkerCopy 64#usize
                    core.marker.CopyU8) a
                let s1 ← lift (Array.to_slice a1)
                let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
                alloc.vec.Vec.push words v5
              else
                if round = 4#usize
                then
                  do
                  let v5 ←
                    coordinator.Preparing.images
                      moulin_majorityprepareProgramInst
                      {
                        self
                          with
                          nonces := v,
                          seeds := v1,
                          commitments := v2,
                          digests := v4,
                          binds := v3,
                          desk := (some d)
                      }
                  alloc.vec.Vec.push words v5
                else ok words
          let s1 := alloc.vec.Vec.deref cuts
          let s2 := alloc.vec.Vec.deref words1
          let s3 := alloc.vec.Vec.deref points
          let r ← moulin_majority.wire.reply fields self.task.group s1 s2 s3
          ok (core.result.Result.Ok r,
            {
              self
                with
                nonces := v,
                seeds := v1,
                commitments := v2,
                digests := v4,
                binds := v3,
                desk := (some d)
            })

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop body 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.turn_loop0_loop0.body
  (known : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let f1 ← Slice.index_usize known k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let v1 := index_mut_back f2
    ok (cont (iter1, v1))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq) (known : Slice moulin_core.field.Fq)
  :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, v1) => coordinator.Preparing.turn_loop0_loop0.body known iter1
      v1)
    (iter, v)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.turn_loop0.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (t : moulin_majority.committee.Task)
  (s : moulin_majority.committee.Shared)
  (p : moulin_majority.prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v7 : alloc.vec.Vec Std.U8) (b : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (v8 : alloc.vec.Vec (Option moulin_majority.sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option moulin_majority.sign.Attempt))) (alloc.vec.Vec (Option
    moulin_majority.sign.Attempt)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done v8)
  | some i =>
    let (o2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_majority.sign.Attempt)) v8 i
    match o2 with
    | none => let v9 := index_mut_back none
              ok (cont (iter1, v9))
    | some attempt =>
      let known ←
        coordinator.Preparing.live moulin_majorityprepareProgramInst
          {
            task := t,
            on := s,
            follower := p,
            strings := a,
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v3,
            replies := v4,
            rounded := v5,
            binds := v6,
            desk := o,
            due := v7,
            ended := b
          } i
      let i1 := alloc.vec.Vec.len attempt.public
      let v9 ←
        coordinator.Preparing.turn_loop0_loop0
          { start := 0#usize, «end» := i1 } attempt.public known
      let v10 := index_mut_back (some { attempt with «public» := v9 })
      ok (cont (iter1, v10))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.turn_loop0
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (t : moulin_majority.committee.Task) (s : moulin_majority.committee.Shared)
  (p : moulin_majority.prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v7 : alloc.vec.Vec Std.U8) (b : Bool)
  (v8 : alloc.vec.Vec (Option moulin_majority.sign.Attempt)) :
  Result (alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  := do
  loop
    (fun (iter1, v9) => coordinator.Preparing.turn_loop0.body
      moulin_majorityprepareProgramInst t s p a v v1 v2 v3 v4 v5 v6 o v7 b
      iter1 v9)
    (iter, v8)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop body 3:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.turn_loop1_loop0.body
  (known : Slice moulin_core.field.Fq) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fq)) (alloc.vec.Vec moulin_core.field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let f1 ← Slice.index_usize known k
    let f2 ← moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fq) v k
    let v1 := index_mut_back f2
    ok (cont (iter1, v1))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop 3:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.turn_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq) (known : Slice moulin_core.field.Fq)
  :
  Result (alloc.vec.Vec moulin_core.field.Fq)
  := do
  loop
    (fun (iter1, v1) => coordinator.Preparing.turn_loop1_loop0.body known iter1
      v1)
    (iter, v)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop body 2:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.turn_loop1.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (k : moulin_majority.group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (v12 : alloc.vec.Vec (Option moulin_majority.sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option moulin_majority.sign.Attempt))) (alloc.vec.Vec (Option
    moulin_majority.sign.Attempt)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done v12)
  | some i6 =>
    let (o2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        moulin_majority.sign.Attempt)) v12 i6
    match o2 with
    | none => let v13 := index_mut_back none
              ok (cont (iter1, v13))
    | some attempt =>
      let known ←
        coordinator.Preparing.live moulin_majorityprepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            binds := v10,
            desk := o,
            due := v11,
            ended := b1
          } i6
      let i7 := alloc.vec.Vec.len attempt.public
      let v13 ←
        coordinator.Preparing.turn_loop1_loop0
          { start := 0#usize, «end» := i7 } attempt.public known
      let v14 := index_mut_back (some { attempt with «public» := v13 })
      ok (cont (iter1, v14))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]: loop 2:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.turn_loop1
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (k : moulin_majority.group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8) (i4 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (v12 : alloc.vec.Vec (Option moulin_majority.sign.Attempt)) :
  Result (alloc.vec.Vec (Option moulin_majority.sign.Attempt))
  := do
  loop
    (fun (iter1, v13) => coordinator.Preparing.turn_loop1.body
      moulin_majorityprepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s
      p1 a1 v4 v5 v6 v7 v8 v9 v10 o v11 b1 iter1 v13)
    (iter, v12)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::turn]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.turn
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn
    moulin_majority.sign.Batch) moulin_majority.coordinator.Failure) ×
    (coordinator.Preparing P))
  := do
  let e ←
    moulin_majority.prepare.Prepare.impl.early
      moulin_majorityprepareProgramInst self.follower
  let s ← moulin_majority.channel.Channel.impl.fields e.ch
  let fields ←
    alloc.slice.Slice.to_vec moulin_majority.wire.Field.Insts.CoreCloneClone s
  let g ← coordinator.Preparing.group moulin_majorityprepareProgramInst self
  let group ← moulin_majority.group.Group.Insts.CoreCloneClone.clone g
  let early ←
    moulin_majority.prepare.Prepare.is_early moulin_majorityprepareProgramInst
      self.follower
  let s1 := alloc.vec.Vec.deref fields
  let s2 := alloc.vec.Vec.deref self.task.group.old
  let r ← moulin_majority.coordinator.take s1 group s2 messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if early
    then
      let s3 := alloc.vec.Vec.deref fields
      let (r1, self1) ←
        coordinator.Preparing.early moulin_majorityprepareProgramInst self s3
          val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← moulin_majority.wire.Reply.shared val1
        let s4 := alloc.vec.Vec.deref v
        let (r2, p) ←
          moulin_majority.prepare.Prepare.round
            moulin_majorityprepareProgramInst self1.follower s4
        match r2 with
        | core.result.Result.Ok s5 =>
          match s5 with
          | moulin_majority.Step.Send _ =>
            let b ←
              moulin_majority.prepare.Prepare.is_early
                moulin_majorityprepareProgramInst p
            if b
            then
              let r3 ←
                moulin_majority.wire.Reply.Insts.CoreCloneClone.clone val1
              let v1 ← alloc.vec.Vec.push self1.replies r3
              ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
                val1), { self1 with follower := p, replies := v1 })
            else
              ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
                val1),
                {
                  self1
                    with
                    follower := p,
                    replies := (alloc.vec.Vec.new moulin_majority.wire.Reply)
                })
          | moulin_majority.Step.Done o _ =>
            match o with
            | none =>
              let b ←
                moulin_majority.prepare.Prepare.is_early
                  moulin_majorityprepareProgramInst p
              if b
              then
                let r3 ←
                  moulin_majority.wire.Reply.Insts.CoreCloneClone.clone val1
                let v1 ← alloc.vec.Vec.push self1.replies r3
                ok (core.result.Result.Ok
                  (moulin_majority.coordinator.Turn.Reply val1),
                  { self1 with follower := p, replies := v1 })
              else
                ok (core.result.Result.Ok
                  (moulin_majority.coordinator.Turn.Reply val1),
                  {
                    self1
                      with
                      follower := p,
                      replies := (alloc.vec.Vec.new moulin_majority.wire.Reply)
                  })
            | some batch1 =>
              let i := alloc.vec.Vec.len batch1.attempts
              let v1 ←
                coordinator.Preparing.turn_loop0
                  moulin_majorityprepareProgramInst
                  { start := 0#usize, «end» := i } self1.task self1.on p
                  self1.strings self1.nonces self1.seeds self1.commitments
                  self1.digests self1.replies self1.rounded self1.binds
                  self1.desk self1.due self1.ended batch1.attempts
              ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done
                { batch1 with attempts := v1 } val1),
                { self1 with follower := p })
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err
            moulin_majority.coordinator.Failure.Disclose,
            { self1 with follower := p })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.coordinator.Turn moulin_majority.sign.Batch)
            (core.convert.FromSame moulin_majority.coordinator.Failure)
            residual
        ok (r2, self1)
    else
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_majority.wire.Field) fields 0#usize
      let s3 := alloc.vec.Vec.deref val
      let (r1, v) ← coordinator.consistent f group s3 self.due
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 := alloc.vec.Vec.deref fields
        let s5 := alloc.vec.Vec.deref val
        let s6 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let s7 ← lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec Std.U8)))
        let out ← moulin_majority.wire.reply s4 group s5 s6 s7
        let v1 ← moulin_majority.wire.Reply.shared out
        let s8 := alloc.vec.Vec.deref v1
        let (r2, p) ←
          moulin_majority.prepare.Prepare.round
            moulin_majorityprepareProgramInst self.follower s8
        match r2 with
        | core.result.Result.Ok s9 =>
          match s9 with
          | moulin_majority.Step.Send _ =>
            let b ←
              moulin_majority.prepare.Prepare.is_early
                moulin_majorityprepareProgramInst p
            if b
            then
              let r3 ←
                moulin_majority.wire.Reply.Insts.CoreCloneClone.clone out
              let v2 ← alloc.vec.Vec.push self.replies r3
              ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
                out), { self with follower := p, replies := v2, due := v })
            else
              ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
                out),
                {
                  self
                    with
                    follower := p,
                    replies := (alloc.vec.Vec.new moulin_majority.wire.Reply),
                    due := v
                })
          | moulin_majority.Step.Done o _ =>
            match o with
            | none =>
              let b ←
                moulin_majority.prepare.Prepare.is_early
                  moulin_majorityprepareProgramInst p
              if b
              then
                let r3 ←
                  moulin_majority.wire.Reply.Insts.CoreCloneClone.clone out
                let v2 ← alloc.vec.Vec.push self.replies r3
                ok (core.result.Result.Ok
                  (moulin_majority.coordinator.Turn.Reply out),
                  { self with follower := p, replies := v2, due := v })
              else
                ok (core.result.Result.Ok
                  (moulin_majority.coordinator.Turn.Reply out),
                  {
                    self
                      with
                      follower := p,
                      replies := (alloc.vec.Vec.new moulin_majority.wire.Reply),
                      due := v
                  })
            | some batch1 =>
              let i := alloc.vec.Vec.len batch1.attempts
              let v2 ←
                coordinator.Preparing.turn_loop1
                  moulin_majorityprepareProgramInst
                  { start := 0#usize, «end» := i } self.task.group.kind
                  self.task.group.old self.task.group.new self.task.group.f
                  self.task.group.new_f self.task.group.k
                  self.task.group.holders self.task.group.joining
                  self.task.attempts self.task.extra self.task.audits
                  self.task.params self.task.sealed self.task.parts self.on p
                  self.strings self.nonces self.seeds self.commitments
                  self.digests self.replies self.rounded self.binds self.desk v
                  self.ended batch1.attempts
              ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done
                { batch1 with attempts := v2 } out),
                { self with follower := p, due := v })
        | core.result.Result.Err abort =>
          ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Abort
            abort), { self with follower := p, due := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.coordinator.Turn moulin_majority.sign.Batch)
            (core.convert.FromSame moulin_majority.coordinator.Failure)
            residual
        ok (r2, { self with due := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Turn moulin_majority.sign.Batch)
        (core.convert.FromSame moulin_majority.coordinator.Failure) residual
    ok (r1, self)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::round]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.round
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn
    moulin_majority.sign.Batch) moulin_majority.coordinator.Failure) ×
    (coordinator.Preparing P))
  := do
  if self.ended
  then
    ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Abort
      moulin_majority.Abort.OutOfTurn), self)
  else
    let (turn, self1) ←
      coordinator.Preparing.turn moulin_majorityprepareProgramInst self
        messages
    let (self2, turn1, b) ←
      match turn with
      | core.result.Result.Ok t =>
        do
        let b1 : Bool ←
          match t with
          | moulin_majority.coordinator.Turn.Reply _ => ok true
          | moulin_majority.coordinator.Turn.Done _ _ => ok false
        ok (self1, turn, b1)
      | core.result.Result.Err _ => ok (self1, turn, false)
    ok (turn1, { self2 with ended := (¬ b) })

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::seed_bytes]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.seed_bytes
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (i : Std.Usize) :
  Result Std.Usize
  := do
  let v ← moulin_majority.group.Group.rounders self.task.group
  let s := alloc.vec.Vec.deref v
  let b ← moulin_majority.group.has s i
  if b
  then
    let i1 ← moulin_majority.rounding.candidates self.task
    moulin_majority.committee.KEY * i1
  else ok 0#usize

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::seeds_hold]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.seeds_hold_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (seeds : Slice Std.U8) (number : Array Std.U8 2#usize)
  (iter : core.ops.range.Range Std.Usize) (bound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bound)
  | some c =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 i
    let i1 ← moulin_majority.channel.COMMITMENT * c
    let i2 ← c + 1#usize
    let i3 ← moulin_majority.channel.COMMITMENT * i2
    let due ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := i1, «end» := i3 }
    if bound
    then
      let i4 ← moulin_majority.committee.KEY * c
      let i5 ← c + 1#usize
      let i6 ← moulin_majority.committee.KEY * i5
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i4, «end» := i6 }
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v i
      let s1 := alloc.vec.Vec.deref v3
      let a ← moulin_majority.rounding.seed_commitment s s1 number c
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let bound1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 due
      ok (cont (iter1, bound1))
    else ok (cont (iter1, false))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::seeds_hold]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.seeds_hold_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (seeds : Slice Std.U8) (number : Array Std.U8 2#usize) (bound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, bound1) => coordinator.Preparing.seeds_hold_loop.body v v1 i
      seeds number iter1 bound1)
    (iter, bound)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::seeds_hold]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.seeds_hold
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (i : Std.Usize) (seeds : Slice Std.U8) :
  Result Bool
  := do
  let number ← moulin_majority.group.Group.number self.task.group i
  let i1 := Slice.len seeds
  let i2 ← i1 / moulin_majority.committee.KEY
  coordinator.Preparing.seeds_hold_loop { start := 0#usize, «end» := i2 }
    self.nonces self.seeds i seeds number true

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::bound]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.bound
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (i : Std.Usize) (shown : Slice Std.U8) :
  Result Bool
  := do
  let i1 ←
    coordinator.Preparing.seed_bytes moulin_majorityprepareProgramInst self i
  let (seeds, keys) ← core.slice.Slice.split_at shown i1
  let c ← coordinator.Preparing.channel moulin_majorityprepareProgramInst self
  let v ←
    moulin_majority.channel.key_commitments self.task.group c.session i keys
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.commitments i
  let b ← alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v v1
  if b
  then
    coordinator.Preparing.seeds_hold moulin_majorityprepareProgramInst self i
      seeds
  else ok false

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::key]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.key
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (shown : Slice Std.U8) (i : Std.Usize) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i1 ←
    coordinator.Preparing.seed_bytes moulin_majorityprepareProgramInst self i
  let v ← moulin_majority.group.Group.partners self.task.group i
  let s := alloc.vec.Vec.deref v
  let i2 ← moulin_majority.group.position s j
  let i3 ← moulin_majority.committee.KEY * i2
  let «at» ← i1 + i3
  let i4 ← «at» + moulin_majority.committee.KEY
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) shown { start := «at», «end» := i4 }

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::repeats]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.repeats
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (party : moulin_majority.prepare.Prepare P) (i : Std.Usize) (n : Std.Usize) :
  Result (Bool × (moulin_majority.prepare.Prepare P))
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_majority.wire.Reply) self.replies n
  let v ← moulin_majority.wire.Reply.to r i
  let s := alloc.vec.Vec.deref v
  let (r1, party1) ←
    moulin_majority.prepare.Prepare.round moulin_majorityprepareProgramInst
      party s
  match r1 with
  | core.result.Result.Ok s1 =>
    match s1 with
    | moulin_majority.Step.Send message =>
      let e ←
        moulin_majority.prepare.Prepare.impl.early
          moulin_majorityprepareProgramInst party1
      let fields ← moulin_majority.channel.Channel.impl.fields e.ch
      let s2 := alloc.vec.Vec.deref message
      let o ← moulin_majority.wire.Cut.message fields i s2
      match o with
      | none => ok (false, party1)
      | some cut =>
        let i1 := Slice.len fields
        let a ← moulin_majority.coordinator.digest cut i1
        let i2 ← n + 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Array Std.U8 64#usize))) self.digests i2
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) v1 i
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
        ok (b, party1)
    | moulin_majority.Step.Done _ _ => ok (false, party1)
  | core.result.Result.Err _ => ok (false, party1)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::replay]: loop body 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.replay_loop0_loop0.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (t : moulin_majority.committee.Task)
  (a : Array Std.U8 64#usize) (c : moulin_majority.committee.Committee)
  (pk : moulin_core.fips.PublicKey) (p : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v7 : alloc.vec.Vec Std.U8) (b : Bool) (first : Std.Usize) (i : Std.Usize)
  (n : Std.Usize) (party : moulin_majority.prepare.Prepare P) :
  Result (ControlFlow (Std.Usize × (moulin_majority.prepare.Prepare P))
    Std.Usize)
  := do
  let i1 := alloc.vec.Vec.len v4
  if n < i1
  then
    if n <= first
    then
      let (b1, party1) ←
        coordinator.Preparing.repeats moulin_majorityprepareProgramInst
          {
            task := t,
            on := { «name» := a, committee := c, key := pk },
            follower := p,
            strings := a1,
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v3,
            replies := v4,
            rounded := v5,
            binds := v6,
            desk := o,
            due := v7,
            ended := b
          } party i n
      if b1
      then let n1 ← n + 1#usize
           ok (cont (n1, party1))
      else ok (done n)
    else ok (done n)
  else ok (done n)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::replay]: loop 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.replay_loop0_loop0
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (t : moulin_majority.committee.Task)
  (a : Array Std.U8 64#usize) (c : moulin_majority.committee.Committee)
  (pk : moulin_core.fips.PublicKey) (p : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v7 : alloc.vec.Vec Std.U8) (b : Bool) (first : Std.Usize) (i : Std.Usize)
  (n : Std.Usize) (party : moulin_majority.prepare.Prepare P) :
  Result Std.Usize
  := do
  loop
    (fun (n1, party1) => coordinator.Preparing.replay_loop0_loop0.body
      moulin_majorityprepareProgramInst t a c pk p a1 v v1 v2 v3 v4 v5 v6 o v7
      b first i n1 party1)
    (n, party)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::replay]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.replay_loop0.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (t : moulin_majority.committee.Task)
  (s : moulin_majority.committee.Shared)
  (p : moulin_majority.prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v7 : alloc.vec.Vec Std.U8) (b : Bool) (shown : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (named : alloc.vec.Vec Std.U8)
  (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done named)
  | some i =>
    let v8 ← Slice.index_usize shown i
    let s1 := alloc.vec.Vec.deref v8
    let i1 ←
      coordinator.Preparing.seed_bytes moulin_majorityprepareProgramInst
        {
          task := t,
          on := s,
          follower := p,
          strings := a,
          nonces := v,
          seeds := v1,
          commitments := v2,
          digests := v3,
          replies := v4,
          rounded := v5,
          binds := v6,
          desk := o,
          due := v7,
          ended := b
        } i
    let (seeds, keys) ← core.slice.Slice.split_at s1 i1
    let v9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s2 := alloc.vec.Vec.deref v9
    let party ←
      moulin_majority.prepare.Prepare.replay moulin_majorityprepareProgramInst
        t s.key i s2 seeds keys
    let n ←
      coordinator.Preparing.replay_loop0_loop0
        moulin_majorityprepareProgramInst t s.name s.committee s.key p a v v1
        v2 v3 v4 v5 v6 o v7 b first i 0#usize party
    let (named1, first1) ←
      if n < first
      then ok (alloc.vec.Vec.new Std.U8, n)
      else ok (named, first)
    if n = first1
    then
      let i2 := alloc.vec.Vec.len v4
      if n < i2
      then
        let i3 ← moulin_majority.group.Group.point t.group i
        let named2 ← alloc.vec.Vec.push named1 i3
        ok (cont (iter1, named2, first1))
      else ok (cont (iter1, named1, first1))
    else ok (cont (iter1, named1, first1))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::replay]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.replay_loop0
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (t : moulin_majority.committee.Task) (s : moulin_majority.committee.Shared)
  (p : moulin_majority.prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v7 : alloc.vec.Vec Std.U8) (b : Bool) (shown : Slice (alloc.vec.Vec Std.U8))
  (named : alloc.vec.Vec Std.U8) (first : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, named1, first1) => coordinator.Preparing.replay_loop0.body
      moulin_majorityprepareProgramInst t s p a v v1 v2 v3 v4 v5 v6 o v7 b
      shown iter1 named1 first1)
    (iter, named, first)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::replay]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.replay
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (shown : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let first := alloc.vec.Vec.len self.replies
  let i := Slice.len shown
  coordinator.Preparing.replay_loop0 moulin_majorityprepareProgramInst
    { start := 0#usize, «end» := i } self.task self.on self.follower
    self.strings self.nonces self.seeds self.commitments self.digests
    self.replies self.rounded self.binds self.desk self.due self.ended shown
    (alloc.vec.Vec.new Std.U8) first

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::failed_early]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.failed_early
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.digests
  let i1 := alloc.vec.Vec.len self.replies
  let i2 ← i1 + 1#usize
  ok (i = i2)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]: loop body 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.identify_loop0.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (k : moulin_majority.group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (found : moulin_majority.select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × moulin_majority.select.Findings) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × moulin_majority.select.Findings))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (shown, found))
  | some i6 =>
    let (bytes, came) ← moulin_majority.coordinator.heard disclosures i6
    if came
    then
      let i7 := alloc.vec.Vec.len bytes
      let i8 ←
        coordinator.Preparing.seed_bytes moulin_majorityprepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            binds := v10,
            desk := o,
            due := v11,
            ended := b1
          } i6
      let v12 ←
        moulin_majority.group.Group.partners
          {
            kind := k,
            old := v,
            new := i,
            f := i1,
            new_f := i2,
            k := i3,
            holders := v1,
            joining := v2
          } i6
      let i9 := alloc.vec.Vec.len v12
      let i10 ← moulin_majority.committee.KEY * i9
      let i11 ← i8 + i10
      if i7 = i11
      then
        let shown1 ← alloc.vec.Vec.push shown bytes
        ok (cont (iter1, shown1, found))
      else
        let s1 := alloc.vec.Vec.deref v
        let i12 ←
          moulin_majority.group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } i6
        let s2 := alloc.vec.Vec.deref bytes
        let b2 ← moulin_majority.coordinator.blames s1 i12 s2
        if b2
        then ok (cont (iter1, shown, found))
        else
          let i13 ←
            moulin_majority.group.Group.point
              {
                kind := k,
                old := v,
                new := i,
                f := i1,
                new_f := i2,
                k := i3,
                holders := v1,
                joining := v2
              } i6
          let v13 ← alloc.vec.Vec.push found.cheaters i13
          ok (cont (iter1, shown, { found with cheaters := v13 }))
    else
      let i7 ←
        moulin_majority.group.Group.point
          {
            kind := k,
            old := v,
            new := i,
            f := i1,
            new_f := i2,
            k := i3,
            holders := v1,
            joining := v2
          } i6
      let v12 ← alloc.vec.Vec.push found.silent i7
      ok (cont (iter1, shown, { found with silent := v12 }))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]: loop 0:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.identify_loop0
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (k : moulin_majority.group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8) (i4 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8)))
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (found : moulin_majority.select.Findings) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    moulin_majority.select.Findings)
  := do
  loop
    (fun (iter1, shown1, found1) => coordinator.Preparing.identify_loop0.body
      moulin_majorityprepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s
      p1 a1 v4 v5 v6 v7 v8 v9 v10 o v11 b1 disclosures iter1 shown1 found1)
    (iter, shown, found)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]: loop body 2:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.identify_loop1_loop0.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (k : moulin_majority.group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i6 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (found : moulin_majority.select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.select.Findings) moulin_majority.select.Findings)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done found)
  | some j =>
    let v12 ←
      moulin_majority.group.Group.partners
        {
          kind := k,
          old := v,
          new := i,
          f := i1,
          new_f := i2,
          k := i3,
          holders := v1,
          joining := v2
        } i6
    let s1 := alloc.vec.Vec.deref v12
    let b2 ← moulin_majority.group.has s1 j
    if b2
    then
      let v13 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) shown i6
      let s2 := alloc.vec.Vec.deref v13
      let s3 ←
        coordinator.Preparing.key moulin_majorityprepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            binds := v10,
            desk := o,
            due := v11,
            ended := b1
          } s2 i6 j
      let v14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) shown j
      let s4 := alloc.vec.Vec.deref v14
      let s5 ←
        coordinator.Preparing.key moulin_majorityprepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            binds := v10,
            desk := o,
            due := v11,
            ended := b1
          } s4 j i6
      let b3 ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s3 s5
      if b3
      then
        let i7 ←
          moulin_majority.group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } i6
        let i8 ←
          moulin_majority.group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } j
        let v15 ← alloc.vec.Vec.push found.disputes (i7, i8)
        ok (cont (iter1, { found with disputes := v15 }))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]: loop 2:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.identify_loop1_loop0
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (k : moulin_majority.group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8) (i4 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (found : moulin_majority.select.Findings) (i6 : Std.Usize) :
  Result moulin_majority.select.Findings
  := do
  loop
    (fun (iter1, found1) => coordinator.Preparing.identify_loop1_loop0.body
      moulin_majorityprepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s
      p1 a1 v4 v5 v6 v7 v8 v9 v10 o v11 b1 shown i6 iter1 found1)
    (iter, found)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]: loop body 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.coordinator.Preparing.identify_loop1.body
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (k : moulin_majority.group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (found : moulin_majority.select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.select.Findings) moulin_majority.select.Findings)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done found)
  | some i6 =>
    let v12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) shown i6
    let s1 := alloc.vec.Vec.deref v12
    let b2 ←
      coordinator.Preparing.bound moulin_majorityprepareProgramInst
        {
          task :=
            {
              group :=
                {
                  kind := k,
                  old := v,
                  new := i,
                  f := i1,
                  new_f := i2,
                  k := i3,
                  holders := v1,
                  joining := v2
                },
              attempts := i4,
              extra := a,
              audits := i5,
              params := p,
              sealed := b,
              parts := v3
            },
          on := s,
          follower := p1,
          strings := a1,
          nonces := v4,
          seeds := v5,
          commitments := v6,
          digests := v7,
          replies := v8,
          rounded := v9,
          binds := v10,
          desk := o,
          due := v11,
          ended := b1
        } i6 s1
    let found1 ←
      if b2
      then ok found
      else
        do
        let i7 ←
          moulin_majority.group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } i6
        let v13 ← alloc.vec.Vec.push found.cheaters i7
        ok { found with cheaters := v13 }
    let i7 ← i6 + 1#usize
    let i8 ←
      moulin_majority.group.Group.size
        {
          kind := k,
          old := v,
          new := i,
          f := i1,
          new_f := i2,
          k := i3,
          holders := v1,
          joining := v2
        }
    let found2 ←
      coordinator.Preparing.identify_loop1_loop0
        moulin_majorityprepareProgramInst { start := i7, «end» := i8 } k v i i1
        i2 i3 v1 v2 i4 a i5 p b v3 s p1 a1 v4 v5 v6 v7 v8 v9 v10 o v11 b1 shown
        found1 i6
    ok (cont (iter1, found2))

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]: loop 1:
    Source: 'moulin/lines/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_lines.coordinator.Preparing.identify_loop1
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (iter : core.ops.range.Range Std.Usize)
  (k : moulin_majority.group.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8) (i4 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (s : moulin_majority.committee.Shared)
  (p1 : moulin_majority.prepare.Prepare P)
  (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec moulin_majority.wire.Reply)
  (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option packed.desk.Desk)
  (v11 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (found : moulin_majority.select.Findings) :
  Result moulin_majority.select.Findings
  := do
  loop
    (fun (iter1, found1) => coordinator.Preparing.identify_loop1.body
      moulin_majorityprepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s
      p1 a1 v4 v5 v6 v7 v8 v9 v10 o v11 b1 shown iter1 found1)
    (iter, found)

/-- [moulin_lines::coordinator::{moulin_lines::coordinator::Preparing<P>}::identify]:
    Source: 'moulin/lines/src/coordinator.rs' -/
def _root_.moulin_lines.coordinator.Preparing.identify
  {P : Type} (moulin_majorityprepareProgramInst :
  moulin_majority.prepare.Program P) (self : coordinator.Preparing P)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result moulin_majority.select.Findings
  := do
  let s := alloc.vec.Vec.deref self.task.group.old
  let found ←
    moulin_majority.coordinator.complaints self.task.group s disclosures
  let i ← moulin_majority.group.Group.size self.task.group
  let (shown, found1) ←
    coordinator.Preparing.identify_loop0 moulin_majorityprepareProgramInst
      { start := 0#usize, «end» := i } self.task.group.kind self.task.group.old
      self.task.group.new self.task.group.f self.task.group.new_f
      self.task.group.k self.task.group.holders self.task.group.joining
      self.task.attempts self.task.extra self.task.audits self.task.params
      self.task.sealed self.task.parts self.on self.follower self.strings
      self.nonces self.seeds self.commitments self.digests self.replies
      self.rounded self.binds self.desk self.due self.ended disclosures
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) found
  let i1 := alloc.vec.Vec.len shown
  let i2 ← moulin_majority.group.Group.size self.task.group
  if i1 < i2
  then ok found1
  else
    let i3 := alloc.vec.Vec.len self.commitments
    let i4 ← moulin_majority.group.Group.size self.task.group
    if i3 < i4
    then ok found1
    else
      let b ←
        coordinator.Preparing.failed_early moulin_majorityprepareProgramInst
          self
      if b
      then
        let i5 ← moulin_majority.group.Group.size self.task.group
        let found2 ←
          coordinator.Preparing.identify_loop1
            moulin_majorityprepareProgramInst { start := 0#usize, «end» := i5 }
            self.task.group.kind self.task.group.old self.task.group.new
            self.task.group.f self.task.group.new_f self.task.group.k
            self.task.group.holders self.task.group.joining self.task.attempts
            self.task.extra self.task.audits self.task.params self.task.sealed
            self.task.parts self.on self.follower self.strings self.nonces
            self.seeds self.commitments self.digests self.replies self.rounded
            self.binds self.desk self.due self.ended shown found1
        let b1 ← alloc.vec.Vec.is_empty Global found2.cheaters
        if b1
        then
          let b2 ← alloc.vec.Vec.is_empty Global found2.disputes
          if b2
          then
            let s1 := alloc.vec.Vec.deref shown
            let v ←
              coordinator.Preparing.replay moulin_majorityprepareProgramInst
                self s1
            ok { found2 with cheaters := v }
          else ok found2
        else ok found2
      else ok found1

end moulin_lines
