-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::systems::key::read_codes]: loop body 0:
    Source: 'aggregate/verify/src/systems/key.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.key.read_codes_loop.body
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.U64) («at» : Std.Usize)
  (codes : alloc.vec.Vec (Std.U64 × (Array Std.U64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.Usize ×
    (alloc.vec.Vec (Std.U64 × (Array Std.U64 8#usize)))) (core.result.Result
    ((alloc.vec.Vec (Std.U64 × (Array Std.U64 8#usize))) × Std.Usize)
    base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done (core.result.Result.Ok (codes, «at»)))
  | some _ =>
    let i := Slice.len w
    let i1 ← i - «at»
    if 9#usize > i1
    then ok (done (core.result.Result.Err base.Error.Encoding))
    else
      let i2 ← «at» + 9#usize
      let c ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) w
          { start := «at», «end» := i2 }
      let i3 ← Slice.index_usize c 0#usize
      let i4 ← Slice.index_usize c 1#usize
      let i5 ← Slice.index_usize c 2#usize
      let i6 ← Slice.index_usize c 3#usize
      let i7 ← Slice.index_usize c 4#usize
      let i8 ← Slice.index_usize c 5#usize
      let i9 ← Slice.index_usize c 6#usize
      let i10 ← Slice.index_usize c 7#usize
      let i11 ← Slice.index_usize c 8#usize
      let codes1 ←
        alloc.vec.Vec.push codes (i3,
          (Array.make 8#usize [ i4, i5, i6, i7, i8, i9, i10, i11 ] : Array
          Std.U64 8#usize))
      let at1 ← «at» + 9#usize
      ok (cont (iter1, at1, codes1))

/-- [aggregate_verify::systems::key::read_codes]: loop 0:
    Source: 'aggregate/verify/src/systems/key.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.key.read_codes_loop
  (iter : core.ops.range.Range Std.U64) (w : Slice Std.U64) («at» : Std.Usize)
  (codes : alloc.vec.Vec (Std.U64 × (Array Std.U64 8#usize))) :
  Result (core.result.Result ((alloc.vec.Vec (Std.U64 × (Array Std.U64
    8#usize))) × Std.Usize) base.Error)
  := do
  loop
    (fun (iter1, at1, codes1) => systems.key.read_codes_loop.body w iter1 at1
      codes1)
    (iter, «at», codes)

/-- [aggregate_verify::systems::key::read_codes]:
    Source: 'aggregate/verify/src/systems/key.rs' -/
def _root_.aggregate_verify.systems.key.read_codes
  (w : Slice Std.U64) («at» : Std.Usize) (lty : Std.U64) :
  Result (core.result.Result ((alloc.vec.Vec (Std.U64 × (Array Std.U64
    8#usize))) × Std.Usize) base.Error)
  := do
  let i ← 1#usize <<< lty
  let codes :=
    alloc.vec.Vec.with_capacity (Std.U64 × (Array Std.U64 8#usize)) i
  let i1 ← 1#u64 <<< lty
  systems.key.read_codes_loop { start := 0#u64, «end» := i1 } w «at» codes

/-- [aggregate_verify::systems::key::read_kinds]: loop body 0:
    Source: 'aggregate/verify/src/systems/key.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.key.read_kinds_loop.body
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.U64) («at» : Std.Usize)
  (kinds : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.Usize ×
    (alloc.vec.Vec (Std.Usize × Std.Usize))) (core.result.Result
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize) base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done (core.result.Result.Ok (kinds, «at»)))
  | some _ =>
    let i := Slice.len w
    if «at» >= i
    then ok (done (core.result.Result.Err base.Error.Encoding))
    else
      let i1 ← Slice.index_usize w «at»
      let i2 := Slice.len w
      let i3 ← i2 - «at»
      let i4 ← i3 - 1#usize
      let i5 ← lift (UScalar.cast .U64 i4)
      if i1 > i5
      then ok (done (core.result.Result.Err base.Error.Encoding))
      else
        let i6 ← «at» + 1#usize
        let i7 ← Slice.index_usize w «at»
        let i8 ← lift (UScalar.cast .Usize i7)
        let «end» ← i6 + i8
        let i9 ← «at» + 1#usize
        let kinds1 ← alloc.vec.Vec.push kinds (i9, «end»)
        ok (cont (iter1, «end», kinds1))

/-- [aggregate_verify::systems::key::read_kinds]: loop 0:
    Source: 'aggregate/verify/src/systems/key.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.key.read_kinds_loop
  (iter : core.ops.range.Range Std.U64) (w : Slice Std.U64) («at» : Std.Usize)
  (kinds : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (core.result.Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    Std.Usize) base.Error)
  := do
  loop
    (fun (iter1, at1, kinds1) => systems.key.read_kinds_loop.body w iter1 at1
      kinds1)
    (iter, «at», kinds)

/-- [aggregate_verify::systems::key::read_kinds]:
    Source: 'aggregate/verify/src/systems/key.rs' -/
def _root_.aggregate_verify.systems.key.read_kinds
  (w : Slice Std.U64) (nk : Std.U64) :
  Result (core.result.Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    Std.Usize) base.Error)
  := do
  let i ← lift (UScalar.cast .Usize nk)
  let kinds := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i
  systems.key.read_kinds_loop { start := 0#u64, «end» := nk } w 7#usize kinds

/-- [aggregate_verify::systems::key::place_prefix]:
    Source: 'aggregate/verify/src/systems/key.rs' -/
def _root_.aggregate_verify.systems.key.place_prefix
  (w : Slice Std.U64) (label : Std.U64) :
  Result (core.result.Result (table.terms.Prefix (Std.Usize × Std.Usize))
    base.Error)
  := do
  let i := Slice.len w
  if i < 7#usize
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let i1 ← Slice.index_usize w 0#usize
    if i1 != label
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      let ed ← Slice.index_usize w 1#usize
      let hw ← Slice.index_usize w 2#usize
      let mu_max ← Slice.index_usize w 3#usize
      let m_max ← Slice.index_usize w 4#usize
      let lty ← Slice.index_usize w 5#usize
      let nk ← Slice.index_usize w 6#usize
      if lty > 16#u64
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        if nk > 256#u64
        then ok (core.result.Result.Err base.Error.Encoding)
        else
          let r ← systems.key.read_kinds w nk
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (kinds, «at») := val
            let r1 ← systems.key.read_codes w «at» lty
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (codes, at1) := val1
              let i2 := Slice.len w
              if at1 != i2
              then ok (core.result.Result.Err base.Error.Encoding)
              else
                ok (core.result.Result.Ok
                  { ed, hw, mu_max, m_max, lty, kinds, codes })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (table.terms.Prefix (Std.Usize × Std.Usize))
                (core.convert.FromSame base.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (table.terms.Prefix (Std.Usize × Std.Usize))
              (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::systems::key::kind_words]: loop body 0:
    Source: 'aggregate/verify/src/systems/key.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.key.kind_words_loop.body
  (w : Slice Std.U64) (places : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (kinds : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kinds)
  | some i =>
    let («from», _) ← Slice.index_usize places i
    let (_, «to») ← Slice.index_usize places i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) w { start := «from», «end» := «to» }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let kinds1 ← alloc.vec.Vec.push kinds v
    ok (cont (iter1, kinds1))

/-- [aggregate_verify::systems::key::kind_words]: loop 0:
    Source: 'aggregate/verify/src/systems/key.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.key.kind_words_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (places : Slice (Std.Usize × Std.Usize))
  (kinds : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, kinds1) => systems.key.kind_words_loop.body w places iter1
      kinds1)
    (iter, kinds)

/-- [aggregate_verify::systems::key::kind_words]:
    Source: 'aggregate/verify/src/systems/key.rs' -/
def _root_.aggregate_verify.systems.key.kind_words
  (w : Slice Std.U64) (places : Slice (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len places
  let kinds := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i
  let i1 := Slice.len places
  systems.key.kind_words_loop { start := 0#usize, «end» := i1 } w places kinds

end aggregate_verify
