-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.Admit
import Rust.RimeEarned.Funs.CappedRound
import Rust.RimeEarned.Funs.CappedSpectrum
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.Pick
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::group::matrix]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.matrix
  (set : mldsa.params.Set) (rho : Array Std.U8 32#usize) :
  Result (core.result.Result mldsa.ring.Matrix Abort)
  := do
  let (a, good) ← mldsa.sample.try_expand_a set rho
  if good
  then ok (core.result.Result.Ok a)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::group::column]: loop body 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_earned.group.column_loop.body
  (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a1 ← Array.index_usize a r
    let a2 ← Array.index_usize a1 s
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, out1))

/-- [rime_earned::group::column]: loop 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop]
def _root_.rime_earned.group.column_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) (s : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => group.column_loop.body a s iter1 out1)
    (iter, out)

/-- [rime_earned::group::column]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.column
  (a : mldsa.ring.Matrix) (s : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) a.k
  let out1 ← group.column_loop { start := 0#usize, «end» := a.k } a.rows s out
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s2 ← mldsa.ring.vector_intt s1 a.k
  ok (deref_mut_back s2)

/-- [rime_earned::group::fold]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold (sum : Std.U64) (word : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_mul sum 11400714819323198485#u64)
  ok (core.num.U64.wrapping_add i word)

/-- [rime_earned::group::fold_polys]: loop body 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_earned.group.fold_polys_loop.body
  (v : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize v i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromU64U32.from i2)
    let sum1 ← group.fold sum i3
    ok (cont (iter1, sum1))

/-- [rime_earned::group::fold_polys]: loop 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop]
def _root_.rime_earned.group.fold_polys_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64)
  (v : Slice (Array Std.U32 256#usize)) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => group.fold_polys_loop.body v iter1 sum1)
    (iter, sum)

/-- [rime_earned::group::fold_polys]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold_polys
  (sum : Std.U64) (v : Slice (Array Std.U32 256#usize)) : Result Std.U64 := do
  let i := Slice.len v
  let i1 ← 256#usize * i
  group.fold_polys_loop { start := 0#usize, «end» := i1 } sum v

/-- [rime_earned::group::fold_signed]: loop body 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_earned.group.fold_signed_loop.body
  (v : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize v i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let i4 ← lift (core.convert.num.FromU64U32.from i3)
    let sum1 ← group.fold sum i4
    ok (cont (iter1, sum1))

/-- [rime_earned::group::fold_signed]: loop 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop]
def _root_.rime_earned.group.fold_signed_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64)
  (v : Slice (Array Std.I32 256#usize)) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => group.fold_signed_loop.body v iter1 sum1)
    (iter, sum)

/-- [rime_earned::group::fold_signed]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold_signed
  (sum : Std.U64) (v : Slice (Array Std.I32 256#usize)) : Result Std.U64 := do
  let i := Slice.len v
  let i1 ← 256#usize * i
  group.fold_signed_loop { start := 0#usize, «end» := i1 } sum v

/-- [rime_earned::group::fold_bytes]: loop body 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_earned.group.fold_bytes_loop.body
  (v : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Slice.index_usize v p
    let i1 ← lift (core.convert.num.FromU64U8.from i)
    let sum1 ← group.fold sum i1
    ok (cont (iter1, sum1))

/-- [rime_earned::group::fold_bytes]: loop 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop]
def _root_.rime_earned.group.fold_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) (v : Slice Std.U8) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => group.fold_bytes_loop.body v iter1 sum1)
    (iter, sum)

/-- [rime_earned::group::fold_bytes]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold_bytes (sum : Std.U64) (v : Slice Std.U8) : Result Std.U64 := do
  let i := Slice.len v
  group.fold_bytes_loop { start := 0#usize, «end» := i } sum v

/-- [rime_earned::group::fold_moves]: loop body 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_earned.group.fold_moves_loop.body
  (v : Slice Std.U16) (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Slice.index_usize v p
    let i1 ← lift (core.convert.num.FromU64U16.from i)
    let sum1 ← group.fold sum i1
    ok (cont (iter1, sum1))

/-- [rime_earned::group::fold_moves]: loop 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop]
def _root_.rime_earned.group.fold_moves_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) (v : Slice Std.U16) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => group.fold_moves_loop.body v iter1 sum1)
    (iter, sum)

/-- [rime_earned::group::fold_moves]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold_moves (sum : Std.U64) (v : Slice Std.U16) : Result Std.U64 := do
  let i := Slice.len v
  group.fold_moves_loop { start := 0#usize, «end» := i } sum v

/-- [rime_earned::group::fold_matrix]: loop body 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_earned.group.fold_matrix_loop.body
  (i : Std.Usize) (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let a1 ← Array.index_usize a r
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32
        256#usize))) a1 { «end» := i }
    let sum1 ← group.fold_polys sum s
    ok (cont (iter1, sum1))

/-- [rime_earned::group::fold_matrix]: loop 0:
    Source: 'rime-earned/src/group.rs' -/
@[rust_loop]
def _root_.rime_earned.group.fold_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) (sum : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => group.fold_matrix_loop.body i a iter1 sum1)
    (iter, sum)

/-- [rime_earned::group::fold_matrix]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold_matrix
  (a : mldsa.ring.Matrix) (a1 : Slice (Array Std.U32 256#usize)) :
  Result Std.U64
  := do
  let i ← lift (UScalar.cast .U64 a.k)
  let i1 ← group.fold 1#u64 i
  let i2 ← lift (UScalar.cast .U64 a.l)
  let sum ← group.fold i1 i2
  let sum1 ←
    group.fold_matrix_loop { start := 0#usize, «end» := a.k } a.l a.rows sum
  group.fold_polys sum1 a1

/-- [rime_earned::group::fold_names]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.fold_names
  (sum : Std.U64) (tr : Array Std.U8 64#usize) (did : Array Std.U8 64#usize)
  (pk : Slice Std.U8) (low : Slice (Array Std.I32 256#usize))
  (moves : Slice Std.U16) :
  Result Std.U64
  := do
  let s ← lift (Array.to_slice tr)
  let i ← group.fold_bytes sum s
  let s1 ← lift (Array.to_slice did)
  let i1 ← group.fold_bytes i s1
  let sum1 ← group.fold_bytes i1 pk
  let i2 ← group.fold_signed sum1 low
  group.fold_moves i2 moves

/-- [rime_earned::group::again]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.again
  (row : params.Row) (did : Array Std.U8 64#usize) (pk : Slice Std.U8)
  (low : Slice (Array Std.I32 256#usize)) :
  Result (core.result.Result Std.U64 Abort)
  := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) pk { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let rho1 := to_slice_mut_back s2
  let r ← group.matrix row.set rho1
  match r with
  | core.result.Result.Ok a =>
    let v ← group.column a 1#usize
    let s3 := alloc.vec.Vec.deref v
    let sum ← group.fold_matrix a s3
    let a1 ← mldsa.hash.tr pk
    let v1 ← pick.moves row.listed
    let s4 := alloc.vec.Vec.deref v1
    let i ← group.fold_names sum a1 did pk low s4
    ok (core.result.Result.Ok i)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::group::{rime_earned::group::Group}::shown]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.shown (self : group.Group) : Result Std.U64 := do
  let s := alloc.vec.Vec.deref self.a1
  let sum ← group.fold_matrix self.a s
  let s1 := alloc.vec.Vec.deref self.pk
  let s2 := alloc.vec.Vec.deref self.low
  let s3 := alloc.vec.Vec.deref self.moves
  group.fold_names sum self.tr self.did s1 s2 s3

/-- [rime_earned::group::{rime_earned::group::Group}::sound]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.sound (self : group.Group) : Result Bool := do
  if self.a.k <= 8#usize
  then
    if self.a.l <= 7#usize
    then let i ← group.Group.shown self
         ok (i = self.seal)
    else ok false
  else ok false

/-- [rime_earned::group::{rime_earned::group::Group}::new]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.new
  (row : params.Row) (did : Array Std.U8 64#usize)
  (gid : Array Std.U8 64#usize) (pk : Slice Std.U8)
  (low : alloc.vec.Vec (Array Std.I32 256#usize))
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (core.result.Result group.Group Abort)
  := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) pk { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let rho1 := to_slice_mut_back s2
  let r ← group.matrix row.set rho1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let tr ← mldsa.hash.tr pk
    let o ← mldsa.verify.PublicKey.with_matrix row.set pk val tr
    match o with
    | none => ok (core.result.Result.Err Abort.Nobody)
    | some key =>
      let r1 ← core.hint.black_box row
      let a ← core.hint.black_box did
      let s3 ← core.hint.black_box pk
      let s4 := alloc.vec.Vec.deref low
      let s5 ← core.hint.black_box s4
      let r2 ← group.again r1 a s3 s5
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← group.column val 1#usize
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 pk
        let r3 ← params.Row.wide row
        let g ← capped.round.Grid.coarse r3
        let g1 ← capped.round.Grid.coarse row
        let g2 ← capped.round.Grid.fine row
        let i ← 1#u64 <<< 40#i32
        let i1 ← params.Row.l1 row
        let p ← gauss.Planes.new (i, row.b1) i1
        let t ← capped.spectrum.Tables.new
        let a1 ← admit.Admit.new row
        let v2 ← pick.moves row.listed
        let r4 ← params.Row.Insts.CoreCloneClone.clone row
        let b ←
          group.Group.sound
            {
              row := r4,
              did,
              gid,
              a := val,
              a1 := v,
              pk := v1,
              tr,
              low,
              images,
              «public» := key,
              wide := g,
              coarse := g1,
              fine := g2,
              first := p,
              tables := t,
              admit := a1,
              moves := v2,
              «seal» := val1
            }
        if b
        then
          ok (core.result.Result.Ok
            {
              row := r4,
              did,
              gid,
              a := val,
              a1 := v,
              pk := v1,
              tr,
              low,
              images,
              «public» := key,
              wide := g,
              coarse := g1,
              fine := g2,
              first := p,
              tables := t,
              admit := a1,
              moves := v2,
              «seal» := val1
            })
        else ok (core.result.Result.Err Abort.Fault)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          group.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [rime_earned::group::{rime_earned::group::Group}::public_key]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.public_key (self : group.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [rime_earned::group::{rime_earned::group::Group}::gid]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.impl.gid
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [rime_earned::group::{rime_earned::group::Group}::description_id]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.description_id
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.did

/-- [rime_earned::group::{rime_earned::group::Group}::row]:
    Source: 'rime-earned/src/group.rs' -/
def _root_.rime_earned.group.Group.impl.row (self : group.Group) : Result params.Row := do
  ok self.row

end rime_earned
