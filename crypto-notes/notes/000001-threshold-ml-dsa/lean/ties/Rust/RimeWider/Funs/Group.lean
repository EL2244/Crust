-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Accept
import Rust.RimeWider.Funs.CoreSrcSliceCmp
import Rust.RimeWider.Funs.Family
import Rust.RimeWider.Funs.Own
import Rust.RimeWider.Funs.Pack
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Piece
import Rust.RimeWider.Funs.Share
import Rust.RimeWider.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::group::{rime_wider::group::Group}::mu]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.mu
  (self : group.Group) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (core.result.Result.Err Abort.Refused)
  else
    let s ← lift (Array.to_slice self.key.tr)
    let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let head1 ← alloc.vec.Vec.push head 0#u8
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let head2 ← alloc.vec.Vec.push head1 i2
    let head3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head2 ctx
    let s1 := alloc.vec.Vec.deref head3
    let a ← labels.h s1 msg
    ok (core.result.Result.Ok a)

/-- [rime_wider::group::trials]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.trials (row : params.Row) : Result (Array Std.U64 64#usize) := do
  match row.test with
  | params.Test.Matched _ _ _ _ => ok (Array.repeat 64#usize 0#u64)
  | params.Test.Own _ _ _ _ _ =>
    let i ← share.scale row
    let d ← lift (IScalar.hcast .U64 i)
    let i1 ← 64#u64 * d
    let i2 ← i1 * d
    let i3 ← i2 * row.variance
    own.trials i3
  | params.Test.None => ok (Array.repeat 64#usize 0#u64)

/-- [rime_wider::group::expand]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.expand
  (pk : Slice Std.U8) : Result (Option mldsa.verify.PublicKey) := do
  let w ← wipe.cut 32#usize pk 0#usize
  let (a, whole) ← labels.matrix w
  if whole
  then
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a1 ← labels.h pk s
    mldsa.verify.PublicKey.with_matrix mldsa.params.Set.MlDsa65 pk a a1
  else ok none

/-- [rime_wider::group::power]: loop body 0:
    Source: 'rime-wider/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_wider.group.power_loop.body
  (x : Std.U32) (e : Std.U32) (iter : core.ops.range.Range Std.I32)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some step =>
    let out1 ← mldsa.ring.mul out out
    let i ← 31#i32 - step
    let i1 ← e >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then let out2 ← mldsa.ring.mul out1 x
         ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [rime_wider::group::power]: loop 0:
    Source: 'rime-wider/src/group.rs' -/
@[rust_loop]
def _root_.rime_wider.group.power_loop
  (iter : core.ops.range.Range Std.I32) (x : Std.U32) (e : Std.U32)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => group.power_loop.body x e iter1 out1)
    (iter, out)

/-- [rime_wider::group::power]:
    Source: 'rime-wider/src/group.rs' -/
@[reducible]
def _root_.rime_wider.group.power (x : Std.U32) (e : Std.U32) : Result Std.U32 := do
  group.power_loop { start := 0#i32, «end» := 32#i32 } x e 1#u32

/-- [rime_wider::group::fraction]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.fraction
  (grid : Std.U32) (b : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  if grid = 0#u32
  then
    let a := Array.repeat 256#usize 0#u32
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.L
  else
    let out ← pack.take b params.GRID params.L
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← 1#u32 <<< params.GRID
    let i1 ← mldsa.ring.Q - 2#u32
    let i2 ← group.power i i1
    let s1 ← piece.scale_by s i2
    ok (deref_mut_back s1)

/-- [rime_wider::group::low_part]: loop body 0:
    Source: 'rime-wider/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_wider.group.low_part_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some l =>
    let i ← 416#usize * l
    let a ← mldsa.encode.unpack_centred b i 4096#u32 13#u32
    let a1 ← mldsa.ring.centred a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) t0 l
    let t01 := index_mut_back a1
    ok (cont (iter1, t01))

/-- [rime_wider::group::low_part]: loop 0:
    Source: 'rime-wider/src/group.rs' -/
@[rust_loop]
def _root_.rime_wider.group.low_part_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, t01) => group.low_part_loop.body b iter1 t01)
    (iter, t0)

/-- [rime_wider::group::low_part]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.low_part
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.I32 256#usize)) := do
  let a := Array.repeat 256#usize 0#i32
  let t0 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      params.K
  group.low_part_loop { start := 0#usize, «end» := params.K } b t0

/-- [rime_wider::group::LOW]
    Source: 'rime-wider/src/group.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.group.LOW : Result Std.Usize := 416#usize * params.K

/-- [rime_wider::group::KEY]
    Source: 'rime-wider/src/group.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.group.KEY : Std.Usize := 1952#usize

/-- [rime_wider::group::{rime_wider::group::Group}::read_row]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.read_row
  (record : Slice Std.U8) (row : params.Row) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.take r record 5#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) val ()
    let a ← params.Row.name row
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let (r3, r4) ← pack.Reader.take r2 record 64#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFullSlice Std.U8) val1 ()
        let a1 ← params.Row.digest row
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2 s3
        if b1
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let (r5, r6) ← pack.Reader.take r4 record group.KEY
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let pk ← alloc.slice.Slice.to_vec core.clone.CloneU8 val2
            let i ← group.LOW
            let (r7, r8) ← pack.Reader.take r6 record i
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let i1 ← params.Row.fraction_len row
              let (r9, r10) ← pack.Reader.take r8 record i1
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let phi ← group.fraction row.grid val4
                let salt := Array.repeat 64#usize 0#u8
                let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
                let (r11, r12) ← pack.Reader.take r10 record 64#usize
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let s5 ←
                    core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 val5
                  let origin := Array.repeat 64#usize 0#u8
                  let (s6, to_slice_mut_back1) ←
                    lift (Array.to_slice_mut origin)
                  let (r13, r14) ← pack.Reader.take r12 record 64#usize
                  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r13
                  match cf6 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let s7 ←
                      core.slice.Slice.copy_from_slice core.marker.CopyU8 s6
                        val6
                    let parties ← params.Row.parties row
                    let i2 ← 64#usize * parties
                    let (r15, r16) ← pack.Reader.take r14 record i2
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r15
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val7 =>
                      let digests ←
                        alloc.slice.Slice.to_vec core.clone.CloneU8 val7
                      let r17 ← pack.Reader.done r16 record
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r17
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        let s8 := alloc.vec.Vec.deref pk
                        let o ← group.expand s8
                        match o with
                        | none => ok (core.result.Result.Err Abort.Malformed)
                        | some key =>
                          let low ← group.low_part val3
                          let s9 := alloc.vec.Vec.deref low
                          let steer1 ← all_live.steer.table key.a s9
                          let i3 ← 32#u64 * row.variance
                          let nonce ←
                            gauss.Shape.new (i3, 1#u64) (row.variance, 1#u64)
                              params.L params.K
                          let i4 ← accept.PAD_DRAW
                          let pad ←
                            gauss.Shape.new (i4, 1#u64) (1#u64, 1#u64) 
                              params.L params.K
                          let holders ← family.holders row
                          let trials ← group.trials row
                          let a2 ← hash.group record
                          let salt1 := to_slice_mut_back s5
                          let i5 := Slice.len record
                          let i6 ← 64#usize * parties
                          let i7 ← i5 - i6
                          let s10 ←
                            core.slice.index.Slice.index
                              (core.slice.index.SliceIndexRangeToUsizeSlice
                              Std.U8) record { «end» := i7 }
                          let a3 ← hash.head s10
                          let origin1 := to_slice_mut_back1 s7
                          ok (core.result.Result.Ok
                            {
                              row,
                              gid := a2,
                              pk,
                              key,
                              fraction := phi,
                              salt := salt1,
                              head := a3,
                              origin := origin1,
                              digests,
                              holders,
                              low,
                              steer := steer1,
                              nonce,
                              pad,
                              trials
                            })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          group.Group (core.convert.FromSame Abort) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        group.Group (core.convert.FromSame Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      group.Group (core.convert.FromSame Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    group.Group (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  group.Group (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                group.Group (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              group.Group (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          group.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [rime_wider::group::comes_from]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.comes_from
  (row : params.Row) (record : Slice Std.U8) (origin : Array Std.U8 64#usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← 5#usize + 64#usize
  let i1 ← i + group.KEY
  let i2 ← group.LOW
  let i3 ← i1 + i2
  let i4 ← params.Row.fraction_len row
  let i5 ← i3 + i4
  let «at» ← i5 + 64#usize
  let i6 := Slice.len record
  let i7 ← «at» + 64#usize
  let i8 ← params.Row.parties row
  let i9 ← 64#usize * i8
  let i10 ← i7 + i9
  if i6 != i10
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) record
        { «end» := 5#usize }
    let a ← params.Row.name row
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i11 ← 5#usize + 64#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record
          { start := 5#usize, «end» := i11 }
      let a1 ← params.Row.digest row
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let b1 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s2 s3
      if b1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i12 ← «at» + 64#usize
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record
            { start := «at», «end» := i12 }
        let s5 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) origin ()
        let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s4 s5
        if b2
        then ok (core.result.Result.Ok ())
        else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::group::record]: loop body 0:
    Source: 'rime-wider/src/group.rs' -/
@[rust_loop_body]
def _root_.rime_wider.group.record_loop.body
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) t l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← «at» + group.KEY
    let i1 ← 416#usize * l
    let i2 ← i + i1
    let s1 ← mldsa.encode.pack_centred a 4096#u32 13#u32 s i2
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [rime_wider::group::record]: loop 0:
    Source: 'rime-wider/src/group.rs' -/
@[rust_loop]
def _root_.rime_wider.group.record_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => group.record_loop.body t «at» iter1 out1)
    (iter, out)

/-- [rime_wider::group::record]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.record
  (row : params.Row) (rho : Array Std.U8 32#usize)
  (t : Slice (Array Std.U32 256#usize)) (phi : Slice (Array Std.U32 256#usize))
  (salt : Array Std.U8 64#usize) (origin : Array Std.U8 64#usize)
  (digests : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let t1 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneU32) t
  let «at» ← 5#usize + 64#usize
  let i ← «at» + group.KEY
  let i1 ← group.LOW
  let i2 ← i + i1
  let i3 ← params.Row.fraction_len row
  let i4 ← i2 + i3
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := 5#usize }
  let a ← params.Row.name row
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      out1 { start := 5#usize, «end» := «at» }
  let a1 ← params.Row.digest row
  let s4 ← lift (Array.to_slice a1)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t1)
  let out2 := index_mut_back1 s5
  let i5 ← «at» + group.KEY
  let (s7, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      out2 { start := «at», «end» := i5 }
  let (s8, s9) ← mldsa.sign.split_public mldsa.params.Set.MlDsa65 rho s6 s7
  let out3 := index_mut_back2 s9
  let t2 := deref_mut_back s8
  let out4 ←
    group.record_loop { start := 0#usize, «end» := params.K } t2 «at» out3
  let out5 ←
    if row.grid != 0#u32
    then
      do
      let (s10, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out4)
      let i6 ← «at» + group.KEY
      let i7 ← group.LOW
      let i8 ← i6 + i7
      let s11 ← pack.put phi row.grid s10 i8
      ok (deref_mut_back1 s11)
    else ok out4
  let s10 ← lift (Array.to_slice salt)
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s10
  let s11 ← lift (Array.to_slice origin)
  let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out6 s11
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out7 digests

/-- [rime_wider::group::id]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.id
  (_row : params.Row) (record : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  hash.group record

/-- [rime_wider::group::{rime_wider::group::Group}::read]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.read
  (record : Slice Std.U8) : Result (core.result.Result group.Group Abort) := do
  let i := Slice.len record
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 5#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) record { «end» := i1 }
  let o ← params.Row.named s
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some row => group.Group.read_row record row

/-- [rime_wider::group::{rime_wider::group::Group}::public_key]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.public_key (self : group.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [rime_wider::group::{rime_wider::group::Group}::id]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.id (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [rime_wider::group::{rime_wider::group::Group}::row]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.impl.row (self : group.Group) : Result params.Row := do
  ok self.row

/-- [rime_wider::group::{rime_wider::group::Group}::origin]:
    Source: 'rime-wider/src/group.rs' -/
def _root_.rime_wider.group.Group.impl.origin
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.origin

end rime_wider
