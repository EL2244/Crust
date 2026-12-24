-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.E
import Rust.FlatVerify203.Funs.Fp
import Rust.FlatVerify203.Funs.Fq
import Rust.FlatVerify203.Funs.Lib
import Rust.FlatVerify203.Funs.Link
import Rust.FlatVerify203.Funs.LinkPlain
import Rust.FlatVerify203.Funs.Planes
import Rust.FlatVerify203.Funs.TranscriptWhole
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::link::held::{aggregate_flat_verify_203::link::Point<T>}::is_absent]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.Point.is_absent
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (self : link.Point T) :
  Result Bool
  := do
  alloc.vec.Vec.is_empty Global self.coefficient

/-- [aggregate_flat_verify_203::link::held::{aggregate_flat_verify_203::link::Share<aggregate_flat_verify_203::fp::Fp>}::of_digest]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.ShareFp.of_digest
  (form : pins.Form) (shape : link.Shape) (point : link.Point fp.Fp)
  (weights1 : Slice fp.Fp) :
  Result (link.Share fp.Fp)
  := do
  let b ← link.held.Point.is_absent fp.Fp.Insts.CoreMarkerCopy point
  if b
  then
    ok
      {
        parts := (alloc.vec.Vec.new planes.Part),
        weights := (alloc.vec.Vec.new fp.Fp),
        entry := (alloc.vec.Vec.new fp.Fp)
      }
  else
    let v ← planes.over_fp form
    link.Share.of_planes fp.Fp.Insts.CoreMarkerCopy v shape point weights1

/-- [aggregate_flat_verify_203::link::held::check_leaves]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.check_leaves
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0) (form : pins.Form)
  (shape : link.Shape) (claim : link.LeafClaim) (ring : link.Point fq.F)
  (ring_weights : Slice fq.F) (digest : link.Point fp.Fp)
  (digit_weights : Slice fp.Fp) :
  Result (core.result.Result Unit Refusal)
  := do
  let v ← planes.over_f form
  let ring1 ←
    link.Share.of_planes fq.F.Insts.CoreMarkerCopy v shape ring ring_weights
  let digest1 ← link.held.ShareFp.of_digest form shape digest digit_weights
  let s := alloc.vec.Vec.deref claim.point
  let side ← link.Side.of_block shape s ring1 digest1
  let r ← link.Side.sums runRunnerInst side run1 claim.generators
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← Array.index_usize val 0#usize
    let b ← Array.index_usize val 1#usize
    let e1 ← e.E.plus_one a
    let e2 ← e.E.plus_one b
    let product ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let mapped ←
      match claim.map with
      | none => ok product
      | some map => transcript.whole.Map.of map product
    let b1 ← e.E.Insts.CoreCmpPartialEqE.eq mapped claim.value
    need b1 check.Check.Leaves
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_203::link::held::{aggregate_flat_verify_203::link::Point<T>}::row]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.Point.row
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (self : link.Point T)
  (shape : link.Shape) :
  Result (alloc.vec.Vec T)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      self.coefficient { start := 4#usize }
  let i ← link.Shape.low shape
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T)
      self.slot { «end» := i }
  joined coremarkerCopyInst s s1

/-- [aggregate_flat_verify_203::link::held::row_sums]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.row_sums
  (rows : Slice (Array Std.U64 14#usize)) (shape : link.Shape)
  (ring : link.Point fq.F) (digest : link.Point fp.Fp) :
  Result (fq.F × fp.Fp)
  := do
  let v ← link.held.Point.row fq.F.Insts.CoreMarkerCopy ring shape
  let s := alloc.vec.Vec.deref v
  let over_f ← link.ring_rows rows s
  let b ← link.held.Point.is_absent fp.Fp.Insts.CoreMarkerCopy digest
  if b
  then ok (over_f, fp.Fp.ZERO)
  else
    let v1 ← link.held.Point.row fp.Fp.Insts.CoreMarkerCopy digest shape
    let s1 := alloc.vec.Vec.deref v1
    let f ← link.digest_rows rows s1
    ok (over_f, f)

/-- [aggregate_flat_verify_203::link::held::read_ring_rows]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.read_ring_rows
  (tr : transcript.whole.Reader) (shape : link.Shape) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U64 14#usize)) Refusal)
    × transcript.whole.Reader)
  := do
  link.read_short_rows tr shape.r fq.DEGREE

/-- [aggregate_flat_verify_203::link::held::rounds]:
    Source: 'aggregate/flat-verify/src/link/held.rs' -/
def _root_.aggregate_flat_verify_203.link.held.rounds
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (shape : link.Shape) (grind : Std.U32) (ring : link.Point fq.F)
  (digest : link.Point fp.Fp) (run1 : T0) :
  Result ((core.result.Result link.held.Link Refusal) ×
    transcript.whole.Reader)
  := do
  let b ← link.held.Point.is_absent fp.Fp.Insts.CoreMarkerCopy digest
  if ¬ b
  then
    let (r, tr1) ← link.read_rows tr shape.r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, tr2) ← link.draw_roots runRunnerInst tr1 shape.r grind true run1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (generators, row) := val1
        let s := alloc.vec.Vec.deref val
        let s1 ←
          lift (Array.to_slice (Std.Array.empty (Array Std.U64 5#usize)))
        let v ← link.plain.Generators.roots runRunnerInst generators s s1 run1
        let s2 := alloc.vec.Vec.deref v
        let s3 := alloc.vec.Vec.deref row
        let value ← e.plain.mle s2 s3
        let i ← link.Shape.log_words shape
        let i1 ← i + 4#usize
        let (r2, tr3) ←
          link.trees tr2 i1 { row, position := (alloc.vec.Vec.new e.E), value }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (bits, leaves) := val2
          let (r3, tr4) ← link.table tr3 leaves true
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (point, value1, map) := val3
            let s4 := alloc.vec.Vec.deref val
            let (ring_rows, digest_rows) ←
              link.held.row_sums s4 shape ring digest
            let s5 := alloc.vec.Vec.deref bits.row
            let s6 := alloc.vec.Vec.deref bits.word
            let bc ← link.BitClaim.new shape s5 s6 bits.bit bits.value
            ok (core.result.Result.Ok
              {
                ring_rows,
                digest_rows,
                bits := bc,
                leaves := { generators, point, value := value1, map }
              }, tr4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.held.Link (core.convert.FromSame Refusal) residual
            ok (r4, tr4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.held.Link (core.convert.FromSame Refusal) residual
          ok (r3, tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.held.Link (core.convert.FromSame Refusal) residual
        ok (r2, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.held.Link (core.convert.FromSame Refusal) residual
      ok (r1, tr1)
  else
    let (r, tr1) ← link.held.read_ring_rows tr shape
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, tr2) ←
        link.draw_roots runRunnerInst tr1 shape.r grind false run1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (generators, row) := val1
        let s := alloc.vec.Vec.deref val
        let s1 ←
          lift (Array.to_slice (Std.Array.empty (Array Std.U64 5#usize)))
        let v ← link.plain.Generators.roots runRunnerInst generators s s1 run1
        let s2 := alloc.vec.Vec.deref v
        let s3 := alloc.vec.Vec.deref row
        let value ← e.plain.mle s2 s3
        let i ← link.Shape.log_words shape
        let i1 ← i + 4#usize
        let (r2, tr3) ←
          link.trees tr2 i1 { row, position := (alloc.vec.Vec.new e.E), value }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (bits, leaves) := val2
          let (r3, tr4) ← link.table tr3 leaves false
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (point, value1, map) := val3
            let s4 := alloc.vec.Vec.deref val
            let (ring_rows, digest_rows) ←
              link.held.row_sums s4 shape ring digest
            let s5 := alloc.vec.Vec.deref bits.row
            let s6 := alloc.vec.Vec.deref bits.word
            let bc ← link.BitClaim.new shape s5 s6 bits.bit bits.value
            ok (core.result.Result.Ok
              {
                ring_rows,
                digest_rows,
                bits := bc,
                leaves := { generators, point, value := value1, map }
              }, tr4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.held.Link (core.convert.FromSame Refusal) residual
            ok (r4, tr4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.held.Link (core.convert.FromSame Refusal) residual
          ok (r3, tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.held.Link (core.convert.FromSame Refusal) residual
        ok (r2, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.held.Link (core.convert.FromSame Refusal) residual
      ok (r1, tr1)

end aggregate_flat_verify_203
