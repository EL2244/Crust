-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Sets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::shaped::{rime::shaped::ShapedSigner}::recover]: loop body 0:
    Source: 'rime/src/shaped.rs' -/
@[rust_loop_body]
def _root_.rime.shaped.ShapedSigner.recover_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (i8 : Std.U16) (w : wipe.Wiped (Array Std.U8 32#usize))
  (v9 : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (w1 : wipe.Wiped (Array Std.U8 32#usize)) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w2 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v12 : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair)))
  (w3 : wipe.Wiped (Array Std.U8 32#usize)) (a9 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.U32)
  (sets1 : alloc.vec.Vec shaped.Constants) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    shaped.Constants)) (alloc.vec.Vec shaped.Constants))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o1 with
  | none => ok (done sets1)
  | some s3 =>
    let i9 ← lift (UScalar.cast .U16 s3)
    let b2 ← sets.quorum i i1 i9 i8
    if b2
    then
      let i10 ← lift (UScalar.cast .U16 s3)
      let c ←
        shaped.constants
          {
            g :=
              {
                row :=
                  {
                    suite := s,
                    bound := b,
                    wanted := b1,
                    level := l,
                    t := i,
                    n := i1,
                    piece := a,
                    attempts := i2,
                    hidden := i3,
                    tilt := i4,
                    off := i5,
                    filter := i6,
                    d := i7,
                    places := v,
                    estimate := a1,
                    wide := a2,
                    bases := v1,
                    modes := a3,
                    shape := a4
                  },
                pid := a5,
                gid := a6,
                sid := a7,
                ids := v2,
                a := m,
                images := v3,
                pk := v4,
                set := s1,
                «public» := o,
                tr := a8,
                steer := t,
                piece := s2,
                nonce := v5,
                trials := v6,
                blur := v7,
                wide := v8
              },
            share :=
              {
                i := i8,
                key := w,
                pairs := v9,
                session := w1,
                held := v10,
                pieces := v11,
                seeds := w2,
                estimates := v12
              },
            seed := w3,
            mac := a9
          } i10
      let sets2 ← alloc.vec.Vec.push sets1 c
      ok (cont (iter1, sets2))
    else ok (cont (iter1, sets1))

/-- [rime::shaped::{rime::shaped::ShapedSigner}::recover]: loop 0:
    Source: 'rime/src/shaped.rs' -/
@[rust_loop]
def _root_.rime.shaped.ShapedSigner.recover_loop
  (iter : core.ops.range.Range Std.U32) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (i8 : Std.U16) (w : wipe.Wiped (Array Std.U8 32#usize))
  (v9 : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (w1 : wipe.Wiped (Array Std.U8 32#usize)) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w2 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v12 : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair)))
  (w3 : wipe.Wiped (Array Std.U8 32#usize)) (a9 : Array Std.U8 64#usize)
  (sets1 : alloc.vec.Vec shaped.Constants) :
  Result (alloc.vec.Vec shaped.Constants)
  := do
  loop
    (fun (iter1, sets2) => shaped.ShapedSigner.recover_loop.body s b b1 l i i1
      a i2 i3 i4 i5 i6 i7 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o a8 t s2 v5
      v6 v7 v8 i8 w v9 w1 v10 v11 w2 v12 w3 a9 iter1 sets2)
    (iter, sets1)

/-- [rime::shaped::{rime::shaped::ShapedSigner}::recover]:
    Source: 'rime/src/shaped.rs' -/
def _root_.rime.shaped.ShapedSigner.recover
  (seed : Array Std.U8 32#usize) (description : Slice Std.U8)
  (data : Slice Std.U8) :
  Result (core.result.Result shaped.ShapedSigner Abort)
  := do
  let r ← session.Signer.recover seed description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← params.Suite.shaped val.g.row.suite
    if b
    then
      let i ← 1#u32 <<< val.g.row.n
      let sets1 ←
        shaped.ShapedSigner.recover_loop { start := 1#u32, «end» := i }
          val.g.row.suite val.g.row.bound val.g.row.wanted val.g.row.level
          val.g.row.t val.g.row.n val.g.row.piece val.g.row.attempts
          val.g.row.hidden val.g.row.tilt val.g.row.off val.g.row.filter
          val.g.row.d val.g.row.places val.g.row.estimate val.g.row.wide
          val.g.row.bases val.g.row.modes val.g.row.shape val.g.pid val.g.gid
          val.g.sid val.g.ids val.g.a val.g.images val.g.pk val.g.set
          val.g.public val.g.tr val.g.steer val.g.piece val.g.nonce
          val.g.trials val.g.blur val.g.wide val.share.i val.share.key
          val.share.pairs val.share.session val.share.held val.share.pieces
          val.share.seeds val.share.estimates val.seed val.mac
          (alloc.vec.Vec.new shaped.Constants)
      let table ← shaped.math.short_table val.g.row
      ok (core.result.Result.Ok { x := val, sets := sets1, table })
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      shaped.ShapedSigner (core.convert.FromSame Abort) residual

end rime
