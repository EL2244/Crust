-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSign.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLastingSign.Funs.AllocSrcVecMod
import Rust.GlazeLastingSign.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::block]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.block
  (self : sign.Pool) (msg : Slice Std.U8) :
  Result (core.result.Result Std.Usize error.Abort)
  := do
  let i := Slice.len msg
  let r ← error.check error.Abort.Form (i >= glaze_joined.wire.HEAD)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← Slice.index_usize msg 8#usize
    let i2 ← Slice.index_usize msg 9#usize
    let i3 ← Slice.index_usize msg 10#usize
    let i4 ← Slice.index_usize msg 11#usize
    let i5 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let b ← lift (UScalar.cast .Usize i5)
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) msg
        { «end» := 8#usize }
    let a ← pool.Run.sid self.run
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 8#usize }
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    let b2 : Bool ←
      if b1
      then let i6 := alloc.vec.Vec.len self.state
           ok (b < i6)
      else ok false
    let r1 ← error.check error.Abort.State b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok b)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::toss]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.toss
  (self : sign.Pool) :
  Result (core.result.Result (Array Std.U8 64#usize) error.Abort)
  := do
  core.option.Option.ok_or self.run.toss error.Abort.State

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::wipe]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.wipe
  (self : sign.Pool) (b : Std.Usize) : Result sign.Pool := do
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U8 32#usize)) self.run.listed.seeds b
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) a
  let (a2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_proof.field.Fp 4#usize)) self.run.listed.mu b
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) a2
  let i := alloc.vec.Vec.len self.run.listed.caps
  let (v, v1, v2) ←
    if b < i
    then
      do
      let (v3, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.run.listed.caps b
      let (v4, v5) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) v4
      let v6 := index_mut_back2 v5
      let v7 := index_mut_back1 a3
      let v8 := index_mut_back a1
      ok (v7, v8, v6)
    else
      let v3 := index_mut_back1 a3
      let v4 := index_mut_back a1
      ok (v3, v4, self.run.listed.caps)
  let i1 ← b + 1#usize
  let i2 ← i1 * self.run.request.layout.per_block
  let i3 := alloc.vec.Vec.len self.run.listed.e
  if i2 <= i3
  then
    let i4 ← b * self.run.request.layout.per_block
    let i5 ← b + 1#usize
    let i6 ← i5 * self.run.request.layout.per_block
    let (s, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) self.run.listed.e { start := i4, «end» := i6 }
    let s1 ←
      Slice.Insts.ZeroizeZeroize.zeroize
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes s
    let v3 := index_mut_back2 s1
    ok
      {
        self
          with
          run :=
            {
              self.run
                with
                listed :=
                  {
                    self.run.listed
                      with
                      e := v3, mu := v, seeds := v1, caps := v2
                  }
            }
      }
  else
    ok
      {
        self
          with
          run :=
            {
              self.run
                with
                listed :=
                  { self.run.listed with mu := v, seeds := v1, caps := v2 }
            }
      }

/-- [glaze_lasting::sign::hedged]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.hedged
  (key : glaze_joined.keys.Key) (step : Std.U8) (context : Slice Std.U8)
  (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 context
  let request1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request msg
  let s := alloc.vec.Vec.deref request1
  let a ← glaze_joined.keys.Key.hedge key step s fresh
  let wide ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) wide
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
      { «end» := 32#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v

/-- [glaze_lasting::sign::{impl core::ops::drop::Drop for glaze_lasting::sign::Drawn}::drop]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Drawn.Insts.CoreOpsDropDrop.drop
  (self : sign.Drawn) : Result sign.Drawn := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.y
  let i ←
    zeroize.Zeroize.Blanket.zeroize I64.Insts.ZeroizeDefaultIsZeroes
      self.radius
  ok { self with y := v, radius := i }

/-- [glaze_lasting::sign::COMMIT]
    Source: 'glaze/lasting/src/sign.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.sign.COMMIT : Std.U8 := 2#u8

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]: loop body 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.commit_loop0.body
  (r : pool.Run) (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (seeded : Array Std.U8 64#usize) (b : Std.Usize) (f : glaze.params.Format)
  (i : Std.Usize) (context : Array Std.U8 70#usize)
  (turn : glaze.rotation.Rotation) (rounder : glaze_joined.nonce.Rounder)
  (cell : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (d : glaze.draw.Draw) (drawn : alloc.vec.Vec sign.Drawn)
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec sign.Drawn) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U16 256#usize)))) (pool.Run × (alloc.vec.Vec sign.Drawn) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, drawn, cells))
  | some k =>
    let i1 ← b * i
    let attempt ← i1 + k
    let s ← lift (Array.to_slice context)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) r.listed.seeds b
    let fixed ← strings.fixed s a attempt
    let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let shifts ← glaze_joined.toss.shifts seeded kp.id attempt
    let i2 ← Array.index_usize shifts 0#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← Array.index_usize shifts 1#usize
    let i5 ← lift (UScalar.cast .Usize i4)
    let (latent, d1) ←
      glaze.latent.draw d fixed { shift := i3, shift2 := i5 } turn
    let v ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes) fixed.direction
    let down ← glaze.fixed.FRAC - glaze.params.RADIUS_BITS
    let i6 ← down - 1#u32
    let i7 ← 1#i128 <<< i6
    let i8 ← latent.rho + i7
    let i9 ← i8 >>> down
    let radius ← lift (IScalar.cast .I64 i9)
    let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let gp1 ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.I128) latent.g { «end» := glaze.ring.N }
    let (nonce, d2) ←
      glaze_joined.nonce.build d1 gp.samplers rounder gp1.public cell
        kp1.tested s1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)))
        cells
    let s2 := alloc.vec.Vec.deref nonce.cells
    let v2 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
        core.clone.CloneU16) v1 s2
    let i10 ← glaze.params.Format.l f
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.I64 256#usize)) nonce.y { «end» := i10 }
    let v3 ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
        core.clone.CloneI64) s3
    let drawn1 ←
      alloc.vec.Vec.push drawn
        ({ y := v3, latent, radius, fixed := { fixed with direction := v } } :
        sign.Drawn)
    let cells1 := deref_mut_back v2
    ok (cont (iter1, d2, drawn1, cells1))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]: loop 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (r : pool.Run)
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (seeded : Array Std.U8 64#usize) (b : Std.Usize) (f : glaze.params.Format)
  (i : Std.Usize) (context : Array Std.U8 70#usize) (d : glaze.draw.Draw)
  (turn : glaze.rotation.Rotation) (drawn : alloc.vec.Vec sign.Drawn)
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (rounder : glaze_joined.nonce.Rounder) (cell : Std.I64) :
  Result (pool.Run × (alloc.vec.Vec sign.Drawn) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U16 256#usize))))
  := do
  loop
    (fun (iter1, d1, drawn1, cells1) => sign.steps.Pool.commit_loop0.body r g
      key seeded b f i context turn rounder cell iter1 d1 drawn1 cells1)
    (iter, d, drawn, cells)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]: loop body 2:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.commit_loop1_loop0.body
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (count : Std.Usize) (mask : Std.U16) (k : Std.Usize)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some x =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)))
        cells
    let i ← k * count
    let i1 ← i + x
    let i2 ← i1 / glaze.ring.N
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        256#usize)) v i2
    let i3 ← x % glaze.ring.N
    let i4 ← Array.index_usize a i3
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) pad
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 x
    let i6 ← i4 + i5
    let i7 ← lift (i6 &&& mask)
    let i8 ← lift (UScalar.cast .U32 i7)
    let vals1 ← alloc.vec.Vec.push vals i8
    ok (cont (iter1, vals1))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]: loop 2:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.commit_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (count : Std.Usize) (mask : Std.U16) (k : Std.Usize)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  (vals : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, vals1) => sign.steps.Pool.commit_loop1_loop0.body cells count
      mask k pad iter1 vals1)
    (iter, vals)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]: loop body 1:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.commit_loop1.body
  (i : Std.U32) (context : Array Std.U8 70#usize)
  (seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (count : Std.Usize) (mask : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s ← lift (Array.to_slice context)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let s1 := alloc.vec.Vec.deref v
    let v1 ← glaze_joined.wire.cell_pad s s1 k count i
    let pad ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v1
    let vals := alloc.vec.Vec.with_capacity Std.U32 count
    let vals1 ←
      sign.steps.Pool.commit_loop1_loop0 { start := 0#usize, «end» := count }
        cells count mask k pad vals
    let s2 := alloc.vec.Vec.deref vals1
    let out1 ← glaze_joined.wire.pack_bits s2 i out
    ok (cont (iter1, out1))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]: loop 1:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.commit_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (context : Array Std.U8 70#usize)
  (seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (out : alloc.vec.Vec Std.U8) (count : Std.Usize) (mask : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sign.steps.Pool.commit_loop1.body i context seed
      cells count mask iter1 out1)
    (iter, out)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::commit]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.commit
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let b ← glaze_joined.keys.blank fresh
  let r ← error.check error.Abort.Bytes (¬ b)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sign.steps.Pool.toss self
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← sign.steps.Pool.block self msg
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i := Slice.len msg
        let r3 ← error.check error.Abort.Form (i = glaze_joined.wire.HEAD)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val1
          let b2 : Bool ←
            match b1 with
            | sign.Block.Fresh => ok true
            | sign.Block.Committed _ => ok false
            | sign.Block.Bound _ _ => ok false
            | sign.Block.Scored _ _ _ => ok false
            | sign.Block.Proved _ => ok false
            | sign.Block.Fixed _ => ok false
            | sign.Block.Tossed _ _ => ok false
            | sign.Block.Weighed _ _ => ok false
            | sign.Block.Spent => ok false
          let r4 ← error.check error.Abort.State b2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let gp ←
              glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
            let a ← pool.Run.sid self.run
            let kp ←
              glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
            let i1 ← lift (UScalar.cast .U32 val1)
            let context ← glaze_joined.toss.context a kp.id i1
            let s ← lift (Array.to_slice context)
            let s1 ← lift (Array.to_slice context)
            let z ← sign.hedged key sign.COMMIT s1 msg fresh
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
                Std.U8) v ()
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s2 ]))
            let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/commit") s3
            let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 32#usize
            let seed ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
            let (v2, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) seed
            let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
            let (d1, s5) ← glaze.draw.Draw.fill d s4
            let kp1 ←
              glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
            let turn ← glaze_joined.rotation.expand val kp1.id val1
            let drawn :=
              alloc.vec.Vec.with_capacity sign.Drawn gp.row.core.per_block
            let i2 ← glaze.params.Format.k gp.row.core.format
            let i3 ← gp.row.core.per_block * i2
            let v3 := alloc.vec.Vec.with_capacity (Array Std.U16 256#usize) i3
            let cells ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
                U16.Insts.ZeroizeDefaultIsZeroes))) v3
            let rounder ← glaze_joined.nonce.Rounder.new
            let gp1 ←
              glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
            let v4 := deref_mut_back1 s5
            let seed1 := deref_mut_back v4
            let (r5, drawn1, cells1) ←
              sign.steps.Pool.commit_loop0
                { start := 0#usize, «end» := gp.row.core.per_block } 
                self.run g key val val1 gp.row.core.format
                gp.row.core.per_block context d1 turn drawn cells rounder
                gp1.follows.score.cell
            let i4 ← glaze_joined.wire.cells_bytes g
            let i5 ← gp.row.core.per_block * i4
            let i6 ← 64#usize + i5
            let out := alloc.vec.Vec.with_capacity Std.U8 i6
            let s6 ← lift (Array.to_slice context)
            let v5 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) seed1
            let s7 := alloc.vec.Vec.deref v5
            let a1 ← glaze_joined.wire.pad_commit s6 s7
            let a2 ←
              ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
                a1
            let s8 ← lift (Array.to_slice a2)
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
            let i7 ← glaze.params.Format.k gp.row.core.format
            let count ← i7 * glaze.ring.N
            let i8 ← 1#u16 <<< gp.row.core.cell_bits
            let mask ← i8 - 1#u16
            let out2 ←
              sign.steps.Pool.commit_loop1
                { start := 0#usize, «end» := gp.row.core.per_block }
                gp.row.core.cell_bits context seed1 cells1 out1 count mask
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                sign.Block) self.state val1
            let v6 :=
              index_mut_back (sign.Block.Committed
                { drawn := drawn1, seed := seed1 })
            ok (core.result.Result.Ok out2,
              { self with run := r5, state := v6 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r5, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::reveal]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.reveal
  (self : sign.Pool) (g : glaze_joined.keys.Group) (msg : Slice Std.U8)
  (approved : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let r ← sign.steps.Pool.toss self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← sign.steps.Pool.block self msg
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := Slice.len msg
      let i1 ← glaze_joined.wire.HEAD + 64#usize
      let r2 ← error.check error.Abort.Form (i = i1)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            sign.Block) self.state val1
        let b1 : Bool ←
          match b with
          | sign.Block.Fresh => ok false
          | sign.Block.Committed _ => ok true
          | sign.Block.Bound _ _ => ok false
          | sign.Block.Scored _ _ _ => ok false
          | sign.Block.Proved _ => ok false
          | sign.Block.Fixed _ => ok false
          | sign.Block.Tossed _ _ => ok false
          | sign.Block.Weighed _ _ => ok false
          | sign.Block.Spent => ok false
        let r3 ← error.check error.Abort.State b1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (b2, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val1
          let (b3, b4) := core.mem.replace b2 sign.Block.Spent
          match b3 with
          | sign.Block.Fresh =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Committed committed =>
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
                { start := glaze_joined.wire.HEAD }
            let v ← glaze_joined.wire.arrays 64#usize s
            let digest ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U8 64#usize)) v 0#usize
            let gp ←
              glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
            let mu ← glaze.fips.mu gp.public approved
            let a ← pool.Run.sid self.run
            let s1 := alloc.vec.Vec.deref self.run.request.set
            let content ← strings.content a val val1 s1 mu digest
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) committed.seed
            let s2 := alloc.vec.Vec.deref v1
            ct.open_slice core.marker.CopyU8 s2
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) committed.seed
            let s3 := alloc.vec.Vec.deref v2
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
            let v3 := index_mut_back b4
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                sign.Block) v3 val1
            let v4 :=
              index_mut_back1 (sign.Block.Bound committed
                { digest, content, mu })
            ok (core.result.Result.Ok out, { self with state := v4 })
          | sign.Block.Bound _ _ =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Scored _ _ _ =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Proved _ =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Fixed _ =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Tossed _ _ =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Weighed _ _ =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Spent =>
            let v := index_mut_back b4
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::sent_score]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.sent_score
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (c : Array Std.I64 256#usize) (latent : glaze.latent.Latent)
  (e : glaze_proof.field.Fp) (d : glaze.draw.Draw) :
  Result ((Option glaze_proof.field.Fp) × glaze.draw.Draw)
  := do
  let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let o ← glaze.score.pad kp.tested.kappa c gp.follows.numbers.b
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (kc, _) := val
    let i ← glaze.latent.BITS - glaze.fixed.FRAC
    let i1 ← latent.rho <<< i
    let square ← glaze.fixed.mul i1 latent.rho
    let i2 ← glaze.score.padded gp.follows.score kc gp.follows.numbers.b latent
    let i3 ← i2 + gp.follows.lift
    let i4 ← glaze.fixed.mul_shift square gp.follows.half_t 96#u32
    let wide ← i3 - i4
    let (units, d1) ← glaze.score.dithered d wide
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) kc
    let f ← glaze_proof.field.Fp.from_i64 units
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add e f
    ok (some f1, d1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        glaze_proof.field.Fp residual
    ok (o1, d)

/-- [glaze_lasting::sign::SCORE]
    Source: 'glaze/lasting/src/sign.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.sign.SCORE : Std.U8 := 3#u8

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::score]: loop body 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.score_loop.body
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (msg : Slice Std.U8) (b : Std.Usize) (per : Std.Usize) (bytes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : pool.Run)
  (committed : sign.Committed) (d : glaze.draw.Draw)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (v1 : alloc.vec.Vec Bool)
  (scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Run ×
    sign.Committed × glaze.draw.Draw × (alloc.vec.Vec (Array Std.U8 64#usize))
    × (alloc.vec.Vec Bool) × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)) × Bool) (pool.Run × sign.Committed × (alloc.vec.Vec
    (Array Std.U8 64#usize)) × (alloc.vec.Vec Bool) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, committed, v, v1, scores, fit))
  | some k =>
    let c_tilde := Array.repeat 64#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c_tilde
        { «end» := bytes }
    let i ← k * bytes
    let i1 ← glaze_joined.wire.HEAD + i
    let i2 ← k + 1#usize
    let i3 ← i2 * bytes
    let i4 ← glaze_joined.wire.HEAD + i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := i1, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let c_tilde1 := index_mut_back s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c_tilde1
        { «end» := bytes }
    let c ← glaze_joined.wire.challenge g s3
    let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let live ← glaze.steer.admissible gp.row.core.format c
    let (r1, committed1, d1, fit1, iter2, score) ←
      if live
      then
        if fit
        then
          do
          let i5 ← b * per
          let i6 ← i5 + k
          let e ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              glaze_proof.field.Fp) r.listed.e i6
          let d2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              sign.Drawn) committed.drawn k
          let (o1, d3) ← sign.sent_score g key c d2.latent e d
          let (b1, f) ←
            match o1 with
            | none => ok (false, glaze_proof.field.Fp.ZERO)
            | some o2 => ok (true, o2)
          ok (r, committed, d3, b1, iter1, f)
        else ok (r, committed, d, false, iter1, glaze_proof.field.Fp.ZERO)
      else ok (r, committed, d, fit, iter1, glaze_proof.field.Fp.ZERO)
    let (d2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        sign.Drawn) committed1.drawn k
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes) d2.latent.g
    let v3 := index_mut_back1 { d2 with latent := { d2.latent with g := v2 } }
    let (d3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        sign.Drawn) v3 k
    let i5 ←
      zeroize.Zeroize.Blanket.zeroize I128.Insts.ZeroizeDefaultIsZeroes
        d3.latent.rho
    let v4 :=
      index_mut_back2 { d3 with latent := { d3.latent with rho := i5 } }
    let (d4, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        sign.Drawn) v4 k
    let i6 ←
      zeroize.Zeroize.Blanket.zeroize Usize.Insts.ZeroizeDefaultIsZeroes
        d4.latent.shell
    let v5 ← alloc.vec.Vec.push v c_tilde1
    let v6 ← alloc.vec.Vec.push v1 live
    let (v7, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) scores
    let v8 ← alloc.vec.Vec.push v7 score
    let scores1 := deref_mut_back v8
    let v9 :=
      index_mut_back3 { d4 with latent := { d4.latent with shell := i6 } }
    ok (cont (iter2, r1, { committed1 with drawn := v9 }, d1, v5, v6, scores1,
      fit1))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::score]: loop 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.score_loop
  (iter : core.ops.range.Range Std.Usize) (r : pool.Run)
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (msg : Slice Std.U8) (b : Std.Usize) (per : Std.Usize) (bytes : Std.Usize)
  (committed : sign.Committed) (d : glaze.draw.Draw)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (v1 : alloc.vec.Vec Bool)
  (scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (fit : Bool) :
  Result (pool.Run × sign.Committed × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec Bool) × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)) × Bool)
  := do
  loop
    (fun (iter1, r1, committed1, d1, v2, v3, scores1, fit1) =>
      sign.steps.Pool.score_loop.body g key msg b per bytes iter1 r1 committed1
      d1 v2 v3 scores1 fit1)
    (iter, r, committed, d, v, v1, scores, fit)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::score]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.score
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let b ← glaze_joined.keys.blank fresh
  let r ← error.check error.Abort.Bytes (¬ b)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sign.steps.Pool.block self msg
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let gp ←
        glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
      let bytes ← glaze_joined.wire.hash_bytes g
      let i := Slice.len msg
      let i1 ← gp.row.core.per_block * bytes
      let i2 ← glaze_joined.wire.HEAD + i1
      let r2 ← error.check error.Abort.Form (i = i2)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            sign.Block) self.state val
        let b2 : Bool ←
          match b1 with
          | sign.Block.Fresh => ok false
          | sign.Block.Committed _ => ok false
          | sign.Block.Bound _ _ => ok true
          | sign.Block.Scored _ _ _ => ok false
          | sign.Block.Proved _ => ok false
          | sign.Block.Fixed _ => ok false
          | sign.Block.Tossed _ _ => ok false
          | sign.Block.Weighed _ _ => ok false
          | sign.Block.Spent => ok false
        let r3 ← error.check error.Abort.State b2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (b3, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val
          let (b4, b5) := core.mem.replace b3 sign.Block.Spent
          match b4 with
          | sign.Block.Fresh =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Committed _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Bound committed bound =>
            let a ← pool.Run.sid self.run
            let kp ←
              glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
            let i3 ← lift (UScalar.cast .U32 val)
            let context ← glaze_joined.toss.context a kp.id i3
            let s ← lift (Array.to_slice context)
            let s1 ← lift (Array.to_slice context)
            let z ← sign.hedged key sign.SCORE s1 msg fresh
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
                Std.U8) v ()
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s2 ]))
            let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/score") s3
            let v1 :=
              alloc.vec.Vec.with_capacity glaze_proof.field.Fp
                gp.row.core.per_block
            let scores ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket
                glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
            let v2 :=
              alloc.vec.Vec.with_capacity (Array Std.U8 64#usize)
                gp.row.core.per_block
            let v3 := alloc.vec.Vec.with_capacity Bool gp.row.core.per_block
            let v4 := index_mut_back b5
            let (r4, committed1, v5, v6, z1, fit) ←
              sign.steps.Pool.score_loop
                { start := 0#usize, «end» := gp.row.core.per_block } 
                self.run g key msg val gp.row.core.per_block bytes committed d
                v2 v3 scores true
            if fit
            then
              let v7 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
              let s4 := alloc.vec.Vec.deref v7
              ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s4
              let v8 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
              let s5 := alloc.vec.Vec.deref v8
              let out ← glaze_joined.wire.put_fps s5
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  sign.Block) v4 val
              let v9 :=
                index_mut_back1 (sign.Block.Scored committed1 bound
                  { c_tilde := v5, live := v6, scores := z1 })
              ok (core.result.Result.Ok out,
                { self with run := r4, state := v9 })
            else
              let self1 ←
                sign.steps.Pool.wipe { self with run := r4, state := v4 } val
              ok (core.result.Result.Err error.Abort.Nobody, self1)
          | sign.Block.Scored _ _ _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Proved _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Fixed _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Tossed _ _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Weighed _ _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
          | sign.Block.Spent =>
            let v := index_mut_back b5
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::read_call]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.read_call
  (g : glaze_joined.keys.Group) (msg : Slice Std.U8) :
  Result (Option sign.Asked)
  := do
  let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let gp1 ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let depth ← strings.depth gp1.row.core.per_block
  let sum_at ← glaze_joined.wire.HEAD + 2#usize
  let i ← glaze_joined.wire.cells_bytes g
  let path_at ← sum_at + i
  let i1 ← 64#usize * depth
  let seeds_at ← path_at + i1
  let i2 ← 32#usize * gp.row.core.signers
  let scores_at ← seeds_at + i2
  let i3 ← glaze_proof.pack.fp_bytes gp.row.core.signers
  let «end» ← scores_at + i3
  let i4 := Slice.len msg
  let i5 ← «end» + 2#usize
  if i4 != i5
  then ok none
  else
    let i6 ← Slice.index_usize msg glaze_joined.wire.HEAD
    let i7 ← glaze_joined.wire.HEAD + 1#usize
    let i8 ← Slice.index_usize msg i7
    let i9 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i8 ]))
    let i10 ← lift (UScalar.cast .Usize i9)
    let i11 ← Slice.index_usize msg «end»
    let i12 ← «end» + 1#usize
    let i13 ← Slice.index_usize msg i12
    let i14 ←
      lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i11, i13 ]))
    let i15 ← lift (UScalar.cast .Usize i14)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := sum_at, «end» := path_at }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := path_at, «end» := seeds_at }
    let v1 ← glaze_joined.wire.arrays 64#usize s1
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := seeds_at, «end» := scores_at }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := scores_at, «end» }
    let o ← glaze_joined.wire.get_fps s3 gp.row.core.signers
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (some
        {
          k := i10,
          group := i15,
          sum := v,
          path := v1,
          seeds := v2,
          scores := val
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        sign.Asked residual

/-- [glaze_lasting::sign::PROVE]
    Source: 'glaze/lasting/src/sign.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.sign.PROVE : Std.U8 := 4#u8

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::take]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.take
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (Std.Usize × sign.steps.Taken) error.Abort) ×
    sign.Pool)
  := do
  let b ← glaze_joined.keys.blank fresh
  let r ← error.check error.Abort.Bytes (¬ b)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sign.steps.Pool.block self msg
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← sign.read_call g msg
      let r2 ← core.option.Option.ok_or o error.Abort.Form
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i := alloc.vec.Vec.len self.called
        let free : Bool ←
          if val1.group < i
          then
            do
            let b1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
                self.called val1.group
            ok (¬ b1)
          else ok false
        let b1 := core.option.Option.is_some self.run.record
        let ready : Bool ←
          if b1
          then
            do
            let gp ←
              glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
            ok (val1.k < gp.row.core.per_block)
          else ok false
        let b2 : Bool ←
          if ready
          then
            if free
            then
              do
              let b3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  sign.Block) self.state val
              match b3 with
              | sign.Block.Fresh => ok false
              | sign.Block.Committed _ => ok false
              | sign.Block.Bound _ _ => ok false
              | sign.Block.Scored _ _ _ => ok true
              | sign.Block.Proved _ => ok false
              | sign.Block.Fixed _ => ok false
              | sign.Block.Tossed _ _ => ok false
              | sign.Block.Weighed _ _ => ok false
              | sign.Block.Spent => ok false
            else ok false
          else ok false
        let r3 ← error.check error.Abort.State b2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) self.called val1.group
          let (b3, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val
          let (b4, b5) := core.mem.replace b3 sign.Block.Spent
          match b4 with
          | sign.Block.Fresh =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Committed _ =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Bound _ _ =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Scored committed bound scored =>
            let a ← pool.Run.sid self.run
            let kp ←
              glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
            let i1 ← lift (UScalar.cast .U32 val)
            let a1 ← glaze_joined.toss.context a kp.id i1
            let s ← lift (Array.to_slice a1)
            let seed ← sign.hedged key sign.PROVE s msg fresh
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Ok (val,
              { committed, bound, scored, asked := val1, seed }),
              { self with state := v, called := v1 })
          | sign.Block.Proved _ =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Fixed _ =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Tossed _ _ =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Weighed _ _ =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
          | sign.Block.Spent =>
            let v := index_mut_back1 b5
            let v1 := index_mut_back true
            ok (core.result.Result.Err error.Abort.State,
              { self with state := v, called := v1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Std.Usize × sign.steps.Taken) (core.convert.FromSame
              error.Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Std.Usize × sign.steps.Taken) (core.convert.FromSame error.Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Std.Usize × sign.steps.Taken) (core.convert.FromSame error.Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Std.Usize × sign.steps.Taken) (core.convert.FromSame error.Abort)
        residual
    ok (r1, self)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called::{impl core::ops::function::FnOnce<(glaze_joined::steer::Pick,), bool> for glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called::{closure}<'_0>}::call_once]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.called.closure.Insts.CoreOpsFunctionFnOnceTuplePickBool.call_once
  (c : sign.steps.Pool.called.closure) (tupled_args : glaze_joined.steer.Pick)
  :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
    tupled_args.c_tilde c

/-- Trait implementation: [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called::{impl core::ops::function::FnOnce<(glaze_joined::steer::Pick,), bool> for glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called::{closure}<'_0>}]
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.steps.Pool.called.closure.Insts.CoreOpsFunctionFnOnceTuplePickBool :
  core.ops.function.FnOnce sign.steps.Pool.called.closure
  glaze_joined.steer.Pick Bool := {
  call_once :=
    sign.steps.Pool.called.closure.Insts.CoreOpsFunctionFnOnceTuplePickBool.call_once
}

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called]: loop body 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.called_loop0.body
  (b : Std.Usize) (v : alloc.vec.Vec Std.U8) (set : alloc.vec.Vec Std.Usize)
  (layout1 : layout.Layout) (p : session.Plan) (b1 : Bool) (i : Std.U64)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 65#usize)
  (a2 : Array Std.U8 64#usize) (f : params.Form) (l : ext.Load)
  (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (c1 : moulin_mpc.coins.Coins) (t : moulin_mpc.toss.Tosses)
  (z : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 2#usize))
  (o : Option pairs.Pairs) (o1 : Option session.Session)
  (o2 : Option program.Program) (v1 : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (l1 : pool.Listed) (o3 : Option (Array Std.U8 64#usize))
  (o4 : Option program.Record) (set1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cms : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done cms)
  | some l2 =>
    let i3 ← 32#usize * l2
    let i4 ← l2 + 1#usize
    let i5 ← 32#usize * i4
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i3, «end» := i5 }
    let a3 ←
      pool.Run.sid
        {
          request :=
            {
              set,
              layout := layout1,
              plan := p,
              tossed := b1,
              far := i,
              key := a,
              «name» := a1,
              store := a2,
              form := f
            },
          load := l,
          place := i1,
          channel := c,
          coins := c1,
          tosses := t,
          later := z,
          pairs := o,
          session := o1,
          program := o2,
          pieces := v1,
          round := i2,
          listed := l1,
          toss := o3,
          record := o4
        }
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        set1 l2
    let i7 ← lift (UScalar.cast .U32 b)
    let a4 ← glaze_joined.toss.context a3 i6 i7
    let s ← lift (Array.to_slice a4)
    let a5 ← glaze_joined.wire.pad_commit s seed
    let cms1 ← alloc.vec.Vec.push cms a5
    ok (cont (iter1, cms1))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called]: loop 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.called_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (set : alloc.vec.Vec Std.Usize)
  (layout1 : layout.Layout) (p : session.Plan) (b1 : Bool) (i : Std.U64)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 65#usize)
  (a2 : Array Std.U8 64#usize) (f : params.Form) (l : ext.Load)
  (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (c1 : moulin_mpc.coins.Coins) (t : moulin_mpc.toss.Tosses)
  (z : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 2#usize))
  (o : Option pairs.Pairs) (o1 : Option session.Session)
  (o2 : Option program.Program) (v1 : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (l1 : pool.Listed) (o3 : Option (Array Std.U8 64#usize))
  (o4 : Option program.Record) (set1 : alloc.vec.Vec Std.Usize)
  (cms : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, cms1) => sign.steps.Pool.called_loop0.body b v set layout1 p
      b1 i a a1 a2 f l i1 c c1 t z o o1 o2 v1 i2 l1 o3 o4 set1 iter1 cms1)
    (iter, cms)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called]: loop body 1:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.called_loop1.body
  (v : alloc.vec.Vec glaze_proof.field.Fp) (attempt : Std.Usize)
  (lambda : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (link : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done link)
  | some j =>
    let (f, index_mut_back) ← Array.index_mut_usize link j
    let f1 ← Array.index_usize lambda j
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v attempt
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f3
    let a := index_mut_back f4
    ok (cont (iter1, a))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called]: loop 1:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.called_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (attempt : Std.Usize)
  (lambda : Array glaze_proof.field.Fp 4#usize)
  (link : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, link1) => sign.steps.Pool.called_loop1.body v attempt lambda
      iter1 link1)
    (iter, link)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::called]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.called
  (self : sign.Pool) (g : glaze_joined.keys.Group) (b : Std.Usize)
  (taken : sign.steps.Taken) :
  Result ((core.result.Result sign.Called error.Abort) × sign.steps.Taken)
  := do
  let record ← core.option.Option.as_ref self.run.record
  let r ← core.option.Option.ok_or record error.Abort.State
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← b * self.run.request.layout.per_block
    let attempt ← i + taken.asked.k
    let i1 := alloc.vec.Vec.len self.run.request.set
    let cms := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i1
    let i2 := alloc.vec.Vec.len self.run.request.set
    let cms1 ←
      sign.steps.Pool.called_loop0 { start := 0#usize, «end» := i2 } b
        taken.asked.seeds self.run.request.set self.run.request.layout
        self.run.request.plan self.run.request.tossed self.run.request.far
        self.run.request.key self.run.request.name self.run.request.store
        self.run.request.form self.run.load self.run.place self.run.channel
        self.run.coins self.run.tosses self.run.later self.run.pairs
        self.run.session self.run.program self.run.pieces self.run.round
        self.run.listed self.run.toss self.run.record self.run.request.set cms
    let a ← pool.Run.sid self.run
    let s := alloc.vec.Vec.deref taken.asked.sum
    let a1 ← glaze_joined.wire.sum_leaf a b taken.asked.k s
    let s1 := alloc.vec.Vec.deref taken.asked.path
    let root ← glaze_joined.wire.sum_root a1 taken.asked.k s1
    let summed ←
      alloc.vec.CloneVec.clone glaze_proof.field.Fp.Insts.CoreCloneClone
        taken.asked.scores
    let f ← program.Record.last val self.run.request.layout attempt
    let f1 ← pool.moved f
    let summed1 ← alloc.vec.Vec.push summed f1
    let s2 := alloc.vec.Vec.deref cms1
    let a2 ← glaze_joined.wire.bound s2 root
    let bound ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a2
        taken.bound.digest
    let i3 ← 32#usize * self.run.place
    let i4 ← self.run.place + 1#usize
    let i5 ← 32#usize * i4
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        taken.asked.seeds { start := i3, «end» := i5 }
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) taken.committed.seed
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let own ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s3 s4
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        taken.scored.live taken.asked.k
    let scored : Bool ←
      if b1
      then
        do
        let f2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) taken.asked.scores self.run.place
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))
            taken.scored.scores
        let f3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) v1 taken.asked.k
        glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp.eq f2 f3
      else ok false
    let b2 : Bool ←
      if bound
      then
        if own
        then
          if scored
          then
            let s5 := alloc.vec.Vec.deref summed1
            glaze_joined.wire.in_window g s5
          else ok false
        else ok false
      else ok false
    let r1 ← error.check error.Abort.State b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a3 ← pool.Run.sid self.run
      let s5 := alloc.vec.Vec.deref self.run.request.set
      let s6 := alloc.vec.Vec.deref taken.asked.sum
      let s7 := alloc.vec.Vec.deref taken.asked.seeds
      let o ← glaze_joined.wire.open_sum g a3 s5 b taken.asked.k s6 s7
      let r2 ← core.option.Option.ok_or o error.Abort.Form
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let gp ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
        let s8 := alloc.vec.Vec.deref val1
        let pick ← glaze_joined.steer.steer gp.steering taken.bound.mu s8
        let c_tilde ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) taken.scored.c_tilde taken.asked.k
        let b3 ←
          core.option.Option.is_some_and
            sign.steps.Pool.called.closure.Insts.CoreOpsFunctionFnOnceTuplePickBool
            pick c_tilde
        let r3 ← error.check error.Abort.State b3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let r4 ← sign.steps.Pool.toss self
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let lambda ← strings.lambda val2 attempt
            let link ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                glaze_proof.field.Fp 4#usize)) self.run.listed.mu b
            let link1 ←
              sign.steps.Pool.called_loop1
                { start := 0#usize, «end» := 4#usize } self.run.listed.e
                attempt lambda link
            let a4 ← pool.Run.last self.run
            let s9 := alloc.vec.Vec.deref taken.asked.scores
            let first ←
              strings.first_view taken.bound.content a4 taken.asked.k
                taken.asked.group s9
            let (d, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                sign.Drawn) taken.committed.drawn taken.asked.k
            let (v1, v2) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                Std.I64 256#usize)) d.y
            let z ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
                I64.Insts.ZeroizeDefaultIsZeroes))) v1
            let v3 ←
              alloc.vec.CloneVec.clone
                glaze_proof.field.Fp.Insts.CoreCloneClone taken.asked.scores
            let a5 ←
              ct.open (Array.Insts.CoreMarkerCopy 4#usize
                glaze_proof.field.Fp.Insts.CoreMarkerCopy) link1
            let l ←
              claims.Lanes.new self.run.request.layout self.run.request.far val
                attempt taken.asked.group first
            let v4 := index_mut_back { d with y := v2 }
            ok (core.result.Result.Ok
              {
                y := z,
                content := taken.bound.content,
                attempt := taken.asked.k,
                group := taken.asked.group,
                c_tilde,
                scores := v3,
                link := a5,
                first,
                lanes := l
              },
              { taken with committed := { taken.committed with drawn := v4 } })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                sign.Called (core.convert.FromSame error.Abort) residual
            ok (r5, taken)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              sign.Called (core.convert.FromSame error.Abort) residual
          ok (r4, taken)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            sign.Called (core.convert.FromSame error.Abort) residual
        ok (r3, taken)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          sign.Called (core.convert.FromSame error.Abort) residual
      ok (r2, taken)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        sign.Called (core.convert.FromSame error.Abort) residual
    ok (r1, taken)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::statement]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.statement
  (self : sign.Pool) (g : glaze_joined.keys.Group) (b : Std.Usize)
  (c : sign.Called) (l : Std.Usize) (link : Array glaze_proof.field.Fp 4#usize)
  :
  Result (Option relation.Statement)
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch self.run.toss
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.run.request.set l
    let gp1 ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let i ← b * gp1.row.core.per_block
    let attempt ← i + c.attempt
    let i1 ← glaze_joined.wire.hash_bytes g
    let c_tilde ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c.c_tilde
        { «end» := i1 }
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) c.scores l
    let f1 ← Array.index_usize link 0#usize
    let f2 ← Array.index_usize link 1#usize
    let f3 ← Array.index_usize link 2#usize
    let f4 ← Array.index_usize link 3#usize
    let s ← lift (Array.to_slice (Array.make 5#usize [ f, f1, f2, f3, f4 ]))
    let values ← glaze_joined.wire.put_fps s
    let i2 ← lift (UScalar.cast .U16 party)
    let number ← lift (core.num.U16.to_le_bytes i2)
    let i3 ← lift (UScalar.cast .U16 c.attempt)
    let k ← lift (core.num.U16.to_le_bytes i3)
    let s1 ← lift (Array.to_slice c.content)
    let a ← pool.Run.last self.run
    let s2 ← lift (Array.to_slice a)
    let s3 ← lift (Array.to_slice number)
    let s4 ← lift (Array.to_slice k)
    let s5 := alloc.vec.Vec.deref values
    let gp2 ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let v ← glaze_joined.rows.record gp2.row
    let s6 := alloc.vec.Vec.deref v
    let a1 ← pool.Run.sid self.run
    let i4 ← lift (UScalar.cast .U32 b)
    let a2 ← glaze_joined.toss.context a1 party i4
    let s7 ←
      lift (Array.to_slice
        (Array.make 7#usize [ s1, s2, s3, s4, c_tilde, s5, s6 ]))
    let a3 ← glaze_joined.wire.digest (Rust.toStr "glaze-lasting/statement") s7
    let i5 ← lift (UScalar.cast .U64 attempt)
    let a4 ← glaze_joined.wire.challenge g c_tilde
    let v1 ← glaze_joined.rotation.matrix val party b
    let a5 ← glaze_joined.toss.shifts val party attempt
    let a6 ← strings.lambda val attempt
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) c.scores l
    ok (some
      {
        context := a2,
        binding := a3,
        attempt := i5,
        numbers :=
          {
            m0 := gp.follows.numbers.m0,
            m1 := gp.follows.numbers.m1,
            b := gp.follows.numbers.b,
            constant := gp.follows.numbers.constant,
            slack := gp.follows.numbers.slack,
            n1 := gp.follows.numbers.n1
          },
        c := a4,
        rotation := v1,
        shifts := a5,
        lambda := a6,
        score := f5,
        link
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      relation.Statement residual

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::witness]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.witness
  (self : sign.Pool) (key : glaze_joined.keys.Key) (b : Std.Usize)
  (st : relation.Statement) (drawn : sign.Drawn) (k : Std.Usize) :
  Result (relation.Block × relation.Pre × (alloc.vec.Vec Std.U8))
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.run.listed.seeds b
  let a1 ← glaze_joined.keys.Key.kappa key
  let i ← lift (UScalar.cast .Usize st.attempt)
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) self.run.listed.e i
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_proof.field.Fp 4#usize)) self.run.listed.mu b
  let pre ← strings.pre drawn.fixed f a2
  let s ← lift (Array.to_slice st.context)
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.run.listed.leaves b
  let s1 := alloc.vec.Vec.deref v
  let v1 ← strings.shorts s1
  let s2 := alloc.vec.Vec.deref v1
  let (_, path) ← strings.root_and_path s s2 k
  let s3 := alloc.vec.Vec.deref path
  let v2 ← strings.packed s3
  ok ({ context := st.context, seed := a, kappa := a1 }, pre, v2)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::differences]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.differences
  (self : sign.Pool) (c : sign.Called) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) error.Abort)
  := do
  let o ← core.option.Option.as_ref self.run.session
  let r ← core.option.Option.ok_or o error.Abort.State
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← session.Session.impl.slots val
    let shares ← claims.Lanes.shares c.lanes s
    let s1 ← lift (Array.to_slice c.first)
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s4 ←
      pairs.Pairs.add_zero_p val.pairs (Rust.toStr "glaze-lasting/difference") s2 s3
    let v1 := deref_mut_back1 s4
    let shares1 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
    let s5 := alloc.vec.Vec.deref v2
    ct.open_slice moulin_core.field.Fp.Insts.CoreMarkerCopy s5
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
    let s6 := alloc.vec.Vec.deref v3
    let v4 ←
      moulin_core.pack.write_values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s6
    ok (core.result.Result.Ok v4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::open_leaf::{impl core::ops::function::FnOnce<(glaze_lasting::relation::Fail,), glaze_lasting::error::Abort> for glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::open_leaf::{closure}}::call_once]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
  (c : sign.steps.Pool.open_leaf.closure) (tupled_args : relation.Fail) :
  Result error.Abort
  := do
  ok error.Abort.Nobody

/-- Trait implementation: [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::open_leaf::{impl core::ops::function::FnOnce<(glaze_lasting::relation::Fail,), glaze_lasting::error::Abort> for glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::open_leaf::{closure}}]
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.steps.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort
  : core.ops.function.FnOnce sign.steps.Pool.open_leaf.closure relation.Fail
  error.Abort := {
  call_once :=
    sign.steps.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
}

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::open_leaf]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.open_leaf
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (b : Std.Usize) (t : sign.steps.Taken) :
  Result (core.result.Result (sign.Called × (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let (r, t1) ← sign.steps.Pool.called self g b t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← sign.steps.Pool.statement self g b val self.run.place val.link
    let r1 ← core.option.Option.ok_or o error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let drawn ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Drawn)
          t1.committed.drawn val.attempt
      let (block, pre, path) ←
        sign.steps.Pool.witness self key b val1 drawn val.attempt
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.run.listed.caps b
      let s := alloc.vec.Vec.deref v
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) t1.seed
      let s1 := alloc.vec.Vec.deref v1
      let proof ← relation.prove val1 block s pre drawn.radius s1
      let r2 ←
        core.result.Result.map_err
          sign.steps.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort
          proof ()
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s2 ← lift (Array.to_slice val.link)
        let out ← glaze_joined.wire.put_fps s2
        let r3 ← sign.steps.Pool.differences self val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s3 := alloc.vec.Vec.deref val3
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
          let s4 := alloc.vec.Vec.deref path
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s4
          let s5 := alloc.vec.Vec.deref val2
          let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s5
          let s6 := alloc.vec.Vec.deref out3
          ct.open_slice core.marker.CopyU8 s6
          ok (core.result.Result.Ok (val, out3))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (sign.Called × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sign.Called × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.Called × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sign.Called × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::prove]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.prove
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let (r, self1) ← sign.steps.Pool.take self g key msg fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (b, taken) := val
    let made ← sign.steps.Pool.open_leaf self1 g key b taken
    let self2 ← sign.steps.Pool.wipe self1 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch made
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (called, out) := val1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) self2.state b
      let v := index_mut_back (sign.Block.Proved called)
      ok (core.result.Result.Ok out, { self2 with state := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r1, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::sums_bytes]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.sums_bytes (self : sign.Pool) : Result Std.Usize := do
  let i ← claims.Lanes.count self.run.request.layout
  glaze_proof.pack.fp_bytes i

/-- [glaze_lasting::sign::read_links]: loop body 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.read_links_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (Option (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let i1 ← i * glaze_joined.wire.LINK
    let i2 ← i + 1#usize
    let i3 ← i2 * glaze_joined.wire.LINK
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let o1 ← glaze_joined.wire.get_fps s 4#usize
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 0#usize
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 1#usize
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 2#usize
      let f3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 3#usize
      let out1 ←
        alloc.vec.Vec.push out (Array.make 4#usize [ f, f1, f2, f3 ] : Array
          glaze_proof.field.Fp 4#usize)
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) residual
      ok (done o2)

/-- [glaze_lasting::sign::read_links]: loop 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.read_links_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (Option (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)))
  := do
  loop
    (fun (iter1, out1) => sign.read_links_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_lasting::sign::read_links]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.read_links
  (b : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)))
  := do
  let i := Slice.len b
  let i1 ← i / glaze_joined.wire.LINK
  let out :=
    alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) i1
  let i2 := Slice.len b
  let i3 ← i2 / glaze_joined.wire.LINK
  sign.read_links_loop { start := 0#usize, «end» := i3 } b out

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::read_sums]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.read_sums
  (self : sign.Pool) (c : sign.Called) (links : Slice Std.U8)
  (sums : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)) × (alloc.vec.Vec moulin_core.field.Fp)) error.Abort)
  := do
  let o ← sign.read_links links
  let r ← core.option.Option.ok_or o error.Abort.Form
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← claims.Lanes.count self.run.request.layout
    let v ← moulin_core.pack.Vector.values i
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let b ← moulin_core.pack.fits s sums
    let r1 ← error.check error.Abort.Form b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          glaze_proof.field.Fp 4#usize)) val self.run.place
      let b1 ←
        core.array.equality.PartialEqArray.eq
          glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a c.link
      let r2 ← error.check error.Abort.State b1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let values ←
          moulin_core.pack.read_into
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar sums
            (alloc.vec.Vec.new moulin_core.field.Fp)
        ok (core.result.Result.Ok (val, values))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) ×
          (alloc.vec.Vec moulin_core.field.Fp)) (core.convert.FromSame
          error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
        moulin_core.field.Fp)) (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) × (alloc.vec.Vec
      moulin_core.field.Fp)) (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::sign::back]: loop body 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.back_loop.body
  (x : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array moulin_core.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 4#usize)) (Array moulin_core.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let f ← Array.index_usize x j
    let i ← glaze_proof.field.Fp.to_u64 f
    let f1 ← moulin_core.field.Fp.reduce i
    let a ← Array.update out j f1
    ok (cont (iter1, a))

/-- [glaze_lasting::sign::back]: loop 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.back_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Array glaze_proof.field.Fp 4#usize)
  (out : Array moulin_core.field.Fp 4#usize) :
  Result (Array moulin_core.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, out1) => sign.back_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting::sign::back]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.back
  (x : Array glaze_proof.field.Fp 4#usize) :
  Result (Array moulin_core.field.Fp 4#usize)
  := do
  let out := Array.repeat 4#usize moulin_core.field.Fp.ZERO
  sign.back_loop { start := 0#usize, «end» := 4#usize } x out

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::weighed]: loop body 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.weighed_loop.body
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (link : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done link)
  | some x =>
    let i ← x % 4#usize
    let (f, index_mut_back) ← Array.index_mut_usize link i
    let i1 ← x / 4#usize
    let i2 ← x % 4#usize
    let a ← Slice.index_usize links i1
    let f1 ← Array.index_usize a i2
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let a1 := index_mut_back f2
    ok (cont (iter1, a1))

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::weighed]: loop 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (link : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, link1) => sign.steps.Pool.weighed_loop.body links iter1 link1)
    (iter, link)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::weighed]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.weighed
  (self : sign.Pool) (loaded : store.Loaded) (b : Std.Usize) (c : sign.Called)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (sums : Slice moulin_core.field.Fp) (vw : Array Std.U8 64#usize) :
  Result ((core.result.Result (check.Call × (alloc.vec.Vec Std.U8))
    error.Abort) × sign.Pool)
  := do
  let r ← sign.steps.Pool.toss self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let link := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
    let i := Slice.len links
    let i1 ← 4#usize * i
    let link1 ←
      sign.steps.Pool.weighed_loop { start := 0#usize, «end» := i1 } links link
    let o ← core.option.Option.as_ref self.run.record
    let r1 ← core.option.Option.ok_or o error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 ← b * self.run.request.layout.per_block
      let i3 ← i2 + c.attempt
      let a ← strings.lambda val i3
      let lambda ← sign.back a
      let a1 ← sign.back link1
      let claims1 ←
        claims.Lanes.claims c.lanes self.run.request.layout val1 sums lambda a1
      match self.run.session with
      | none => ok (core.result.Result.Err error.Abort.State, self)
      | some session1 =>
        let s := alloc.vec.Vec.deref claims1
        let (r2, session2) ← check.Session.check session1 loaded c.group s vw
        ok (r2,
          { self with run := { self.run with session := (some session2) } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (check.Call × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::weigh]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.weigh
  (self : sign.Pool) (loaded : store.Loaded) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let r ← sign.steps.Pool.block self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
        self.state val
    let b1 : Bool ←
      match b with
      | sign.Block.Fresh => ok false
      | sign.Block.Committed _ => ok false
      | sign.Block.Bound _ _ => ok false
      | sign.Block.Scored _ _ _ => ok false
      | sign.Block.Proved _ => ok true
      | sign.Block.Fixed _ => ok false
      | sign.Block.Tossed _ _ => ok false
      | sign.Block.Weighed _ _ => ok false
      | sign.Block.Spent => ok false
    let r1 ← error.check error.Abort.State b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (b2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) self.state val
      let (b3, b4) := core.mem.replace b2 sign.Block.Spent
      match b3 with
      | sign.Block.Fresh =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Committed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Bound _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Scored _ _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Proved called =>
        let i := alloc.vec.Vec.len self.run.request.set
        let i1 ← glaze_joined.wire.LINK * i
        let «end» ← glaze_joined.wire.HEAD + i1
        let i2 := Slice.len msg
        let v := index_mut_back b4
        let i3 ← sign.steps.Pool.sums_bytes { self with state := v }
        let i4 ← «end» + i3
        let r2 ← error.check error.Abort.Form (i2 = i4)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
              { start := glaze_joined.wire.HEAD, «end» }
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
              { start := «end» }
          let r3 ←
            sign.steps.Pool.read_sums { self with state := v } called s s1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (links, sums) := val1
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
                { start := glaze_joined.wire.HEAD, «end» }
            let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
                { start := «end» }
            let digest ← strings.second_view called.first s2 s3 s4
            let s5 := alloc.vec.Vec.deref links
            let s6 := alloc.vec.Vec.deref sums
            let (r4, self1) ←
              sign.steps.Pool.weighed { self with state := v } loaded val
                called s5 s6 digest
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (checking, out) := val2
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  sign.Block) self1.state val
              let v1 :=
                index_mut_back1 (sign.Block.Weighed
                  { called, view := { digest, links }, tossed := none }
                  checking)
              ok (core.result.Result.Ok out, { self1 with state := v1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                  residual
              ok (r5, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r4, { self with state := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r3, { self with state := v })
      | sign.Block.Fixed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Tossed _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Weighed _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Spent =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::test]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.test
  (self : sign.Pool) (loaded : store.Loaded) (b : Std.Usize)
  (msg : Slice Std.U8) :
  Result ((core.result.Result store.Write error.Abort) × sign.Pool ×
    store.Loaded)
  := do
  let (b1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice sign.Block)
      self.state b
  let (b2, b3) := core.mem.replace b1 sign.Block.Spent
  match b2 with
  | sign.Block.Fresh =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Committed _ =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Bound _ _ =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Scored _ _ _ =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Proved _ =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Fixed _ =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Tossed _ _ =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)
  | sign.Block.Weighed weighed checking =>
    let i := alloc.vec.Vec.len self.run.request.set
    let i1 ← i - 1#usize
    let i2 ← check.bytes self.run.request.plan.lanes
    let i3 ← i1 * i2
    let «end» ← glaze_joined.wire.HEAD + i3
    let i4 := Slice.len msg
    let r ← error.check error.Abort.Form (i4 >= «end»)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self.run.session with
      | none =>
        let v := index_mut_back b3
        ok (core.result.Result.Err error.Abort.State, { self with state := v },
          loaded)
      | some session1 =>
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
            { start := glaze_joined.wire.HEAD, «end» }
        let (r1, session2, loaded1) ←
          check.Session.test session1 loaded checking s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (tested, write) := val
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
              { start := «end» }
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          let v1 := index_mut_back b3
          ok (core.result.Result.Ok write,
            {
              self
                with
                run := { self.run with session := (some session2) },
                state := v1,
                waiting := (some (sign.Waiting.Answer b weighed tested v))
            }, loaded1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Write (core.convert.FromSame error.Abort) residual
          let v := index_mut_back b3
          ok (r2,
            {
              self
                with
                run := { self.run with session := (some session2) }, state := v
            }, loaded1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Write (core.convert.FromSame error.Abort) residual
      let v := index_mut_back b3
      ok (r1, { self with state := v }, loaded)
  | sign.Block.Spent =>
    let v := index_mut_back b3
    ok (core.result.Result.Err error.Abort.State, { self with state := v },
      loaded)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::fits]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Pool.fits
  (self : sign.Pool) (b : Std.Usize) («public» : relation.Statement)
  (opened : sign.tossed.Opened) (l : Std.Usize) (k : Std.Usize)
  (path : Slice (Array Std.U8 64#usize)) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.run.listed.roots
  let s1 ← pool.Run.entry_of self.run s l b
  let v ← strings.shorts s1
  let root ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) v 0#usize
  let s2 ← lift (Array.to_slice «public».context)
  let gamma ← relation.tossed.coefficients self.run.listed.early s2
  let s3 := alloc.vec.Vec.deref gamma
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.Usize
      11#usize)) opened.positions l
  let o ← relation.tossed.verify «public» root s3 a bytes
  match o with
  | none => ok false
  | some p =>
    let (got, string) := p
    let s4 ← lift (Array.to_slice «public».context)
    let «over» ← strings.climb s4 got.leaf k path
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) string
        { «end» := strings.SHORT }
    let i ← strings.SHORT * l
    let i1 ← l + 1#usize
    let i2 ← strings.SHORT * i1
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        opened.strings { start := i, «end» := i2 }
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s5 s6
    if b1
    then
      let s7 ← lift (Array.to_slice «public».context)
      let a1 ← glaze_joined.tossed.half s7 got.block «over»
      let s8 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
          { «end» := strings.SHORT }
      let i3 ← glaze_joined.tossed.OPENING
      let i4 ← i3 * l
      let i5 ← i4 + 32#usize
      let i6 ← l + 1#usize
      let i7 ← glaze_joined.tossed.OPENING
      let i8 ← i7 * i6
      let s9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          opened.sent { start := i5, «end» := i8 }
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s8 s9
    else ok false

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::holds]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.holds
  (self : sign.Pool) (g : glaze_joined.keys.Group) (b : Std.Usize)
  (w : sign.Weighed) (l : Std.Usize) (reply : Slice Std.U8) :
  Result Bool
  := do
  let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← strings.depth gp.row.core.per_block
  let cut ← strings.SHORT * i
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_proof.field.Fp 4#usize)) w.view.links l
  let o ← sign.steps.Pool.statement self g b w.called l a
  match o with
  | none => ok false
  | some «public» =>
    let i1 := Slice.len reply
    if i1 < cut
    then ok false
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := cut }
      let path ← strings.shorts s
      match w.tossed with
      | none =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
            { start := cut }
        let o1 ← relation.verify «public» s1
        match o1 with
        | none => ok false
        | some opened =>
          let s2 ← lift (Array.to_slice «public».context)
          let s3 := alloc.vec.Vec.deref path
          let root ← strings.climb s2 opened.leaf w.called.attempt s3
          let s4 ← lift (Array.to_slice «public».context)
          let node ← strings.node s4 opened.block root
          let s5 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) node
              { «end» := strings.SHORT }
          let s6 := alloc.vec.Vec.deref self.run.listed.list
          let s7 ← pool.Run.entry_of self.run s6 l b
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s5 s7
      | some opened =>
        let s1 := alloc.vec.Vec.deref path
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
            { start := cut }
        sign.tossed.Pool.fits self b «public» opened l w.called.attempt s1 s2

/-- [glaze_lasting::sign::spans]: loop body 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.spans_loop.body
  (msg : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × Std.Usize) (Option (alloc.vec.Vec (Std.Usize ×
    Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := Slice.len msg
    if «at» = i
    then ok (done (some out))
    else ok (done none)
  | some _ =>
    let i := Slice.len msg
    let i1 ← «at» + 2#usize
    if i < i1
    then ok (done none)
    else
      let i2 ← «at» + 2#usize
      let i3 ← Slice.index_usize msg «at»
      let i4 ← «at» + 1#usize
      let i5 ← Slice.index_usize msg i4
      let i6 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i3, i5 ]))
      let i7 ← lift (UScalar.cast .Usize i6)
      let «end» ← i2 + i7
      let i8 ← «at» + 2#usize
      let out1 ← alloc.vec.Vec.push out (i8, «end»)
      ok (cont (iter1, out1, «end»))

/-- [glaze_lasting::sign::spans]: loop 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.spans_loop
  (iter : core.ops.range.Range Std.Usize) (msg : Slice Std.U8)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, out1, at1) => sign.spans_loop.body msg iter1 out1 at1)
    (iter, out, «at»)

/-- [glaze_lasting::sign::spans]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.spans
  (msg : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) count
  sign.spans_loop { start := 0#usize, «end» := count } msg out 0#usize

/-- [glaze_lasting::sign::add_mask]: loop body 1:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.add_mask_loop0_loop0.body
  (b : Array Std.U8 10#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Std.U64) (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Array.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 8#usize * i
    let i4 ← i2 <<< i3
    let low1 ← lift (low ||| i4)
    let i5 ← 5#usize + i
    let i6 ← Array.index_usize b i5
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← 8#usize * i
    let i9 ← i7 <<< i8
    let high1 ← lift (high ||| i9)
    ok (cont (iter1, low1, high1))

/-- [glaze_lasting::sign::add_mask]: loop 1:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.add_mask_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 10#usize)
  (low : Std.U64) (high : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, low1, high1) => sign.add_mask_loop0_loop0.body b iter1 low1
      high1)
    (iter, low, high)

/-- [glaze_lasting::sign::add_mask]: loop body 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.add_mask_loop0.body
  (up : Bool) (top : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (masks : Slice Std.I64) (d : glaze.draw.Draw) (b : Array Std.U8 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    glaze.draw.Draw × (Array Std.U8 10#usize)) ((Slice Std.I64) × (Array Std.U8
    10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, b))
  | some x =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (d1, s1) ← glaze.draw.Draw.fill d s
    let b1 := to_slice_mut_back s1
    let (low, high) ←
      sign.add_mask_loop0_loop0 { start := 0#usize, «end» := 5#usize } b1 0#u64
        0#u64
    let i ← glaze_joined.wire.prime.reduce high
    let i1 ← glaze_joined.wire.prime.mul i top
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← glaze_joined.wire.prime.reduce low
    let i4 ← lift (UScalar.hcast .I64 i3)
    let m ← i2 + i4
    let m1 ← if up
             then ok m
             else -. m
    let i5 ← Slice.index_usize masks x
    let i6 ← i5 + m1
    let s2 ← Slice.update masks x i6
    ok (cont (iter1, s2, d1, b1))

/-- [glaze_lasting::sign::add_mask]: loop 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.add_mask_loop0
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.I64) (up : Bool)
  (d : glaze.draw.Draw) (b : Array Std.U8 10#usize) (top : Std.U32) :
  Result ((Slice Std.I64) × (Array Std.U8 10#usize))
  := do
  loop
    (fun (iter1, masks1, d1, b1) => sign.add_mask_loop0.body up top iter1
      masks1 d1 b1)
    (iter, masks, d, b)

/-- [glaze_lasting::sign::add_mask]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.add_mask
  (masks : Slice Std.I64) (pair : Array Std.U8 32#usize)
  (label : Array Std.U8 64#usize) (up : Bool) :
  Result (Slice Std.I64)
  := do
  let s ← lift (Array.to_slice pair)
  let s1 ← lift (Array.to_slice label)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/mask") s2
  let b := Array.repeat 10#usize 0#u8
  let i ← 1#u64 <<< 40#i32
  let top ← glaze_joined.wire.prime.reduce i
  let i1 := Slice.len masks
  let (masks1, b1) ←
    sign.add_mask_loop0 { start := 0#usize, «end» := i1 } masks up d b top
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok masks1

/-- [glaze_lasting::sign::response]: loop body 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.response_loop0.body
  (key : glaze_joined.keys.Key) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i =>
    let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kp.set i
    let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    if other != kp1.id
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) masks
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let kp2 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) kp2.pairs other
      let kp3 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let s1 ← sign.add_mask s a label (other > kp3.id)
      let v1 := deref_mut_back1 s1
      let masks1 := deref_mut_back v1
      ok (cont (iter1, masks1))
    else ok (cont (iter1, masks))

/-- [glaze_lasting::sign::response]: loop 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.response_loop0
  (iter : core.ops.range.Range Std.Usize) (key : glaze_joined.keys.Key)
  (label : Array Std.U8 64#usize)
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, masks1) => sign.response_loop0.body key label iter1 masks1)
    (iter, masks)

/-- [glaze_lasting::sign::response]: loop body 2:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.response_loop1_loop0.body
  (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (j : Std.Usize) (cs : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some i =>
    let i1 ← Array.index_usize cs i
    let i2 ← glaze_joined.wire.prime.reduce_signed i1
    let i3 ← glaze_joined.wire.prime.mul i2 inverse
    let share ← lift (UScalar.hcast .I64 i3)
    let a ← Slice.index_usize y j
    let i4 ← Array.index_usize a i
    let i5 ← i4 + share
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) masks
    let i6 ← j * glaze.ring.N
    let i7 ← i6 + i
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i7
    let i9 ← i5 + i8
    let i10 ← glaze_joined.wire.prime.reduce_signed i9
    let vals1 ← alloc.vec.Vec.push vals i10
    ok (cont (iter1, vals1))

/-- [glaze_lasting::sign::response]: loop 2:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.response_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (vals : alloc.vec.Vec Std.U32) (j : Std.Usize) (cs : Array Std.I64 256#usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, vals1) => sign.response_loop1_loop0.body y masks inverse j cs
      iter1 vals1)
    (iter, vals)

/-- [glaze_lasting::sign::response]: loop body 1:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.response_loop1.body
  (key : glaze_joined.keys.Key) (c : Array Std.I64 256#usize)
  (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some j =>
    let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) kp.share j
    let cs ← glaze.ring.mul_sparse c a
    let vals1 ←
      sign.response_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N } y
        masks inverse vals j cs
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) cs
    ok (cont (iter1, vals1))

/-- [glaze_lasting::sign::response]: loop 1:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.response_loop1
  (iter : core.ops.range.Range Std.Usize) (key : glaze_joined.keys.Key)
  (c : Array Std.I64 256#usize) (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (vals : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, vals1) => sign.response_loop1.body key c y masks inverse iter1
      vals1)
    (iter, vals)

/-- [glaze_lasting::sign::response]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.response
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (label : Array Std.U8 64#usize) (c : Array Std.I64 256#usize)
  (y : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let l ← glaze.params.Format.l gp.row.core.format
  let i ← l * glaze.ring.N
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let masks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let i1 := alloc.vec.Vec.len kp.set
  let masks1 ←
    sign.response_loop0 { start := 0#usize, «end» := i1 } key label masks
  let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let inverse ← glaze_joined.wire.prime.inverse kp1.scale
  let i2 ← l * glaze.ring.N
  let vals := alloc.vec.Vec.with_capacity Std.U32 i2
  let vals1 ←
    sign.response_loop1 { start := 0#usize, «end» := l } key c y masks1 inverse
      vals
  let i3 ← glaze_joined.wire.response_bytes g
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let s := alloc.vec.Vec.deref vals1
  glaze_joined.wire.pack_bits s glaze_joined.wire.RESPONSE_BITS out

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::respond]: loop body 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.steps.Pool.respond_loop.body
  (v : alloc.vec.Vec Std.Usize) (l : layout.Layout) (p : session.Plan)
  (b : Bool) (i : Std.U64) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 65#usize) (a2 : Array Std.U8 64#usize) (f : params.Form)
  (l1 : ext.Load) (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (c1 : moulin_mpc.coins.Coins) (t : moulin_mpc.toss.Tosses)
  (z : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 2#usize))
  (o : Option pairs.Pairs) (o1 : Option session.Session)
  (o2 : Option program.Program) (v1 : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (l2 : pool.Listed) (o3 : Option (Array Std.U8 64#usize))
  (o4 : Option program.Record) (v2 : alloc.vec.Vec sign.Block)
  (v3 : alloc.vec.Vec Bool) (o5 : Option sign.Waiting)
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key) (b1 : Std.Usize)
  (w : sign.Weighed) (proofs : Slice Std.U8) (places : alloc.vec.Vec Std.Usize)
  (replies : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    (alloc.vec.Vec Std.U8) error.Abort))
  := do
  let (o6, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o6 with
  | none =>
    let i3 ← glaze_joined.wire.hash_bytes g
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w.called.c_tilde
        { «end» := i3 }
    let c2 ← glaze_joined.wire.challenge g s
    let a3 ← strings.label w.view.digest
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        w.called.y
    let s1 := alloc.vec.Vec.deref v4
    let v5 ← sign.response g key a3 c2 s1
    ok (done (core.result.Result.Ok v5))
  | some i3 =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i3
    let (i5, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) replies i3
    let (_, i6) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) replies i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) proofs { start := i5, «end» := i6 }
    let b2 ←
      sign.steps.Pool.holds
        {
          run :=
            {
              request :=
                {
                  set := v,
                  layout := l,
                  plan := p,
                  tossed := b,
                  far := i,
                  key := a,
                  «name» := a1,
                  store := a2,
                  form := f
                },
              load := l1,
              place := i1,
              channel := c,
              coins := c1,
              tosses := t,
              later := z,
              pairs := o,
              session := o1,
              program := o2,
              pieces := v1,
              round := i2,
              listed := l2,
              toss := o3,
              record := o4
            },
          state := v2,
          called := v3,
          waiting := o5
        } g b1 w i4 s
    let r ← error.check error.Abort.Proof b2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont iter1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (done r1)

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::respond]: loop 0:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.steps.Pool.respond_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (l : layout.Layout) (p : session.Plan) (b : Bool) (i : Std.U64)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 65#usize)
  (a2 : Array Std.U8 64#usize) (f : params.Form) (l1 : ext.Load)
  (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (c1 : moulin_mpc.coins.Coins) (t : moulin_mpc.toss.Tosses)
  (z : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 2#usize))
  (o : Option pairs.Pairs) (o1 : Option session.Session)
  (o2 : Option program.Program) (v1 : alloc.vec.Vec Std.U8) (i2 : Std.Usize)
  (l2 : pool.Listed) (o3 : Option (Array Std.U8 64#usize))
  (o4 : Option program.Record) (v2 : alloc.vec.Vec sign.Block)
  (v3 : alloc.vec.Vec Bool) (o5 : Option sign.Waiting)
  (g : glaze_joined.keys.Group) (key : glaze_joined.keys.Key) (b1 : Std.Usize)
  (w : sign.Weighed) (proofs : Slice Std.U8) (places : alloc.vec.Vec Std.Usize)
  (replies : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) error.Abort)
  := do
  loop
    (fun iter1 => sign.steps.Pool.respond_loop.body v l p b i a a1 a2 f l1 i1 c
      c1 t z o o1 o2 v1 i2 l2 o3 o4 v2 v3 o5 g key b1 w proofs places replies
      iter1)
    iter

/-- [glaze_lasting::sign::steps::{glaze_lasting::sign::Pool}::respond]:
    Source: 'glaze/lasting/src/sign/steps.rs' -/
def _root_.glaze_lasting.sign.steps.Pool.respond
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (b : Std.Usize) (w : sign.Weighed)
  (proofs : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) error.Abort)
  := do
  let i := alloc.vec.Vec.len self.run.request.set
  let gp ← glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let places ← strings.verified self.run.place i gp.row.core.t
  let i1 := alloc.vec.Vec.len places
  let o ← sign.spans proofs i1
  let r ← core.option.Option.ok_or o error.Abort.Form
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := alloc.vec.Vec.len places
    sign.steps.Pool.respond_loop { start := 0#usize, «end» := i2 }
      self.run.request.set self.run.request.layout self.run.request.plan
      self.run.request.tossed self.run.request.far self.run.request.key
      self.run.request.name self.run.request.store self.run.request.form
      self.run.load self.run.place self.run.channel self.run.coins
      self.run.tosses self.run.later self.run.pairs self.run.session
      self.run.program self.run.pieces self.run.round self.run.listed
      self.run.toss self.run.record self.state self.called self.waiting g key b
      w proofs places val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::waits]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.waits (self : sign.Signer) : Result Bool := do
  match self.pool with
  | none => ok false
  | some p => ok (core.option.Option.is_some p.waiting)

/-- [glaze_lasting::sign::marked]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.marked
  (admits : core.result.Result Unit error.Abort) : Result Bool := do
  match admits with
  | core.result.Result.Ok _ => ok false
  | core.result.Result.Err a =>
    match a with
    | error.Abort.Engine _ => ok false
    | error.Abort.Task => ok false
    | error.Abort.Form => ok false
    | error.Abort.State => ok false
    | error.Abort.Bytes => ok false
    | error.Abort.Tag => ok false
    | error.Abort.Opening => ok false
    | error.Abort.Marked => ok true
    | error.Abort.Unwritten => ok false
    | error.Abort.Column => ok false
    | error.Abort.Matrix => ok false
    | error.Abort.OwnProjection => ok false
    | error.Abort.Projection => ok false
    | error.Abort.Early => ok false
    | error.Abort.Square => ok false
    | error.Abort.LaneBound => ok false
    | error.Abort.LaneClass => ok false
    | error.Abort.Transfer => ok false
    | error.Abort.Tie => ok false
    | error.Abort.Proof => ok false
    | error.Abort.Nobody => ok false
    | error.Abort.Faulty => ok false

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::stored]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.stored
  (self : sign.Signer) (loaded : store.Loaded) :
  Result ((core.result.Result Unit error.Abort) × sign.Signer)
  := do
  let (o, admits) ←
    match self.pool with
    | none => ok (none, core.result.Result.Err error.Abort.State)
    | some p =>
      do
      let s := alloc.vec.Vec.deref p.run.request.set
      let admits1 ← store.Loaded.admits loaded p.run.load s
      ok (self.pool, admits1)
  let b ← sign.marked admits
  if b
  then ok (admits, { self with pool := none })
  else ok (admits, { self with pool := o })

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::admitted]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.admitted
  (self : sign.Signer) (loaded : store.Loaded) :
  Result ((core.result.Result Unit error.Abort) × sign.Signer)
  := do
  let (r, self1) ← sign.Signer.stored self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← sign.Signer.waits self1
    let r1 ← error.check error.Abort.State (¬ b)
    ok (r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::first_part::{impl core::ops::function::FnOnce<(glaze_lasting::relation::Fail,), glaze_lasting::error::Abort> for glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::first_part::{closure}}::call_once]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Pool.first_part.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
  (c : sign.tossed.Pool.first_part.closure) (tupled_args : relation.Fail) :
  Result error.Abort
  := do
  ok error.Abort.Nobody

/-- Trait implementation: [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::first_part::{impl core::ops::function::FnOnce<(glaze_lasting::relation::Fail,), glaze_lasting::error::Abort> for glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::first_part::{closure}}]
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.tossed.Pool.first_part.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort
  : core.ops.function.FnOnce sign.tossed.Pool.first_part.closure relation.Fail
  error.Abort := {
  call_once :=
    sign.tossed.Pool.first_part.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
}

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::first_part]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Pool.first_part
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (b : Std.Usize) (t : sign.steps.Taken) :
  Result (core.result.Result (sign.tossed.Held × (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let (r, t1) ← sign.steps.Pool.called self g b t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← sign.steps.Pool.statement self g b val self.run.place val.link
    let r1 ← core.option.Option.ok_or o error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let drawn ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Drawn)
          t1.committed.drawn val.attempt
      let (block, pre, path) ←
        sign.steps.Pool.witness self key b val1 drawn val.attempt
      let s ← lift (Array.to_slice val1.context)
      let gamma ← relation.tossed.coefficients self.run.listed.early s
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.run.listed.caps b
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref gamma
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) t1.seed
      let s3 := alloc.vec.Vec.deref v1
      let part ← relation.tossed.fix val1 block s1 s2 pre drawn.radius s3
      let r2 ←
        core.result.Result.map_err
          sign.tossed.Pool.first_part.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort
          part ()
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s4 ← lift (Array.to_slice val.link)
        let out ← glaze_joined.wire.put_fps s4
        let s5 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) val2.string
            { «end» := strings.SHORT }
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
        let r3 ← sign.steps.Pool.differences self val
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s6 := alloc.vec.Vec.deref val3
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s6
          let s7 ← lift (Array.to_slice val1.context)
          let z ← glaze_joined.tossed.call_secret s7 block.seed
          ok (core.result.Result.Ok
            ({ called := val, part := val2, secret := z, path }, out2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (sign.tossed.Held × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sign.tossed.Held × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.tossed.Held × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sign.tossed.Held × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::fix]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Pool.fix
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let (r, self1) ← sign.steps.Pool.take self g key msg fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (b, taken) := val
    let made ← sign.tossed.Pool.first_part self1 g key b taken
    let self2 ← sign.steps.Pool.wipe self1 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch made
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (held, out) := val1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) self2.state b
      let v := index_mut_back (sign.Block.Fixed held)
      ok (core.result.Result.Ok out, { self2 with state := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r1, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Signer}::fix]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Signer.fix
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let kp ←
      glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self1.key
    let b ← glaze_joined.form.Form.tossed kp.form
    let r1 ← error.check error.Abort.Task b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self1.pool with
      | none => ok (core.result.Result.Err error.Abort.State, self1)
      | some p =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
        let s ← lift (Array.to_slice fresh)
        let (r2, p1) ← sign.tossed.Pool.fix p g self1.key msg s
        ok (r2, { self1 with pool := (some p1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::call]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Pool.call
  (self : sign.Pool) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let r ← sign.steps.Pool.block self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t := alloc.vec.Vec.len self.run.request.set
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
        self.state val
    let b1 : Bool ←
      match b with
      | sign.Block.Fresh => ok false
      | sign.Block.Committed _ => ok false
      | sign.Block.Bound _ _ => ok false
      | sign.Block.Scored _ _ _ => ok false
      | sign.Block.Proved _ => ok false
      | sign.Block.Fixed _ => ok true
      | sign.Block.Tossed _ _ => ok false
      | sign.Block.Weighed _ _ => ok false
      | sign.Block.Spent => ok false
    let r1 ← error.check error.Abort.State b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (b2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) self.state val
      let (b3, b4) := core.mem.replace b2 sign.Block.Spent
      match b3 with
      | sign.Block.Fresh =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Committed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Bound _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Scored _ _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Proved _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Fixed held =>
        let i ← t * glaze_joined.wire.LINK
        let links_end ← glaze_joined.wire.HEAD + i
        let i1 ← glaze_joined.wire.LINK + strings.SHORT
        let i2 ← t * i1
        let «end» ← glaze_joined.wire.HEAD + i2
        let i3 := Slice.len msg
        let v := index_mut_back b4
        let i4 ← sign.steps.Pool.sums_bytes { self with state := v }
        let i5 ← «end» + i4
        let r2 ← error.check error.Abort.Form (i3 = i5)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
              { start := glaze_joined.wire.HEAD, «end» := links_end }
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
              { start := «end» }
          let r3 ←
            sign.steps.Pool.read_sums { self with state := v } held.called s s1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (links, sums) := val1
            let i6 ← strings.SHORT * self.run.place
            let «at» ← links_end + i6
            let i7 ← «at» + strings.SHORT
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
                { start := «at», «end» := i7 }
            let s3 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                held.part.string { «end» := strings.SHORT }
            let b5 ←
              core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 s3
            let r4 ← error.check error.Abort.State b5
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
                  { start := links_end, «end» }
              let strings1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              let s5 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
                  { start := glaze_joined.wire.HEAD, «end» := links_end }
              let s6 := alloc.vec.Vec.deref strings1
              let s7 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
                  { start := «end» }
              let digest ← strings.second_view held.called.first s5 s6 s7
              let i8 ← glaze_joined.tossed.OPENING
              let out := alloc.vec.Vec.with_capacity Std.U8 i8
              let a ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) held.secret
              let s8 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
              let i9 ← strings.SHORT * val
              let i10 ← val + 1#usize
              let i11 ← strings.SHORT * i10
              let s9 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  Std.U8) self.run.listed.halves { start := i9, «end» := i11 }
              let out2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s9
              let s10 := alloc.vec.Vec.deref out2
              ct.open_slice core.marker.CopyU8 s10
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  sign.Block) v val
              let v1 :=
                index_mut_back1 (sign.Block.Tossed held
                  { view := { digest, links }, strings := strings1, sums })
              ok (core.result.Result.Ok out2, { self with state := v1 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                  residual
              ok (r5, { self with state := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r4, { self with state := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r3, { self with state := v })
      | sign.Block.Tossed _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Weighed _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Spent =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Signer}::call]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Signer.call
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1)
    | some p =>
      let (r1, p1) ← sign.tossed.Pool.call p msg
      ok (r1, { self1 with pool := (some p1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::tossed::positions]: loop body 0:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.tossed.positions_loop.body
  (sid : Array Std.U8 64#usize) (b : Std.Usize) (view : Array Std.U8 64#usize)
  (secrets : Slice Std.U8) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 11#usize))) (Option (alloc.vec.Vec (Array Std.Usize 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some l =>
    let i ← Slice.index_usize set l
    let o1 ← relation.tossed.positions sid b view secrets i
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (Array Std.Usize 11#usize)) residual
      ok (done o2)

/-- [glaze_lasting::sign::tossed::positions]: loop 0:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.tossed.positions_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (b : Std.Usize) (view : Array Std.U8 64#usize) (secrets : Slice Std.U8)
  (set : Slice Std.Usize) (out : alloc.vec.Vec (Array Std.Usize 11#usize)) :
  Result (Option (alloc.vec.Vec (Array Std.Usize 11#usize)))
  := do
  loop
    (fun (iter1, out1) => sign.tossed.positions_loop.body sid b view secrets
      set iter1 out1)
    (iter, out)

/-- [glaze_lasting::sign::tossed::positions]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.positions
  (sid : Array Std.U8 64#usize) (b : Std.Usize) (view : Array Std.U8 64#usize)
  (secrets : Slice Std.U8) (set : Slice Std.Usize) :
  Result (Option (alloc.vec.Vec (Array Std.Usize 11#usize)))
  := do
  let i := Slice.len set
  let out := alloc.vec.Vec.with_capacity (Array Std.Usize 11#usize) i
  let i1 := Slice.len set
  sign.tossed.positions_loop { start := 0#usize, «end» := i1 } sid b view
    secrets set out

/-- [glaze_lasting::sign::tossed::opened]: loop body 0:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.tossed.opened_loop.body
  (run : pool.Run) (b : Std.Usize) (replies : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (secrets : alloc.vec.Vec Std.U8)
  (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (secrets, opens))
  | some l =>
    let i ← glaze_joined.tossed.OPENING
    let i1 ← i * l
    let i2 ← l + 1#usize
    let i3 ← glaze_joined.tossed.OPENING
    let i4 ← i3 * i2
    let sent ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) replies { start := i1, «end» := i4 }
    let a ← pool.Run.sid run
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        run.request.set l
    let i6 ← lift (UScalar.cast .U32 b)
    let context ← glaze_joined.toss.context a i5 i6
    let s ← lift (Array.to_slice context)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sent
        { start := 32#usize }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sent
        { «end» := 32#usize }
    let a1 ← glaze_joined.tossed.node s s1 s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := strings.SHORT }
    let s4 := alloc.vec.Vec.deref run.listed.list
    let s5 ← pool.Run.entry_of run s4 l b
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s3 s5
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sent
        { «end» := 32#usize }
    let secrets1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 secrets s6
    ok (cont (iter1, secrets1, opens && b1))

/-- [glaze_lasting::sign::tossed::opened]: loop 0:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.tossed.opened_loop
  (iter : core.ops.range.Range Std.Usize) (run : pool.Run) (b : Std.Usize)
  (replies : Slice Std.U8) (secrets : alloc.vec.Vec Std.U8) (opens : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, secrets1, opens1) => sign.tossed.opened_loop.body run b
      replies iter1 secrets1 opens1)
    (iter, secrets, opens)

/-- [glaze_lasting::sign::tossed::opened]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.opened
  (run : pool.Run) (b : Std.Usize) (t : Std.Usize) (replies : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  let i ← 32#usize * t
  let secrets := alloc.vec.Vec.with_capacity Std.U8 i
  sign.tossed.opened_loop { start := 0#usize, «end» := t } run b replies
    secrets true

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Pool}::open]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Pool.open
  (self : sign.Pool) (loaded : store.Loaded) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × sign.Pool)
  := do
  let r ← sign.steps.Pool.block self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t := alloc.vec.Vec.len self.run.request.set
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
        self.state val
    let b1 : Bool ←
      match b with
      | sign.Block.Fresh => ok false
      | sign.Block.Committed _ => ok false
      | sign.Block.Bound _ _ => ok false
      | sign.Block.Scored _ _ _ => ok false
      | sign.Block.Proved _ => ok false
      | sign.Block.Fixed _ => ok false
      | sign.Block.Tossed _ _ => ok true
      | sign.Block.Weighed _ _ => ok false
      | sign.Block.Spent => ok false
    let r1 ← error.check error.Abort.State b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (b2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) self.state val
      let (b3, b4) := core.mem.replace b2 sign.Block.Spent
      match b3 with
      | sign.Block.Fresh =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Committed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Bound _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Scored _ _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Proved _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Fixed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Tossed held seen =>
        let i := Slice.len msg
        let i1 ← glaze_joined.tossed.OPENING
        let i2 ← t * i1
        let i3 ← glaze_joined.wire.HEAD + i2
        let r2 ← error.check error.Abort.Form (i = i3)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
              { start := glaze_joined.wire.HEAD }
          let (secrets, opens) ← sign.tossed.opened self.run val t s
          let r3 ← error.check error.Abort.Opening opens
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let a ← pool.Run.sid self.run
            let s1 := alloc.vec.Vec.deref secrets
            let s2 := alloc.vec.Vec.deref self.run.request.set
            let o ← sign.tossed.positions a val seen.view.digest s1 s2
            let r4 ← core.option.Option.ok_or o error.Abort.Nobody
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let a1 ← pool.Run.sid self.run
              let s3 := alloc.vec.Vec.deref secrets
              let vw ← strings.tossed_lanes a1 val seen.view.digest s3
              let v := index_mut_back b4
              let s4 := alloc.vec.Vec.deref seen.view.links
              let s5 := alloc.vec.Vec.deref seen.sums
              let (r5, self1) ←
                sign.steps.Pool.weighed { self with state := v } loaded val
                  held.called s4 s5 vw
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let (checking, out) := val2
                let s6 := alloc.vec.Vec.deref held.path
                let out1 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
                let a2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array Std.Usize 11#usize)) val1 self.run.place
                let v1 ← relation.tossed.Fixed.open held.part a2
                let s7 := alloc.vec.Vec.deref v1
                let out2 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s7
                let s8 := alloc.vec.Vec.deref out2
                ct.open_slice core.marker.CopyU8 s8
                let s9 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
                    { start := glaze_joined.wire.HEAD }
                let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
                let (_, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice sign.Block)
                    self1.state val
                let v3 :=
                  index_mut_back1 (sign.Block.Weighed
                    {
                      called := held.called,
                      view := seen.view,
                      tossed :=
                        (some
                          {
                            strings := seen.strings,
                            sent := v2,
                            positions := val1
                          })
                    } checking)
                ok (core.result.Result.Ok out2, { self1 with state := v3 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                    residual
                ok (r6, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                  residual
              let v := index_mut_back b4
              ok (r5, { self with state := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            let v := index_mut_back b4
            ok (r4, { self with state := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          let v := index_mut_back b4
          ok (r3, { self with state := v })
      | sign.Block.Weighed _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
      | sign.Block.Spent =>
        let v := index_mut_back b4
        ok (core.result.Result.Err error.Abort.State, { self with state := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::tossed::{glaze_lasting::sign::Signer}::open]:
    Source: 'glaze/lasting/src/sign/tossed.rs' -/
def _root_.glaze_lasting.sign.tossed.Signer.open
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1)
    | some p =>
      let (r1, p1) ← sign.tossed.Pool.open p loaded msg
      ok (r1, { self1 with pool := (some p1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::DEPTH]
    Source: 'glaze/lasting/src/sign.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.sign.DEPTH : Result Std.Usize := 1#usize <<< 18#i32

/-- Trait implementation: [glaze_lasting::sign::{impl core::ops::drop::Drop for glaze_lasting::sign::Drawn}]
    Source: 'glaze/lasting/src/sign.rs' -/
@[reducible]
def _root_.glaze_lasting.sign.Drawn.Insts.CoreOpsDropDrop : core.ops.drop.Drop sign.Drawn := {
  drop := sign.Drawn.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::new]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.new
  (group : alloc.sync.Arc glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) :
  Result sign.Signer
  := do
  ok { group, key, pool := none, last := none }

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::key]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.impl.key
  (self : sign.Signer) : Result glaze_joined.keys.Key := do
  ok self.key

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::into_key]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.into_key
  (self : sign.Signer) : Result glaze_joined.keys.Key := do
  ok self.key

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::end]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.end (self : sign.Signer) : Result sign.Signer := do
  ok { self with pool := none }

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::start]: loop body 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.sign.Signer.start_loop.body
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec sign.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Block)) (alloc.vec.Vec sign.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some _ =>
    let state1 ← alloc.vec.Vec.push state sign.Block.Fresh
    ok (cont (iter1, state1))

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::start]: loop 0:
    Source: 'glaze/lasting/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_lasting.sign.Signer.start_loop
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec sign.Block) :
  Result (alloc.vec.Vec sign.Block)
  := do
  loop
    (fun (iter1, state1) => sign.Signer.start_loop.body iter1 state1)
    (iter, state)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::start]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.start
  (self : sign.Signer) (loaded : store.Loaded) (request : pool.Request)
  (task : Slice Std.U8) (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let r ← pool.Run.start g self.key loaded request task count fresh
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (run, message) := val
    let state := alloc.vec.Vec.with_capacity sign.Block request.layout.blocks
    let state1 ←
      sign.Signer.start_loop
        { start := 0#usize, «end» := request.layout.blocks } state
    let called ←
      alloc.vec.from_elem core.clone.CloneBool false request.layout.groups
    ok (core.result.Result.Ok message,
      {
        self
          with
          pool := (some { run, state := state1, called, waiting := none })
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::or_end]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.or_end
  {T : Type} (self : sign.Signer) (step : core.result.Result T error.Abort) :
  Result ((core.result.Result T error.Abort) × sign.Signer)
  := do
  let b ← core.result.Result.is_err step
  if b
  then ok (step, { self with pool := none })
  else ok (step, self)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Pool}::round]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Pool.round
  (self : sign.Pool) (key : glaze_joined.keys.Key) (loaded : store.Loaded)
  (last : Option (Array Std.U8 64#usize)) (reply : Slice Std.U8) :
  Result ((core.result.Result (sign.Step × (Array Std.U8 64#usize))
    error.Abort) × sign.Pool × store.Loaded)
  := do
  let (r, r1, loaded1) ← pool.Run.take self.run key loaded last reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o, step) ←
      match val with
      | pool.Next.Send message => ok (self.waiting, sign.Step.Send message)
      | pool.Next.Write write =>
        ok (some sign.Waiting.Multiply, sign.Step.Write write)
      | pool.Next.Ready => ok (self.waiting, sign.Step.Ready)
    let a ← pool.Run.sid r1
    ok (core.result.Result.Ok (step, a), { self with run := r1, waiting := o },
      loaded1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.Step × (Array Std.U8 64#usize)) (core.convert.FromSame
        error.Abort) residual
    ok (r2, { self with run := r1 }, loaded1)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::round]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.round
  (self : sign.Signer) (loaded : store.Loaded) (reply : Slice Std.U8) :
  Result ((core.result.Result sign.Step error.Abort) × sign.Signer ×
    store.Loaded)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1, loaded)
    | some p =>
      let b := core.option.Option.is_none p.run.record
      if b
      then
        let (next, p1, loaded1) ←
          sign.Pool.round p self1.key loaded self1.last reply
        let (r1, self2) ←
          sign.Signer.or_end { self1 with pool := (some p1) } next
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (step, sid) := val
          ok (core.result.Result.Ok step, { self2 with last := (some sid) },
            loaded1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              sign.Step (core.convert.FromSame error.Abort) residual
          ok (r2, self2, loaded1)
      else ok (core.result.Result.Err error.Abort.State, self1, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        sign.Step (core.convert.FromSame error.Abort) residual
    ok (r1, self1, loaded)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Pool}::resume]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Pool.resume
  (self : sign.Pool) (g : glaze_joined.keys.Group)
  (key : glaze_joined.keys.Key) (loaded : store.Loaded) :
  Result (((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × Bool) ×
    sign.Pool)
  := do
  let (o, o1) := core.option.Option.take self.waiting
  match o with
  | none =>
    ok ((core.result.Result.Err error.Abort.State, false),
      { self with waiting := o1 })
  | some w =>
    match w with
    | sign.Waiting.Multiply =>
      let (sent, r) ← pool.Run.multiply self.run loaded
      let ends ← core.result.Result.is_err sent
      ok ((sent, ends), { self with run := r, waiting := o1 })
    | sign.Waiting.Answer b weighed tested proofs =>
      let (o2, accepted) ←
        match self.run.session with
        | none => ok (none, core.result.Result.Err error.Abort.State)
        | some session1 =>
          do
          let accepted1 ← check.Session.accept session1 loaded tested
          ok (self.run.session, accepted1)
      match accepted with
      | core.result.Result.Ok _ =>
        let s := alloc.vec.Vec.deref proofs
        let r ←
          sign.steps.Pool.respond
            { self with run := { self.run with session := o2 }, waiting := o1 }
            g key b weighed s
        ok ((r, false),
          { self with run := { self.run with session := o2 }, waiting := o1 })
      | core.result.Result.Err why =>
        ok ((core.result.Result.Err why, true),
          { self with run := { self.run with session := o2 }, waiting := o1 })

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::resume]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.resume
  (self : sign.Signer) (loaded : store.Loaded) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let own ← sign.Signer.waits self
  let (stored, self1) ← sign.Signer.stored self loaded
  if own
  then
    let b ← sign.marked stored
    if b
    then ok (core.result.Result.Err error.Abort.Column, self1)
    else
      let cf ← core.result.Result.Insts.CoreOpsTry.branch stored
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let ((sent, ends), o) ←
          match self1.pool with
          | none =>
            ok ((core.result.Result.Err error.Abort.State, false), none)
          | some p =>
            do
            let g ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
            let (p1, p2) ← sign.Pool.resume p g self1.key loaded
            ok (p1, some p2)
        if ends
        then ok (sent, { self1 with pool := none })
        else ok (sent, { self1 with pool := o })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let sent ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (sent, self1)
  else
    let cf ← core.result.Result.Insts.CoreOpsTry.branch stored
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let ((sent, ends), o) ←
        match self1.pool with
        | none => ok ((core.result.Result.Err error.Abort.State, false), none)
        | some p =>
          do
          let g ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
          let (p1, p2) ← sign.Pool.resume p g self1.key loaded
          ok (p1, some p2)
      if ends
      then ok (sent, { self1 with pool := none })
      else ok (sent, { self1 with pool := o })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let sent ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (sent, self1)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::retire]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.retire
  (self : sign.Signer) (block : Std.Usize) :
  Result ((core.result.Result Unit error.Abort) × sign.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some p =>
    let i := alloc.vec.Vec.len p.state
    if block < i
    then
      let b := core.option.Option.is_some p.run.toss
      if b
      then
        let b1 := core.option.Option.is_none p.waiting
        if b1
        then
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) p.state block
          let v := index_mut_back sign.Block.Spent
          let p1 ← sign.steps.Pool.wipe { p with state := v } block
          ok (core.result.Result.Ok (), { self with pool := (some p1) })
        else ok (core.result.Result.Err error.Abort.State, self)
      else ok (core.result.Result.Err error.Abort.State, self)
    else ok (core.result.Result.Err error.Abort.State, self)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::commit]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.commit
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1)
    | some p =>
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
      let s ← lift (Array.to_slice fresh)
      let (r1, p1) ← sign.steps.Pool.commit p g self1.key msg s
      ok (r1, { self1 with pool := (some p1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::names]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.names
  (key : glaze_joined.keys.Key) (group : Array Std.U8 64#usize)
  (set : Slice Std.Usize) :
  Result Bool
  := do
  let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 group kp.group
  if b
  then
    let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.Usize)
        kp1.set ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize set s
  else ok false

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::reveal]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.reveal
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8)
  (approved : glaze_joined.sign.Approval) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← sign.names self1.key approved.key approved.set
    let r1 ← error.check error.Abort.Task b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self1.pool with
      | none => ok (core.result.Result.Err error.Abort.State, self1)
      | some p =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
        let (r2, p1) ← sign.steps.Pool.reveal p g msg approved.message
        ok (r2, { self1 with pool := (some p1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::score]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.score
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1)
    | some p =>
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
      let s ← lift (Array.to_slice fresh)
      let (r1, p1) ← sign.steps.Pool.score p g self1.key msg s
      ok (r1, { self1 with pool := (some p1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::prove]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.prove
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let kp ←
      glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self1.key
    let b ← glaze_joined.form.Form.tossed kp.form
    let r1 ← error.check error.Abort.Task (¬ b)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self1.pool with
      | none => ok (core.result.Result.Err error.Abort.State, self1)
      | some p =>
        let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.group
        let s ← lift (Array.to_slice fresh)
        let (r2, p1) ← sign.steps.Pool.prove p g self1.key msg s
        ok (r2, { self1 with pool := (some p1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::weigh]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.weigh
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) ×
    sign.Signer)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1)
    | some p =>
      let (r1, p1) ← sign.steps.Pool.weigh p loaded msg
      ok (r1, { self1 with pool := (some p1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting::sign::{glaze_lasting::sign::Pool}::answering]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Pool.answering
  (self : sign.Pool) (msg : Slice Std.U8) :
  Result (core.result.Result Std.Usize error.Abort)
  := do
  let r ← sign.steps.Pool.block self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
        self.state val
    let b1 : Bool ←
      match b with
      | sign.Block.Fresh => ok false
      | sign.Block.Committed _ => ok false
      | sign.Block.Bound _ _ => ok false
      | sign.Block.Scored _ _ _ => ok false
      | sign.Block.Proved _ => ok false
      | sign.Block.Fixed _ => ok false
      | sign.Block.Tossed _ _ => ok false
      | sign.Block.Weighed _ _ => ok true
      | sign.Block.Spent => ok false
    let r1 ← error.check error.Abort.State b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::sign::{glaze_lasting::sign::Signer}::answer]:
    Source: 'glaze/lasting/src/sign.rs' -/
def _root_.glaze_lasting.sign.Signer.answer
  (self : sign.Signer) (loaded : store.Loaded) (msg : Slice Std.U8) :
  Result ((core.result.Result store.Write error.Abort) × sign.Signer ×
    store.Loaded)
  := do
  let (r, self1) ← sign.Signer.admitted self loaded
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.pool with
    | none => ok (core.result.Result.Err error.Abort.State, self1, loaded)
    | some p =>
      let r1 ← sign.Pool.answering p msg
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (tested, p1, loaded1) ← sign.steps.Pool.test p loaded val msg
        let (r2, self2) ←
          sign.Signer.or_end { self1 with pool := (some p1) } tested
        ok (r2, self2, loaded1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Write (core.convert.FromSame error.Abort) residual
        ok (r2, self1, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Write (core.convert.FromSame error.Abort) residual
    ok (r1, self1, loaded)

end glaze_lasting
