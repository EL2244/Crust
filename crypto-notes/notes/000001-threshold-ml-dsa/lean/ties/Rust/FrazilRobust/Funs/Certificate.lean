-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Holder
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Story
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::certificate::sketch_of]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.sketch_of
  (group : frazil.key.Group) (p : (story.Story × story.Quarrel))
  (p1 : ((Std.Usize × Std.Usize) × Std.Usize))
  (opened : seed_engine.firm.sketch.Opened) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (story1, q) := p
  let (ends, ring) := p1
  let bunches ← story.Story.bunches story1 group q.height
  let (i, i1) := ends
  let i2 ← 1#u32 <<< i
  let i3 ← 1#u32 <<< i1
  let i4 ← lift (i2 ||| i3)
  let a ← seed_engine.firm.crew.layer group.kid i4 opened.key
  let s := alloc.vec.Vec.deref bunches
  let pads ← story.Open.pads a group.kid s i i1
  let s1 := alloc.vec.Vec.deref bunches
  let a1 ← story.counts s1
  let o ← story.Quarrel.weights q a1
  let (k, p2) ← story.Open.under pads o
  if ring = 0#usize
  then
    let s2 ← seed_engine.store.Data.k opened.mask
    let k1 ← Slice.index_usize s2 0#usize
    let k2 ← seed_engine.k.K.plus k k1
    seed_engine.k.K.encode k2 (alloc.vec.Vec.new Std.U8)
  else
    let s2 ← seed_engine.store.Data.large opened.mask
    let s3 ← Slice.index_usize s2 0#usize
    let s4 ← seed_engine.large.Six.minus p2 s3
    seed_engine.large.Six.encode s4 (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::certificate::put_step]: loop body 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.certificate.put_step_loop.body
  (picks : Slice frazil.view.Picked) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize picks i
    let out1 ← frazil.view.challenge p.pick out
    ok (cont (iter1, out1))

/-- [frazil_robust::certificate::put_step]: loop 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop]
def _root_.frazil_robust.certificate.put_step_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (picks : Slice frazil.view.Picked) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => certificate.put_step_loop.body picks iter1 out1)
    (iter, out)

/-- [frazil_robust::certificate::put_step]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.put_step
  (p : (story.Story × (Slice frazil.view.Picked))) (s : Std.Usize)
  (p1 : (Std.Usize × Std.Usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (story1, picks) := p
  let (masked, released) := p1
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step)
      story1.steps s
  let i ← lift (UScalar.cast .U8 step.masked)
  let out1 ← alloc.vec.Vec.push out i
  let i1 ← masked + step.masked
  let out2 ←
    certificate.put_step_loop { start := masked, «end» := i1 } out1 picks
  let out3 ←
    if s = 0#usize
    then
      let s1 := alloc.vec.Vec.deref story1.shown
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    else ok out2
  let i2 ← released + step.released
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
      story1.numbers { start := released, «end» := i2 }
  seed_engine.wire.put_wide out3 s1 49#usize

/-- [frazil_robust::certificate::preface]: loop body 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.certificate.preface_loop0.body
  (positions : Slice ((Array Std.U8 64#usize) × frazil.view.Name))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, _) ← Slice.index_usize positions i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let (_, n) ← Slice.index_usize positions i
    let out2 ← frazil.view.Name.put n 64#usize out1
    ok (cont (iter1, out2))

/-- [frazil_robust::certificate::preface]: loop 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop]
def _root_.frazil_robust.certificate.preface_loop0
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice ((Array Std.U8 64#usize) × frazil.view.Name))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => certificate.preface_loop0.body positions iter1 out1)
    (iter, out)

/-- [frazil_robust::certificate::preface]: loop body 1:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.certificate.preface_loop1.body
  (i : Std.U32) (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (picks : Slice frazil.view.Picked) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (masked : Std.Usize) (released : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let out1 ←
      certificate.put_step
        ({
           signers := i,
           sources := v,
           coin := p,
           positions := v1,
           first := a,
           shown := v2,
           steps := v3,
           hashes := v4,
           numbers := v5
         }, picks) s (masked, released) out
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v3
        s
    let masked1 ← masked + s1.masked
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v3
        s
    let released1 ← released + s2.released
    ok (cont (iter1, out1, masked1, released1))

/-- [frazil_robust::certificate::preface]: loop 1:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop]
def _root_.frazil_robust.certificate.preface_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (picks : Slice frazil.view.Picked) (out : alloc.vec.Vec Std.U8)
  (masked : Std.Usize) (released : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, masked1, released1) => certificate.preface_loop1.body i
      v p v1 a v2 v3 v4 v5 picks iter1 out1 masked1 released1)
    (iter, out, masked, released)

/-- [frazil_robust::certificate::preface]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.preface
  (p : (story.Story × (Slice frazil.view.Picked)))
  (t : ((Array Std.U8 64#usize) × frazil.view.Name × (Slice ((Array Std.U8
  64#usize) × frazil.view.Name)))) (q : story.Quarrel) (ring : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (story1, picks) := p
  let (mu, coin, positions) := t
  let i ← lift (UScalar.cast .U8 ring)
  let i1 ← lift (UScalar.cast .U8 q.height)
  let s ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let out ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let s1 ← lift (Array.to_slice q.dl)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let a ← lift (core.num.U32.to_le_bytes story1.signers)
  let s2 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let s3 ← lift (Array.to_slice mu)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let out4 ← frazil.view.Name.put coin 64#usize out3
  let i2 := Slice.len positions
  let i3 ← lift (UScalar.cast .U8 i2)
  let out5 ← alloc.vec.Vec.push out4 i3
  let i4 := Slice.len positions
  let out6 ←
    certificate.preface_loop0 { start := 0#usize, «end» := i4 } positions out5
  let i5 := alloc.vec.Vec.len story1.steps
  certificate.preface_loop1 { start := 0#usize, «end» := i5 } story1.signers
    story1.sources story1.coin story1.positions story1.first story1.shown
    story1.steps story1.hashes story1.numbers picks out6 0#usize 0#usize

/-- [frazil_robust::certificate::position]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.position
  (b : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × frazil.view.Name)
  := do
  let d := Array.repeat 64#usize 0#u8
  let batch1 := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut d)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := 64#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut batch1)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := 64#usize, «end» := 128#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let d1 := to_slice_mut_back s2
  let batch2 := to_slice_mut_back1 s5
  let i ← Slice.index_usize b 128#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize b 129#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 256#usize * i3
  let i5 ← i1 + i4
  ok (d1, { batch := batch2, index := i5 })

/-- [frazil_robust::certificate::positions]: loop body 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.certificate.positions_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × frazil.view.Name))) (alloc.vec.Vec ((Array
    Std.U8 64#usize) × frazil.view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 130#usize * i
    let i2 ← i + 1#usize
    let i3 ← 130#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let p ← certificate.position s
    let out1 ← alloc.vec.Vec.push out p
    ok (cont (iter1, out1))

/-- [frazil_robust::certificate::positions]: loop 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop]
def _root_.frazil_robust.certificate.positions_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  := do
  loop
    (fun (iter1, out1) => certificate.positions_loop.body b iter1 out1)
    (iter, out)

/-- [frazil_robust::certificate::positions]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.positions
  (b : Slice Std.U8) :
  Result (alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  := do
  let i := Slice.len b
  let i1 ← i / 130#usize
  certificate.positions_loop { start := 0#usize, «end» := i1 } b
    (alloc.vec.Vec.new ((Array Std.U8 64#usize) × frazil.view.Name))

/-- [frazil_robust::certificate::take_step]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.take_step
  (story1 : story.Story) (b : Slice Std.U8) (r : letter.Reader)
  (waits : Std.Usize) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × story.Story ×
    letter.Reader)
  := do
  let (r1, r2) ← letter.Reader.number r b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← 52#usize * val
    let (r3, r4) ← letter.Reader.take r2 b i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b1 ← alloc.vec.Vec.is_empty Global story1.steps
      let len ←
        if b1
        then ok 64#usize
        else seed_engine.wire.bytes waits 49#usize
      let a ← story.Story.d story1
      let (r5, r6) ← letter.Reader.take r4 b len
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let d ← frazil.view.step a val val1 val2
        let v ←
          alloc.vec.Vec.push story1.steps
            ({ d, masked := val, released := waits } : story.Step)
        ok (core.result.Result.Ok val, { story1 with steps := v }, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame seed_engine.Abort) residual
        ok (r7, story1, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame seed_engine.Abort) residual
      ok (r5, story1, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r3, story1, r2)

/-- [frazil_robust::certificate::take_steps]: loop body 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.certificate.take_steps_loop.body
  (b : Slice Std.U8) (story1 : story.Story) (r : letter.Reader)
  (waits : Std.Usize) (good : Bool) :
  Result (ControlFlow (story.Story × letter.Reader × Std.Usize × Bool) (Bool ×
    story.Story × letter.Reader))
  := do
  if good
  then
    let i := Slice.len b
    if r < i
    then
      let i1 := alloc.vec.Vec.len story1.steps
      let i2 ← 2#usize * frazil.profile.MOST_POSITIONS
      if i1 <= i2
      then
        let (r1, story2, r2) ← certificate.take_step story1 b r waits
        match r1 with
        | core.result.Result.Ok masked => ok (cont (story2, r2, masked, true))
        | core.result.Result.Err _ => ok (cont (story2, r2, waits, false))
      else ok (done (true, story1, r))
    else ok (done (true, story1, r))
  else ok (done (false, story1, r))

/-- [frazil_robust::certificate::take_steps]: loop 0:
    Source: 'frazil-robust/src/certificate.rs' -/
@[rust_loop]
def _root_.frazil_robust.certificate.take_steps_loop
  (story1 : story.Story) (b : Slice Std.U8) (r : letter.Reader)
  (waits : Std.Usize) (good : Bool) :
  Result (Bool × story.Story × letter.Reader)
  := do
  loop
    (fun (story2, r1, waits1, good1) => certificate.take_steps_loop.body b
      story2 r1 waits1 good1)
    (story1, r, waits, good)

/-- [frazil_robust::certificate::take_steps]:
    Source: 'frazil-robust/src/certificate.rs' -/
@[reducible]
def _root_.frazil_robust.certificate.take_steps
  (story1 : story.Story) (b : Slice Std.U8) (r : letter.Reader) :
  Result (Bool × story.Story × letter.Reader)
  := do
  certificate.take_steps_loop story1 b r 0#usize true

/-- [frazil_robust::certificate::prefaced]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.prefaced
  (group : frazil.key.Group) (b : Slice Std.U8) :
  Result (core.result.Result (story.Story × Std.Usize × Std.Usize × (Array
    Std.U8 64#usize)) seed_engine.Abort)
  := do
  let story1 ← story.Story.new 0#u32
  let (r, r1) ← letter.Reader.number 0#usize b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← letter.Reader.number r1 b 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.digest r3 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r6, r7) ← letter.Reader.number r5 b 4#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let signers ← lift (UScalar.cast .U32 val3)
          let (r8, r9) ← letter.Reader.digest r7 b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (r10, r11) ← letter.Reader.digest r9 b
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (r12, r13) ← letter.Reader.number r11 b 2#usize
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let (r14, r15) ← letter.Reader.number r13 b 1#usize
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let i ← 130#usize * val7
                  let (r16, r17) ← letter.Reader.take r15 b i
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r16
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let positions ← certificate.positions val8
                    let s := alloc.vec.Vec.deref positions
                    let a ←
                      frazil.view.list group signers val4
                        { batch := val5, index := val6 } s
                    let (b1, story2, r18) ←
                      certificate.take_steps { story1 with first := a } b r17
                    if b1
                    then
                      let r19 ← letter.Reader.end r18 b
                      let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r19
                      match cf9 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        if val > 1#usize
                        then
                          ok (core.result.Result.Err
                            seed_engine.Abort.Malformed)
                        else
                          ok (core.result.Result.Ok (story2, val, val1, val2))
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (story.Story × Std.Usize × Std.Usize × (Array Std.U8
                          64#usize)) (core.convert.FromSame seed_engine.Abort)
                          residual
                    else
                      ok (core.result.Result.Err seed_engine.Abort.Malformed)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (story.Story × Std.Usize × Std.Usize × (Array Std.U8
                      64#usize)) (core.convert.FromSame seed_engine.Abort)
                      residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (story.Story × Std.Usize × Std.Usize × (Array Std.U8
                    64#usize)) (core.convert.FromSame seed_engine.Abort)
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (story.Story × Std.Usize × Std.Usize × (Array Std.U8
                  64#usize)) (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (story.Story × Std.Usize × Std.Usize × (Array Std.U8 64#usize))
                (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (story.Story × Std.Usize × Std.Usize × (Array Std.U8 64#usize))
              (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (story.Story × Std.Usize × Std.Usize × (Array Std.U8 64#usize))
            (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (story.Story × Std.Usize × Std.Usize × (Array Std.U8 64#usize))
          (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (story.Story × Std.Usize × Std.Usize × (Array Std.U8 64#usize))
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (story.Story × Std.Usize × Std.Usize × (Array Std.U8 64#usize))
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::certificate::on_pair]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.on_pair
  (group : frazil.key.Group) (terms : seed_engine.keys.Terms)
  (roster : seed_engine.firm.claims.Roster) (b : Slice Std.U8) :
  Result (core.result.Result Std.U32 seed_engine.Abort)
  := do
  let r ← letter.split b 2#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) val 0#usize
    let s := alloc.vec.Vec.deref v
    let r1 ← certificate.prefaced group s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (story1, ring, height, dl) := val1
      let r2 ← Array.index_usize story.RINGS ring
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) val 1#usize
      let s1 := alloc.vec.Vec.deref v1
      let r3 ← seed_engine.firm.sketch.judge terms roster r2 s1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (pair, on, claim, opened) := val2
        let a ← story.Story.d story1
        let ends ← seed_engine.program.members pair
        let v2 ← story.Story.bunches story1 group height
        let s2 := alloc.vec.Vec.deref v2
        let a1 ← story.counts s2
        let count ← Array.index_usize a1 ring
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            ends 0#usize
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            ends 1#usize
        let a2 ←
          story.Quarrel.digest { d := a, height, dl } group.kid (i, i1) ring
            count
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a2 on
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Test)
        else
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) ends 0#usize
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) ends 1#usize
          let v3 ←
            certificate.sketch_of group (story1, { d := a, height, dl }) ((i2,
              i3), ring) opened
          let wrong ←
            alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v3
              claim.values
          let i4 ← lift (UScalar.cast_fromBool .U32 wrong)
          let i5 ← i4 <<< claim.by
          let named ← lift (opened.off ||| i5)
          if named = 0#u32
          then ok (core.result.Result.Err seed_engine.Abort.Test)
          else ok (core.result.Result.Ok named)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U32 (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U32 (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::certificate::judged]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.judged
  (group : frazil.key.Group) (terms : seed_engine.keys.Terms)
  (roster : seed_engine.firm.claims.Roster) (b : Slice Std.U8) :
  Result (core.result.Result Std.U32 seed_engine.Abort)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then seed_engine.firm.certificate.judge terms group.setup roster b
  else
    let i ← Slice.index_usize b 0#usize
    if i = 2#u8
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 1#usize }
      certificate.on_pair group terms roster s
    else seed_engine.firm.certificate.judge terms group.setup roster b

/-- [frazil_robust::certificate::judge]:
    Source: 'frazil-robust/src/certificate.rs' -/
def _root_.frazil_robust.certificate.judge
  (group : frazil.key.Group) (terms : seed_engine.keys.Terms)
  (claims : holder.Holders) (b : Slice Std.U8) :
  Result (core.result.Result Std.U32 seed_engine.Abort)
  := do
  let r ← holder.roster group terms claims
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    certificate.judged group terms val b
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U32 (core.convert.FromSame seed_engine.Abort) residual

end frazil_robust
