-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesRounds.Types
import Rust.GlazeSamplesRounds.Funs.Setup
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::coordinator::add_values]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.add_values_loop.body
  (values : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let f ← Slice.index_usize sums x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) values x
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let s ← Slice.update sums x f2
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::setup::coordinator::add_values]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.add_values_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice moulin_core.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, sums1) => setup.coordinator.add_values_loop.body values iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_samples::setup::coordinator::add_values]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.add_values
  (sums : Slice moulin_core.field.Fp) (bytes : Slice Std.U8) :
  Result (Slice moulin_core.field.Fp)
  := do
  let values ←
    moulin_core.pack.read_into
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar bytes
      (alloc.vec.Vec.new moulin_core.field.Fp)
  let i := Slice.len sums
  setup.coordinator.add_values_loop { start := 0#usize, «end» := i } sums
    values

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::open]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.open_loop.body
  (f : params.Form) (i : Std.Usize) (n : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq))) ((alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some h =>
    if i1 = setup.shape.LIFT
    then
      let i2 ←
        setup.shape.Shape.handed { form := f, threshold := i, parties := n } h
      let v2 ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i2
      let v3 ← alloc.vec.Vec.push v v2
      if i1 = setup.shape.DEAL
      then
        let i3 ←
          setup.shape.Shape.sums { form := f, threshold := i, parties := n }
        let v4 ←
          alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
            glaze_lasting.zq.Zq.ZERO i3
        let v5 ← alloc.vec.Vec.push v1 v4
        ok (cont (iter1, v3, v5))
      else
        let v4 ←
          alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
            glaze_lasting.zq.Zq.ZERO 0#usize
        let v5 ← alloc.vec.Vec.push v1 v4
        ok (cont (iter1, v3, v5))
    else
      let v2 ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO 0#usize
      let v3 ← alloc.vec.Vec.push v v2
      if i1 = setup.shape.DEAL
      then
        let i2 ←
          setup.shape.Shape.sums { form := f, threshold := i, parties := n }
        let v4 ←
          alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
            glaze_lasting.zq.Zq.ZERO i2
        let v5 ← alloc.vec.Vec.push v1 v4
        ok (cont (iter1, v3, v5))
      else
        let v4 ←
          alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
            glaze_lasting.zq.Zq.ZERO 0#usize
        let v5 ← alloc.vec.Vec.push v1 v4
        ok (cont (iter1, v3, v5))

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::open]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.open_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (n : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, v2, v3) => setup.coordinator.Coordinator.open_loop.body f i n
      i1 iter1 v2 v3)
    (iter, v, v1)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::open]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.open
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) :
  Result (setup.coordinator.Coordinator E)
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let v ←
    setup.shape.Shape.fields moulin_mpcengineEngineInst self.shape self.round l
  let p ←
    moulin_mpc.parties.Parties.Insts.CoreCloneClone.clone self.channel.parties
  let g ← moulin_mpc.gather.Gather.new v p
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) self.shape.parties
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec core.clone.CloneU8)) v1 self.shape.parties
  let (v3, v4) ←
    setup.coordinator.Coordinator.open_loop
      { start := 0#usize, «end» := self.shape.parties } self.shape.form
      self.shape.threshold self.shape.parties self.round (alloc.vec.Vec.new
      (alloc.vec.Vec moulin_core.field.Fp)) (alloc.vec.Vec.new (alloc.vec.Vec
      glaze_lasting.zq.Zq))
  ok { self with gather := (some g), small := v3, large := v4, links := v2 }

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::new]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (request : setup.Request) :
  Result ((setup.coordinator.Coordinator E) × (alloc.vec.Vec Std.U8))
  := do
  let task ← setup.Request.task request
  let shape ← setup.shape.Shape.Insts.CoreCloneClone.clone request.shape
  let bytes ← moulin_mpc.task.Task.write task
  let l ← setup.shape.Shape.layout shape
  let prep ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
  let a ← setup.Request.seed request
  let channel ← moulin_mpc.channel.Channel.coordinator task 0#usize (some a)
  let out ←
    setup.coordinator.Coordinator.open moulin_mpcengineEngineInst
      {
        shape,
        round := 0#usize,
        channel,
        prep,
        gather := none,
        small := (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp)),
        large := (alloc.vec.Vec.new (alloc.vec.Vec glaze_lasting.zq.Zq)),
        links := (alloc.vec.Vec.new (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      }
  ok (out, bytes)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::part]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.part
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (i : Std.Usize) (h : Std.Usize)
  (dealt : Std.Usize) :
  Result Std.Usize
  := do
  if self.round = setup.shape.DEAL
  then
    let b ← setup.shape.Shape.near self.shape i h
    if b
    then ok 0#usize
    else glaze_lasting.zq.bytes dealt
  else setup.summed self.shape self.round h

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::starts]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.starts_loop.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (f : params.Form) (i : Std.Usize)
  (n : Std.Usize) (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (p : moulin_mpc.prep.Prep E) (o : Option moulin_mpc.gather.Gather)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (party : Std.Usize) (message : Slice Std.U8) (dealt : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (starts : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (core.result.Result (alloc.vec.Vec Std.Usize)
    glaze_lasting.error.Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    let starts1 ← alloc.vec.Vec.push starts «at»
    ok (done (core.result.Result.Ok starts1))
  | some k =>
    let i2 ← self.shape.parties - 1#usize
    let i3 ← k % i2
    let h ← setup.tie.partner party i3
    let starts1 ← alloc.vec.Vec.push starts «at»
    let i4 ← self.shape.parties - 1#usize
    if k < i4
    then
      let i5 ←
        setup.coordinator.Coordinator.part moulin_mpcengineEngineInst
          {
            shape := { form := f, threshold := i, parties := n },
            round := i1,
            channel := c,
            prep := p,
            gather := o,
            small := v,
            large := v1,
            links := v2
          } party h dealt
      let at1 ← «at» + i5
      ok (cont (iter1, starts1, at1))
    else
      let o2 ←
        setup.shape.Shape.span { form := f, threshold := i, parties := n } i1
          party h message «at»
      let r ← core.option.Option.ok_or o2 glaze_lasting.error.Abort.Form
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (_, at1) := val
        ok (cont (iter1, starts1, at1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.Usize) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (done r1)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::starts]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.starts_loop
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E)
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (n : Std.Usize) (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (p : moulin_mpc.prep.Prep E) (o : Option moulin_mpc.gather.Gather)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (party : Std.Usize) (message : Slice Std.U8) (dealt : Std.Usize)
  (starts : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize)
    glaze_lasting.error.Abort)
  := do
  loop
    (fun (iter1, starts1, at1) =>
      setup.coordinator.Coordinator.starts_loop.body moulin_mpcengineEngineInst
      self f i n i1 c p o v v1 v2 party message dealt iter1 starts1 at1)
    (iter, starts, «at»)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::starts]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.starts
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (party : Std.Usize)
  (message : Slice Std.U8) (cut : Std.Usize) (dealt : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize)
    glaze_lasting.error.Abort)
  := do
  let i ← 2#usize * self.shape.parties
  let starts := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 ← self.shape.parties - 1#usize
  let i2 ← 2#usize * i1
  setup.coordinator.Coordinator.starts_loop moulin_mpcengineEngineInst self
    { start := 0#usize, «end» := i2 } self.shape.form self.shape.threshold
    self.shape.parties self.round self.channel self.prep self.gather 
    self.small self.large self.links party message dealt starts cut

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::read]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.read
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (h : Std.Usize)
  (bytes : Slice Std.U8) (dealt : Std.Usize) :
  Result ((alloc.vec.Vec glaze_lasting.zq.Zq) × Bool)
  := do
  if self.round = setup.shape.LIFT
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        moulin_core.field.Fp)) self.small h
    let i := alloc.vec.Vec.len v
    let v1 ← moulin_core.pack.Vector.values i
    let s ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
    let b ← moulin_core.pack.fits s bytes
    ok (alloc.vec.Vec.new glaze_lasting.zq.Zq, b)
  else
    let b ← core.slice.Slice.is_empty bytes
    let dealt1 ← if b
                 then ok 0#usize
                 else ok dealt
    let o ← glaze_lasting.zq.unpack bytes dealt1
    match o with
    | none => ok (alloc.vec.Vec.new glaze_lasting.zq.Zq, false)
    | some values => ok (values, true)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::add]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.add
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (h : Std.Usize)
  (bytes : Slice Std.U8) (dealt : Slice Std.U32)
  (values : Slice glaze_lasting.zq.Zq) :
  Result (setup.coordinator.Coordinator E)
  := do
  if self.round = setup.shape.LIFT
  then
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) self.small h
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← setup.coordinator.add_values s bytes
    let v1 := deref_mut_back s1
    let v2 := index_mut_back v1
    ok { self with small := v2 }
  else
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_lasting.zq.Zq)) self.large h
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← setup.share.add_at s dealt values
    let v1 := deref_mut_back s1
    let v2 := index_mut_back v1
    ok { self with large := v2 }

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::take]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.take_loop0.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (f : params.Form) (i : Std.Usize) (n : Std.Usize) (round : Std.Usize)
  (p : moulin_mpc.parties.Parties) (i1 : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (p1 : moulin_mpc.prep.Prep E)
  (o3 : Option moulin_mpc.gather.Gather)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (party : Std.Usize) (message : Slice Std.U8) (dealt : alloc.vec.Vec Std.U32)
  (starts : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (large : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × Bool))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (large, fit))
  | some k =>
    let i3 ← setup.tie.partner party k
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts k
    let i5 ← k + 1#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i5
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i4, «end» := i6 }
    let i7 := alloc.vec.Vec.len dealt
    let (values, holds) ←
      setup.coordinator.Coordinator.read moulin_mpcengineEngineInst
        {
          shape := { form := f, threshold := i, parties := n },
          round,
          channel :=
            {
              parties := p,
              place := i1,
              is_party := b,
              sid := a,
              digest := a1,
              crs_seed := o,
              keys := s,
              next := i2,
              task := o1,
              waiting := o2,
              own := v
            },
          prep := p1,
          gather := o3,
          small := v1,
          large := v2,
          links := v3
        } i3 s1 i7
    let large1 ← alloc.vec.Vec.push large values
    ok (cont (iter1, large1, fit && holds))

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::take]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.take_loop0
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (n : Std.Usize) (round : Std.Usize) (p : moulin_mpc.parties.Parties)
  (i1 : Std.Usize) (b : Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option moulin_mpc.task.Task)
  (o2 : Option (alloc.vec.Vec moulin_mpc.wire.Field))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (p1 : moulin_mpc.prep.Prep E)
  (o3 : Option moulin_mpc.gather.Gather)
  (v1 : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v2 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (party : Std.Usize) (message : Slice Std.U8) (dealt : alloc.vec.Vec Std.U32)
  (starts : alloc.vec.Vec Std.Usize)
  (large : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) (fit : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) × Bool)
  := do
  loop
    (fun (iter1, large1, fit1) => setup.coordinator.Coordinator.take_loop0.body
      moulin_mpcengineEngineInst f i n round p i1 b a a1 o s i2 o1 o2 v p1 o3
      v1 v2 v3 party message dealt starts iter1 large1 fit1)
    (iter, large, fit)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::take]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.take_loop1.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (party : Std.Usize) (message : Slice Std.U8) (n : Std.Usize)
  (dealt : alloc.vec.Vec Std.U32) (starts : alloc.vec.Vec Std.Usize)
  (large : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize) (s : setup.shape.Shape)
  (round : Std.Usize) (c : moulin_mpc.channel.Channel)
  (p : moulin_mpc.prep.Prep E) (o : Option moulin_mpc.gather.Gather)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.shape.Shape ×
    Std.Usize × moulin_mpc.channel.Channel × (moulin_mpc.prep.Prep E) × (Option
    moulin_mpc.gather.Gather) × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))) (setup.shape.Shape × Std.Usize × moulin_mpc.channel.Channel ×
    (moulin_mpc.prep.Prep E) × (Option moulin_mpc.gather.Gather) ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (s, round, c, p, o, v, v1, v2))
  | some k =>
    let h ← setup.tie.partner party k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts k
    let i1 ← k + 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i, «end» := i2 }
    let s2 := alloc.vec.Vec.deref dealt
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) large k
    let s3 := alloc.vec.Vec.deref v3
    let self ←
      setup.coordinator.Coordinator.add moulin_mpcengineEngineInst
        {
          shape := s,
          round,
          channel := c,
          prep := p,
          gather := o,
          small := v,
          large := v1,
          links := v2
        } h s1 s2 s3
    let i3 ← n - 1#usize
    let i4 ← i3 + k
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i4
    let i6 ← n + k
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i6
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i5, «end» := i7 }
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let (v5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.U8))) self.links h
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v5 party
    let v6 := index_mut_back1 v4
    let v7 := index_mut_back v6
    ok (cont (iter1, self.shape, self.round, self.channel, self.prep,
      self.gather, self.small, self.large, v7))

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::take]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.take_loop1
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (s : setup.shape.Shape)
  (round : Std.Usize) (c : moulin_mpc.channel.Channel)
  (p : moulin_mpc.prep.Prep E) (o : Option moulin_mpc.gather.Gather)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (party : Std.Usize) (message : Slice Std.U8) (n : Std.Usize)
  (dealt : alloc.vec.Vec Std.U32) (starts : alloc.vec.Vec Std.Usize)
  (large : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (setup.shape.Shape × Std.Usize × moulin_mpc.channel.Channel ×
    (moulin_mpc.prep.Prep E) × (Option moulin_mpc.gather.Gather) ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_lasting.zq.Zq)) × (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, s1, round1, c1, p1, o1, v3, v4, v5) =>
      setup.coordinator.Coordinator.take_loop1.body moulin_mpcengineEngineInst
      party message n dealt starts large iter1 s1 round1 c1 p1 o1 v3 v4 v5)
    (iter, s, round, c, p, o, v, v1, v2)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::take]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.take
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (party : Std.Usize)
  (message : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) ×
    (setup.coordinator.Coordinator E))
  := do
  let b : Bool ←
    if party < self.shape.parties
    then ok (core.option.Option.is_some self.gather)
    else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let l ←
      moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
    let fields ←
      setup.shape.Shape.fields moulin_mpcengineEngineInst self.shape 
        self.round l
    let dealt ←
      if self.round = setup.shape.DEAL
      then setup.shape.Shape.dealt_by self.shape party
      else ok (alloc.vec.Vec.new Std.U32)
    let s := alloc.vec.Vec.deref fields
    let v ← moulin_mpc.wire.sent_by s self.channel.parties party
    let s1 := alloc.vec.Vec.deref v
    let cut ← moulin_core.pack.len s1
    let i := alloc.vec.Vec.len dealt
    let r1 ←
      setup.coordinator.Coordinator.starts moulin_mpcengineEngineInst self
        party message cut i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 := Slice.len message
      let i2 ← self.shape.parties - 1#usize
      let i3 ← 2#usize * i2
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          val i3
      let r2 ←
        glaze_lasting.error.check glaze_lasting.error.Abort.Form (i1 = i4)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i5 ← self.shape.parties - 1#usize
        let (large, fit) ←
          setup.coordinator.Coordinator.take_loop0 moulin_mpcengineEngineInst
            { start := 0#usize, «end» := i5 } self.shape.form
            self.shape.threshold self.shape.parties self.round
            self.channel.parties self.channel.place self.channel.is_party
            self.channel.sid self.channel.digest self.channel.crs_seed
            self.channel.keys self.channel.next self.channel.task
            self.channel.waiting self.channel.own self.prep self.gather
            self.small self.large self.links party message dealt val
            (alloc.vec.Vec.new (alloc.vec.Vec glaze_lasting.zq.Zq)) true
        let fit1 ←
          if self.round = setup.shape.LISTS
          then
            do
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
                { «end» := cut }
            let i6 ← setup.shape.Shape.places self.shape
            let o ←
              samples.unpack
                glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus s2
                i6
            let b1 := core.option.Option.is_some o
            ok (fit && b1)
          else
            if self.round = setup.shape.CLAIMS
            then
              do
              let i6 ← setup.shape.OPENED
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
                  { «end» := i6 }
              let o ← setup.tie.Opened.read s2
              let b1 := core.option.Option.is_some o
              ok (fit && b1)
            else
              if self.round = setup.shape.TIED
              then
                do
                let f ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    moulin_mpc.wire.Field) fields 0#usize
                let v1 ←
                  moulin_mpc.wire.Field.sent_in f self.channel.parties party
                let s2 := alloc.vec.Vec.deref v1
                let «at» ← moulin_core.pack.len s2
                let i6 ← glaze_lasting.zq.bytes 1#usize
                let i7 ← «at» + i6
                let s3 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
                    { start := «at», «end» := i7 }
                let o ← glaze_lasting.zq.unpack s3 1#usize
                let b1 := core.option.Option.is_some o
                ok (fit && b1)
              else ok fit
        let r3 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form fit1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          match self.gather with
          | none =>
            ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
          | some gather =>
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
                { «end» := cut }
            let (r4, gather1) ← moulin_mpc.gather.Gather.take gather party s2
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i6 ← self.shape.parties - 1#usize
              let (s3, i7, c, p, o, v1, v2, v3) ←
                setup.coordinator.Coordinator.take_loop1
                  moulin_mpcengineEngineInst { start := 0#usize, «end» := i6 }
                  self.shape self.round self.channel self.prep (some gather1)
                  self.small self.large self.links party message
                  self.shape.parties dealt val large
              ok (core.result.Result.Ok (),
                {
                  shape := s3,
                  round := i7,
                  channel := c,
                  prep := p,
                  gather := o,
                  small := v1,
                  large := v2,
                  links := v3
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
                  residual
              ok (r5, { self with gather := (some gather1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::complete]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.complete
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) :
  Result Bool
  := do
  match self.gather with
  | none => ok false
  | some gather =>
    let v ← moulin_mpc.gather.Gather.owing gather
    alloc.vec.Vec.is_empty Global v

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::beside]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.beside_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (reply : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reply)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U8))) v h
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 j
    let s := alloc.vec.Vec.deref v2
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
    ok (cont (iter1, reply1))

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::beside]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.beside_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (h : Std.Usize)
  (reply : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, reply1) => setup.coordinator.Coordinator.beside_loop.body v h
      iter1 reply1)
    (iter, reply)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::beside]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.beside
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) (h : Std.Usize)
  (reply : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) self.small h
  let s := alloc.vec.Vec.deref v
  let v1 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s
  let s1 := alloc.vec.Vec.deref v1
  let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s1
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      glaze_lasting.zq.Zq)) self.large h
  let s2 := alloc.vec.Vec.deref v2
  let reply2 ← glaze_lasting.zq.pack s2 reply1
  setup.coordinator.Coordinator.beside_loop
    { start := 0#usize, «end» := self.shape.parties } self.links h reply2

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::close]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.close_loop.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (f : params.Form) (i : Std.Usize) (n : Std.Usize) (i1 : Std.Usize)
  (c : moulin_mpc.channel.Channel) (p : moulin_mpc.prep.Prep E)
  (o : Option moulin_mpc.gather.Gather)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (landed : moulin_mpc.channel.Landed)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done replies)
  | some h =>
    let s ← moulin_mpc.channel.Landed.all_common landed
    let reply ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) «private» h
    let s1 := alloc.vec.Vec.deref v3
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s1
    let reply2 ←
      setup.coordinator.Coordinator.beside moulin_mpcengineEngineInst
        {
          shape := { form := f, threshold := i, parties := n },
          round := i1,
          channel := c,
          prep := p,
          gather := o,
          small := v,
          large := v1,
          links := v2
        } h reply1
    let replies1 ← alloc.vec.Vec.push replies reply2
    ok (cont (iter1, replies1))

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::close]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.close_loop
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (n : Std.Usize) (i1 : Std.Usize) (c : moulin_mpc.channel.Channel)
  (p : moulin_mpc.prep.Prep E) (o : Option moulin_mpc.gather.Gather)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v2 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  (landed : moulin_mpc.channel.Landed)
  («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => setup.coordinator.Coordinator.close_loop.body
      moulin_mpcengineEngineInst f i n i1 c p o v v1 v2 landed «private» iter1
      replies1)
    (iter, replies)

/-- [glaze_lasting_samples::setup::coordinator::{glaze_lasting_samples::setup::coordinator::Coordinator<E>}::close]:
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
def _root_.glaze_lasting_samples.setup.coordinator.Coordinator.close
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.coordinator.Coordinator E) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Option
    (Array Std.U8 64#usize))) glaze_lasting.error.Abort) ×
    (setup.coordinator.Coordinator E))
  := do
  let b ←
    setup.coordinator.Coordinator.complete moulin_mpcengineEngineInst self
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.gather
    let r1 ← core.option.Option.ok_or o glaze_lasting.error.Abort.State
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← moulin_mpc.gather.Gather.products val
      let handed ←
        moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep
          self.shape.parties s
      let (landed, «private») ← moulin_mpc.gather.Gather.close val handed
      let replies :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) self.shape.parties
      let replies1 ←
        setup.coordinator.Coordinator.close_loop moulin_mpcengineEngineInst
          { start := 0#usize, «end» := self.shape.parties } self.shape.form
          self.shape.threshold self.shape.parties self.round self.channel
          self.prep o1 self.small self.large self.links landed «private»
          replies
      let b1 ← setup.shape.Shape.common self.shape self.round
      let c ←
        if b1
        then moulin_mpc.channel.Channel.absorb self.channel landed
        else ok self.channel
      if self.round = setup.shape.LAST
      then
        ok (core.result.Result.Ok (replies1, some c.digest),
          { self with channel := c, gather := o1 })
      else
        let i ← self.round + 1#usize
        let self1 ←
          setup.coordinator.Coordinator.open moulin_mpcengineEngineInst
            { self with round := i, channel := c, gather := o1 }
        ok (core.result.Result.Ok (replies1, none), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Option (Array Std.U8
          64#usize))) (core.convert.FromSame glaze_lasting.error.Abort)
          residual
      ok (r2, { self with gather := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Option (Array Std.U8
        64#usize))) (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

end glaze_lasting_samples
