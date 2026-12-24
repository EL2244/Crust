-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesSetup.Types
import Rust.GlazeSamplesSetup.Funs.SetupShape
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::program::open]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.open_loop0.body
  (roots : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sound)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) roots i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, sound && b))

/-- [glaze_lasting_samples::setup::program::open]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.open_loop0
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec moulin_core.field.Fp) (sound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => setup.program.open_loop0.body roots iter1 sound1)
    (iter, sound)

/-- [glaze_lasting_samples::setup::program::open]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.open_loop1.body
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some place =>
    let i ← lift (UScalar.cast .U32 place)
    let places1 ← alloc.vec.Vec.push places i
    ok (cont (iter1, places1))

/-- [glaze_lasting_samples::setup::program::open]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.open_loop1
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, places1) => setup.program.open_loop1.body iter1 places1)
    (iter, places)

/-- [glaze_lasting_samples::setup::program::open]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.open_loop2_loop0.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (n : Std.Usize)
  (hat : moulin_mpc.program.Wires) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (squares : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, squares))
  | some b =>
    let i2 ← params.DEGREE * a
    let i3 ← a + 1#usize
    let i4 ← params.DEGREE * i3
    let x ← moulin_mpc.program.Wires.slice hat i2 i4
    let i5 ← params.DEGREE * b
    let i6 ← b + 1#usize
    let i7 ← params.DEGREE * i6
    let y ← moulin_mpc.program.Wires.slice hat i5 i7
    let (program1, z) ←
      if a = b
      then ok (program, x)
      else
        do
        let (z1, program2) ←
          moulin_mpc.program.Program.combine program x moulin_core.field.Fp.ONE
            y moulin_core.field.Fp.ONE
        ok (program2, z1)
    let i8 ← 2#usize * n
    let i9 := alloc.vec.Vec.len squares
    let i10 ← params.DEGREE * i9
    let i11 ← i8 + i10
    let i12 ←
      setup.shape.Shape.source { form := f, threshold := i, parties := i1 } i11
    let w ← moulin_mpc.program.Wire.slot i12
    let mask ← moulin_mpc.program.Wires.run w params.DEGREE
    let (w1, program2) ← moulin_mpc.program.Program.square program1 z mask
    let squares1 ← alloc.vec.Vec.push squares w1
    ok (cont (iter1, program2, squares1))

/-- [glaze_lasting_samples::setup::program::open]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.open_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (n : Std.Usize)
  (hat : moulin_mpc.program.Wires)
  (squares : alloc.vec.Vec moulin_mpc.program.Wires) (a : Std.Usize) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, squares1) => setup.program.open_loop2_loop0.body f i
      i1 n hat a iter1 program1 squares1)
    (iter, program, squares)

/-- [glaze_lasting_samples::setup::program::open]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.open_loop2.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (n : Std.Usize)
  (rank : Std.Usize) (hat : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (squares : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, squares))
  | some a =>
    let (program1, squares1) ←
      setup.program.open_loop2_loop0 { start := a, «end» := rank } f i i1
        program n hat squares a
    ok (cont (iter1, program1, squares1))

/-- [glaze_lasting_samples::setup::program::open]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.open_loop2
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (n : Std.Usize)
  (rank : Std.Usize) (hat : moulin_mpc.program.Wires)
  (squares : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, squares1) => setup.program.open_loop2.body f i i1 n
      rank hat iter1 program1 squares1)
    (iter, program, squares)

/-- [glaze_lasting_samples::setup::program::open]:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
def _root_.glaze_lasting_samples.setup.program.open
  (shape : setup.shape.Shape) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result setup.program.Made glaze_lasting.error.Abort) ×
    moulin_mpc.program.Program)
  := do
  let n ← params.Form.keyed shape.form
  let rank ← params.Form.impl.rank shape.form
  let i ← 2#usize * n
  let s ← moulin_mpc.program.Program.opened_run program 0#usize i
  let roots ← moulin_core.field.Fp.inverse_roots s
  let i1 := alloc.vec.Vec.len roots
  let sound ←
    setup.program.open_loop0 { start := 0#usize, «end» := i1 } roots true
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Square sound
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) roots { «end» := n }
    let (first, program1) ← moulin_mpc.program.Program.store program s1
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) roots { start := n }
    let (second, program2) ← moulin_mpc.program.Program.store program1 s2
    let i2 ← setup.shape.Shape.source shape 0#usize
    let w ← moulin_mpc.program.Wire.slot i2
    let w1 ← moulin_mpc.program.Wires.run w n
    let f ← moulin_mpc.program.HALF
    let f1 ← moulin_mpc.program.Factor.stored f first
    let i3 ← setup.shape.Shape.source shape n
    let w2 ← moulin_mpc.program.Wire.slot i3
    let w3 ← moulin_mpc.program.Wires.run w2 n
    let f2 ← moulin_mpc.program.HALF
    let f3 ← moulin_mpc.program.Factor.stored f2 second
    let s3 ←
      lift (Array.to_slice
        (Array.make 2#usize [
          ({ wires := w1, factor := f1 } : moulin_mpc.program.Input),
          ({ wires := w3, factor := f3 } : moulin_mpc.program.Input)
          ]))
    let (sk, program3) ← moulin_mpc.program.Program.lanes program2 s3
    let i4 ← setup.shape.Shape.masks shape
    let places := alloc.vec.Vec.with_capacity Std.U32 i4
    let i5 ← setup.shape.Shape.masks shape
    let places1 ←
      setup.program.open_loop1 { start := 0#usize, «end» := i5 } places
    let s4 ← lift (Array.to_slice (Array.make 1#usize [ 1#usize ]))
    let s5 ← moulin_mpc.mac.Stacks.new s4
    let i6 ← setup.shape.Shape.masks shape
    let p ← moulin_mpc.mac.Placed.new s5 places1 1#usize i6
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array
        moulin_mpc.mac.Placed 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (p1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) ret 0#usize
    let (p2, program4) ←
      moulin_mpc.mac.Placed.carry_in_row p1 program3 0#usize sk
    let ret1 := index_mut_back p2
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ret1)
    let (program5, s7) ← moulin_mpc.mac.link_keys program4 s6
    let (hat, program6) ←
      moulin_mpc.program.Program.map program5 sk moulin_mpc.maps.Map.Ntt
    let ret2 := deref_mut_back s7
    let (program7, squares) ←
      setup.program.open_loop2 { start := 0#usize, «end» := rank } shape.form
        shape.threshold shape.parties program6 n rank hat (alloc.vec.Vec.new
        moulin_mpc.program.Wires)
    ok (core.result.Result.Ok { sk, squares, row := ret2 }, program7)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.program.Made (core.convert.FromSame glaze_lasting.error.Abort)
        residual
    ok (r1, program)

/-- [glaze_lasting_samples::setup::program::handed]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop0.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (program : moulin_mpc.program.Program) (h : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i2 ← x / setup.shape.WIDE
    let i3 ← x % setup.shape.WIDE
    let i4 ← 4#usize + i3
    let i5 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j i2 i4
    let w ← moulin_mpc.program.Wire.slot i5
    let f1 ← moulin_mpc.program.Program.share program w
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::program::handed]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (h : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => setup.program.handed_loop0_loop0.body f i i1 program
      h j iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::program::handed]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop1.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (program : moulin_mpc.program.Program) (h : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i2 ← t / 4#usize
    let i3 ← t % 4#usize
    let i4 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j i2 i3
    let w ← moulin_mpc.program.Wire.slot i4
    let f1 ← moulin_mpc.program.Program.share program w
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::program::handed]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (h : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => setup.program.handed_loop0_loop1.body f i i1 program
      h j iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::program::handed]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop2.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (program : moulin_mpc.program.Program) (h : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_mpc.program.Program × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, out))
  | some x =>
    let i2 ← x / setup.shape.WIDE
    let s ← i2 / 4#usize
    let i3 ← x / setup.shape.WIDE
    let a ← i3 % 4#usize
    let i4 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j s a
    let i5 ← x % setup.shape.WIDE
    let i6 ← 4#usize + i5
    let i7 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j s i6
    let place ← moulin_mpc.layout.Layout.product program.layout i4 i7
    let w ← moulin_mpc.program.Wire.slot place
    let f1 ← moulin_mpc.program.Program.share program w
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::program::handed]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (h : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) :
  Result (moulin_mpc.program.Program × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, out1) => setup.program.handed_loop0_loop2.body f i i1 program
      h j iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::program::handed]: loop body 4:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop3.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (program : moulin_mpc.program.Program) (h : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i2 ← t / 4#usize
    let i3 ← t % 4#usize
    let i4 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j i2 i3
    let w ← moulin_mpc.program.Wire.slot i4
    let f1 ← moulin_mpc.program.Program.share program w
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::program::handed]: loop 4:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop3
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (h : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => setup.program.handed_loop0_loop3.body f i i1 program
      h j iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::program::handed]: loop body 5:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop4.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (program : moulin_mpc.program.Program) (h : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_mpc.program.Program × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, out))
  | some x =>
    let i2 ← x / setup.shape.WIDE
    let s ← i2 / 4#usize
    let i3 ← x / setup.shape.WIDE
    let a ← i3 % 4#usize
    let i4 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j s a
    let i5 ← x % setup.shape.WIDE
    let i6 ← 4#usize + i5
    let i7 ←
      setup.shape.Shape.grouped { form := f, threshold := i, parties := i1 } h
        j s i6
    let place ← moulin_mpc.layout.Layout.product program.layout i4 i7
    let w ← moulin_mpc.program.Wire.slot place
    let f1 ← moulin_mpc.program.Program.share program w
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f1
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::program::handed]: loop 5:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.handed_loop0_loop4
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (h : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (j : Std.Usize) :
  Result (moulin_mpc.program.Program × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, out1) => setup.program.handed_loop0_loop4.body f i i1 program
      h j iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::program::handed]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.handed_loop0.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != h
    then
      let b ←
        setup.shape.Shape.grows { form := f, threshold := i, parties := i1 } h
          j
      if b
      then
        let i2 ← setup.shape.WIDE * params.BASE
        let i3 ← i2 / 4#usize
        let out1 ←
          setup.program.handed_loop0_loop0 { start := 0#usize, «end» := i3 } f
            i i1 program h out j
        ok (cont (iter1, program, out1))
      else
        if j != h
        then
          let out1 ←
            setup.program.handed_loop0_loop1
              { start := 0#usize, «end» := params.BASE } f i i1 program h out j
          let i2 ← setup.shape.WIDE * params.BASE
          let (program1, out2) ←
            setup.program.handed_loop0_loop2 { start := 0#usize, «end» := i2 }
              f i i1 program h out1 j
          ok (cont (iter1, program1, out2))
        else ok (cont (iter1, program, out))
    else
      if j != h
      then
        let out1 ←
          setup.program.handed_loop0_loop3
            { start := 0#usize, «end» := params.BASE } f i i1 program h out j
        let i2 ← setup.shape.WIDE * params.BASE
        let (program1, out2) ←
          setup.program.handed_loop0_loop4 { start := 0#usize, «end» := i2 } f
            i i1 program h out1 j
        ok (cont (iter1, program1, out2))
      else ok (cont (iter1, program, out))

/-- [glaze_lasting_samples::setup::program::handed]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.handed_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program) (h : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, program1, out1) => setup.program.handed_loop0.body f i i1 h
      iter1 program1 out1)
    (iter, program, out)

/-- [glaze_lasting_samples::setup::program::handed]:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
def _root_.glaze_lasting_samples.setup.program.handed
  (shape : setup.shape.Shape) (program : moulin_mpc.program.Program)
  (h : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← setup.shape.Shape.handed shape h
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  setup.program.handed_loop0 { start := 0#usize, «end» := shape.parties }
    shape.form shape.threshold shape.parties program h out

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop0.body
  (v : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (rank : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))) ×
    Std.Usize) (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diagonal)
  | some a =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) v «at»
    let s ← moulin_mpc.program.Program.shares_of program w
    let diagonal1 ← alloc.vec.Vec.push diagonal s
    let i ← rank - a
    let at1 ← «at» + i
    ok (cont (iter1, diagonal1, at1))

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (rank : Std.Usize)
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) («at» : Std.Usize) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, diagonal1, at1) => setup.program.Made.keep_loop0.body v
      program rank iter1 diagonal1 at1)
    (iter, diagonal, «at»)

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop1_loop0_loop0.body
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) (a : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
        diagonal a
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
        diagonal b
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let f5 ← moulin_mpc.program.HALF
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f5
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 i
    let v4 := index_mut_back f6
    let x1 := deref_mut_back v4
    ok (cont (iter1, x1))

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) (a : Std.Usize) (b : Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, x1) => setup.program.Made.keep_loop1_loop0_loop0.body diagonal
      a b iter1 x1)
    (iter, x)

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop1_loop0.body
  (v : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.Usize) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, «at»))
  | some b =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) v «at»
    let x ← moulin_mpc.program.Program.shares_of program w
    let i ← lift (UScalar.cast_fromBool .Usize (a != b))
    let i1 ← params.DEGREE * i
    let x1 ←
      setup.program.Made.keep_loop1_loop0_loop0
        { start := 0#usize, «end» := i1 } diagonal a b x
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s1 ← moulin_core.ntt.inverse s
    let v3 := deref_mut_back1 s1
    let x2 := deref_mut_back v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) x2
    let s2 := alloc.vec.Vec.deref v4
    let v5 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes v1 s2
    let at1 ← «at» + 1#usize
    ok (cont (iter1, v5, at1))

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (v1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) («at» : Std.Usize) (a : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, v2, at1) => setup.program.Made.keep_loop1_loop0.body v program
      diagonal a iter1 v2 at1)
    (iter, v1, «at»)

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop1.body
  (v : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (rank : Std.Usize)
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) (iter : core.ops.range.Range Std.Usize)
  (v1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.Usize) (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some a =>
    let (v2, at1) ←
      setup.program.Made.keep_loop1_loop0 { start := a, «end» := rank } v
        program v1 diagonal «at» a
    ok (cont (iter1, v2, at1))

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (rank : Std.Usize)
  (v1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (diagonal : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) («at» : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, v2, at1) => setup.program.Made.keep_loop1.body v program rank
      diagonal iter1 v2 at1)
    (iter, v1, «at»)

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop body 4:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop2.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (program : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some h =>
    let s ←
      setup.program.handed { form := f, threshold := i, parties := i1 } program
        h
    let all1 ← alloc.vec.Vec.push all s
    ok (cont (iter1, all1))

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]: loop 4:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.program.Made.keep_loop2
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (program : moulin_mpc.program.Program)
  (all : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
  moulin_core.field.Fp))) :
  Result (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, all1) => setup.program.Made.keep_loop2.body f i i1 program
      iter1 all1)
    (iter, all)

/-- [glaze_lasting_samples::setup::program::{glaze_lasting_samples::setup::program::Made}::keep]:
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
def _root_.glaze_lasting_samples.setup.program.Made.keep
  (self : setup.program.Made) (shape : setup.shape.Shape)
  (program : moulin_mpc.program.Program) :
  Result setup.program.Kept
  := do
  let rank ← params.Form.impl.rank shape.form
  let i ← params.Form.dealt shape.form
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let v1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let s ← moulin_mpc.program.Program.shares_of program self.sk
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes v1 s1
  let diagonal :=
    alloc.vec.Vec.with_capacity (moulin_core.secret.Secret (alloc.vec.Vec
      moulin_core.field.Fp)) rank
  let diagonal1 ←
    setup.program.Made.keep_loop0 { start := 0#usize, «end» := rank }
      self.squares program rank diagonal 0#usize
  let v4 ←
    setup.program.Made.keep_loop1 { start := 0#usize, «end» := rank }
      self.squares program rank v3 diagonal1 0#usize
  let all :=
    alloc.vec.Vec.with_capacity (moulin_core.secret.Secret (alloc.vec.Vec
      moulin_core.field.Fp)) shape.parties
  let all1 ←
    setup.program.Made.keep_loop2 { start := 0#usize, «end» := shape.parties }
      shape.form shape.threshold shape.parties program all
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.row 0#usize
  let r ← moulin_mpc.mac.Placed.keep p program
  ok { v := v4, row := r, handed := all1 }

end glaze_lasting_samples
