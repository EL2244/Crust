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

/-- [glaze_lasting_samples::setup::tie::HALF]
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.tie.HALF : Result Std.U64 := do
  let i ← params.TIE_BITS - 1#u32
  1#u64 <<< i

/-- [glaze_lasting_samples::setup::tie::PIECES]
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.tie.PIECES : Std.Usize := 8#usize

/-- [glaze_lasting_samples::setup::tie::PIECE]
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.tie.PIECE : Std.U32 := 22#u32

/-- [glaze_lasting_samples::setup::tie::tossed]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.tossed
  (label : Slice Std.U8) (digest : Array Std.U8 64#usize)
  (total : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice digest)
  let x1 ← mldsa.keccak.Xof.absorb_string x s
  let s1 ← lift (Array.to_slice total)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  mldsa.keccak.Xof.finish x2

/-- [glaze_lasting_samples::setup::tie::residues]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.residues
  (s : mldsa.keccak.Stream) (count : Std.Usize) :
  Result ((alloc.vec.Vec glaze_lasting.zq.Zq) × mldsa.keccak.Stream)
  := do
  let out ←
    alloc.vec.from_elem glaze_lasting.zq.Zq.Insts.CoreCloneClone
      glaze_lasting.zq.Zq.ZERO count
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (s2, s3) ← glaze_lasting.zq.Zq.fill s s1
  let out1 := deref_mut_back s3
  ok (out1, s2)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Opened}::read]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.Opened.read
  (bytes : Slice Std.U8) : Result (Option setup.tie.Opened) := do
  let i ← params.OWN_LANES * wide.BYTES
  let (own, columns) ← core.slice.Slice.split_at bytes i
  let o ← wide.unpack own params.OWN_LANES
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← glaze_lasting.zq.unpack columns params.TOSSED
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (some { own := val, columns := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        setup.tie.Opened residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      setup.tie.Opened residual

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Opened}::write]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.Opened.write
  (self : setup.tie.Opened) : Result (alloc.vec.Vec Std.U8) := do
  let s := alloc.vec.Vec.deref self.own
  ct.open_slice moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy s
  let s1 := alloc.vec.Vec.deref self.columns
  ct.open_slice glaze_lasting.zq.Zq.Insts.CoreMarkerCopy s1
  let s2 := alloc.vec.Vec.deref self.own
  let out ← wide.pack s2 (alloc.vec.Vec.new Std.U8)
  let s3 := alloc.vec.Vec.deref self.columns
  glaze_lasting.zq.pack s3 out

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop0_loop0.body
  (n : Std.Usize) (whole : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (chi : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chi)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) whole x
    let i1 ← lift (UScalar.cast .U32 p)
    let i2 ← setup.tie.PIECE * i1
    let i3 ← moulin_mpc.ring.int192.I192.shr i i2
    let i4 ← Array.index_usize i3 0#usize
    let i5 ← lift (UScalar.hcast .I32 i4)
    let i6 ← 1#i32 <<< setup.tie.PIECE
    let i7 ← i6 - 1#i32
    let i8 ← x / n
    let i9 ← i8 * setup.tie.PIECES
    let i10 ← i9 + p
    let i11 ← i10 * n
    let i12 ← x % n
    let i13 ← i11 + i12
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        chi i13
    let i14 ← lift (i5 &&& i7)
    let chi1 := index_mut_back i14
    ok (cont (iter1, chi1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (whole : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (chi : alloc.vec.Vec Std.I32) (x : Std.Usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, chi1) => setup.tie.First.new_loop0_loop0.body n whole x iter1
      chi1)
    (iter, chi)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop0.body
  (n : Std.Usize) (whole : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (chi : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chi)
  | some x =>
    let chi1 ←
      setup.tie.First.new_loop0_loop0
        { start := 0#usize, «end» := setup.tie.PIECES } n whole chi x
    ok (cont (iter1, chi1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (whole : alloc.vec.Vec moulin_mpc.ring.int192.I192)
  (chi : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, chi1) => setup.tie.First.new_loop0.body n whole iter1 chi1)
    (iter, chi)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop1_loop0.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lane : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some m =>
    if m = l
    then
      let lane1 ← alloc.vec.Vec.push lane glaze_lasting.zq.Zq.ONE
      ok (cont (iter1, lane1))
    else
      let lane1 ← alloc.vec.Vec.push lane glaze_lasting.zq.Zq.ZERO
      ok (cont (iter1, lane1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize)
  (lane : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, lane1) => setup.tie.First.new_loop1_loop0.body l iter1 lane1)
    (iter, lane)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop1.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))) (mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, lanes))
  | some l =>
    let i2 ←
      setup.shape.Shape.places { form := f, threshold := i, parties := i1 }
    let i3 ← i2 - params.TOSSED
    let (lane, s1) ← setup.tie.residues s i3
    let lane1 ←
      setup.tie.First.new_loop1_loop0
        { start := 0#usize, «end» := params.TOSSED } l lane
    let lanes1 ← alloc.vec.Vec.push lanes lane1
    ok (cont (iter1, s1, lanes1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (s : mldsa.keccak.Stream)
  (lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    glaze_lasting.zq.Zq)))
  := do
  loop
    (fun (iter1, s1, lanes1) => setup.tie.First.new_loop1.body f i i1 iter1 s1
      lanes1)
    (iter, s, lanes)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop body 4:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop2.body
  (count : Std.Usize) (range : Std.U32) (s : mldsa.keccak.Stream)
  (omega : alloc.vec.Vec Std.U32) (b : Array Std.U8 4#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.U32) × (Array
    Std.U8 4#usize)) (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len omega
  if i < count
  then
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let b1 := to_slice_mut_back s3
    let i1 ← lift (core.num.U32.from_le_bytes b1)
    let i2 ← 255#u32 * range
    if i1 < i2
    then
      let i3 ← lift (core.num.U32.from_le_bytes b1)
      let i4 ← i3 % range
      let omega1 ← alloc.vec.Vec.push omega i4
      ok (cont (s2, omega1, b1))
    else ok (cont (s2, omega, b1))
  else ok (done omega)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]: loop 4:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.new_loop2
  (s : mldsa.keccak.Stream) (count : Std.Usize) (range : Std.U32)
  (omega : alloc.vec.Vec Std.U32) (b : Array Std.U8 4#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (s1, omega1, b1) => setup.tie.First.new_loop2.body count range s1
      omega1 b1)
    (s, omega, b)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::new]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.new
  (shape : setup.shape.Shape) (digest : Array Std.U8 64#usize)
  (total : Array Std.U8 64#usize) :
  Result setup.tie.First
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 116#u8, 111#u8, 115#u8, 115#u8,
        45#u8, 97#u8
        ]))
  let s1 ← setup.tie.tossed s digest total
  let n ← params.Form.long shape.form
  let i ← params.OWN_LANES * n
  let whole ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO i
  let i1 ← params.OWN_LANES * setup.tie.PIECES
  let i2 ← i1 * n
  let chi ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i2
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut whole)
  let (s3, s4) ← wide.fill s1 s2
  let whole1 := deref_mut_back s4
  let i3 := alloc.vec.Vec.len whole1
  let chi1 ←
    setup.tie.First.new_loop0 { start := 0#usize, «end» := i3 } n whole1 chi
  let lanes :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_lasting.zq.Zq)
      params.TOSSED
  let (s5, lanes1) ←
    setup.tie.First.new_loop1 { start := 0#usize, «end» := params.TOSSED }
      shape.form shape.threshold shape.parties s3 lanes
  let i4 ← params.Form.keyed shape.form
  let count ← params.TIE_LANES * i4
  let i5 ← setup.tie.HALF
  let i6 ← lift (UScalar.cast .U32 i5)
  let i7 ← 2#u32 * i6
  let range ← i7 + 1#u32
  let omega := alloc.vec.Vec.with_capacity Std.U32 count
  let b := Array.repeat 4#usize 0#u8
  let omega1 ← setup.tie.First.new_loop2 s5 count range omega b
  ok { chi := chi1, lanes := lanes1, omega := omega1 }

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.weighed_loop0_loop0_loop0.body
  (x : Slice Std.I32) (row : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (part : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Slice.index_usize x i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let part1 ← lift (core.num.I64.wrapping_add part i5)
    ok (cont (iter1, part1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.weighed_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  (row : Slice Std.I32) (part : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, part1) => setup.tie.First.weighed_loop0_loop0_loop0.body x row
      iter1 part1)
    (iter, part)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.weighed_loop0_loop0.body
  (self : setup.tie.First) (x : Slice Std.I32) (n : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.ring.int192.I192) (setup.tie.First ×
    moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some down =>
    let i ← l + 1#usize
    let i1 ← setup.tie.PIECES * i
    let i2 ← i1 - 1#usize
    let i3 ← i2 - down
    let i4 ← i3 * n
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.I32) self.chi { start := i4 }
    let row ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.I32) s { «end» := n }
    let part ←
      setup.tie.First.weighed_loop0_loop0_loop0
        { start := 0#usize, «end» := n } x row 0#i64
    let i5 ← setup.tie.PIECE / 2#u32
    let i6 ← moulin_mpc.ring.int192.I192.shl sum i5
    let i7 ← wide.reduce i6
    let i8 ← setup.tie.PIECE / 2#u32
    let i9 ← moulin_mpc.ring.int192.I192.shl i7 i8
    let i10 ← moulin_mpc.ring.int192.I192.from_i64 part
    let i11 ← moulin_mpc.ring.int192.I192.add i9 i10
    let sum1 ← wide.reduce i11
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.weighed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (x : Slice Std.I32) (n : Std.Usize) (l : Std.Usize)
  (sum : moulin_mpc.ring.int192.I192) :
  Result (setup.tie.First × moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, sum1) => setup.tie.First.weighed_loop0_loop0.body self x n l
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.weighed_loop0.body
  (x : Slice Std.I32) (masks : Slice moulin_mpc.ring.int192.I192)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : setup.tie.First) (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.tie.First ×
    (alloc.vec.Vec moulin_mpc.ring.int192.I192)) (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (self1, sum) ←
      setup.tie.First.weighed_loop0_loop0
        { start := 0#usize, «end» := setup.tie.PIECES } self x n l
        moulin_mpc.ring.int192.I192.ZERO
    let i ← Slice.index_usize masks l
    let i1 ← moulin_mpc.ring.int192.I192.add sum i
    let i2 ← wide.reduce i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.weighed_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (x : Slice Std.I32) (masks : Slice moulin_mpc.ring.int192.I192)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) (n : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, self1, out1) => setup.tie.First.weighed_loop0.body x masks n
      iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::weighed]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.weighed
  (self : setup.tie.First) (x : Slice Std.I32)
  (masks : Slice moulin_mpc.ring.int192.I192)
  (out : alloc.vec.Vec moulin_mpc.ring.int192.I192) :
  Result (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  := do
  let n := Slice.len x
  setup.tie.First.weighed_loop0 { start := 0#usize, «end» := params.OWN_LANES }
    self x masks out n

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::open]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.open_loop.body
  (self : setup.tie.First)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_lasting.zq.Zq)) self.lanes l
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s
    let s2 := alloc.vec.Vec.deref v2
    let z ← glaze_lasting.zq.dot s1 s2
    let v3 ← alloc.vec.Vec.push v z
    ok (cont (iter1, v3))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::open]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (s : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  (v : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, v1) => setup.tie.First.open_loop.body self s iter1 v1)
    (iter, v)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::open]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.open
  (self : setup.tie.First) (own : setup.keys.Own) :
  Result setup.tie.Opened
  := do
  let v :=
    alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 params.OWN_LANES
  let v1 := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq params.TOSSED
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) own.secret
  let s := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) own.masks
  let s1 := alloc.vec.Vec.deref v3
  let v4 ← setup.tie.First.weighed self s s1 v
  let v5 ←
    setup.tie.First.open_loop { start := 0#usize, «end» := params.TOSSED } self
      own.values v1
  ok { own := v4, columns := v5 }

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::over_trees]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.over_trees_loop.body
  (self : setup.tie.First)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192))) (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s
    let i ← n * x
    let i1 ← x + 1#usize
    let i2 ← n * i1
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)
        v { start := i, «end» := i2 }
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s1
    let i3 ← params.OWN_LANES * x
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_mpc.ring.int192.I192) v1 { start := i3 }
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) out
    let v3 ← setup.tie.First.weighed self s2 s3 v2
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::over_trees]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.over_trees_loop
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (n : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, out1) => setup.tie.First.over_trees_loop.body self s s1 n
      iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::over_trees]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.over_trees
  (self : setup.tie.First) (side : setup.keys.Side) :
  Result (zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) side.long
  let i := alloc.vec.Vec.len v
  let n ← i / params.COLUMNS
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) side.masks
  let i1 := alloc.vec.Vec.len v1
  let v2 := alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) v2
  let i2 ← 2#usize * params.COLUMNS
  setup.tie.First.over_trees_loop { start := 0#usize, «end» := i2 } self
    side.trees side.masks n out

/-- [glaze_lasting_samples::setup::tie::packed]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.packed
  (trees : Slice moulin_mpc.ring.int192.I192)
  (columns : Slice glaze_lasting.zq.Zq) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len trees
  let i1 ← wide.BYTES * i
  let i2 := Slice.len columns
  let i3 ← glaze_lasting.zq.bytes i2
  let i4 ← i1 + i3
  let i5 ← i4 + 32#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i5
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← wide.pack trees v1
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v4 ← glaze_lasting.zq.pack columns v3
  ok (deref_mut_back1 v4)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::sums]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.sums
  (self : setup.tie.First) (tags : setup.keys.Side) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let z ← setup.tie.First.over_trees self tags
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref self.lanes
  let s2 ←
    samples.Table.sums
      glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus tags.table s1
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v1
  setup.tie.packed s s3

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::expected]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.expected_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (opened : setup.tie.Opened) (iter : core.ops.range.Range Std.Usize)
  (trees : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec moulin_mpc.ring.int192.I192))) (setup.tie.Opened ×
    (zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (opened, trees))
  | some x =>
    let i ← x % params.OWN_LANES
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) opened.own i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) s
    let i2 ← x / params.OWN_LANES
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let due ← moulin_mpc.ring.int192.I192.mul_i64 i1 i4
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) trees
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v1 x
    let i6 ← moulin_mpc.ring.int192.I192.sub due i5
    let i7 ← wide.reduce i6
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) trees
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.ring.int192.I192) v2 x
    let v3 := index_mut_back i7
    let trees1 := deref_mut_back v3
    ok (cont (iter1, trees1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::expected]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.expected_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (opened : setup.tie.Opened)
  (trees : zeroize.Zeroizing (alloc.vec.Vec moulin_mpc.ring.int192.I192)) :
  Result (setup.tie.Opened × (zeroize.Zeroizing (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)))
  := do
  loop
    (fun (iter1, trees1) => setup.tie.First.expected_loop.body s opened iter1
      trees1)
    (iter, trees)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::expected]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.expected
  (self : setup.tie.First) (held : setup.keys.Held) (opened : setup.tie.Opened)
  :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let trees ← setup.tie.First.over_trees self held.keys
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) trees
  let i := alloc.vec.Vec.len v
  let (opened1, trees1) ←
    setup.tie.First.expected_loop { start := 0#usize, «end» := i } held.missing
      opened trees
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)) trees1
  let s := alloc.vec.Vec.deref v1
  let s1 := alloc.vec.Vec.deref self.lanes
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) held.digits
  let s2 := alloc.vec.Vec.deref v2
  let s3 := alloc.vec.Vec.deref opened1.columns
  let s4 ←
    samples.Table.expected
      glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
      held.keys.table s1 s2 s3
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v3
  setup.tie.packed s s5

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.claims_loop0.body
  (tied : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    glaze_lasting.zq.Sum)) (zeroize.Zeroizing glaze_lasting.zq.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some x =>
    let (s, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (zeroize.Zeroize.Blanket
        glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes) all
    let z ← Slice.index_usize tied x
    let i ← setup.tie.HALF
    let s1 ← glaze_lasting.zq.Sum.add_small s z i
    let all1 := deref_mut_back s1
    ok (cont (iter1, all1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.claims_loop0
  (iter : core.ops.range.Range Std.Usize) (tied : Slice glaze_lasting.zq.Zq)
  (all : zeroize.Zeroizing glaze_lasting.zq.Sum) :
  Result (zeroize.Zeroizing glaze_lasting.zq.Sum)
  := do
  loop
    (fun (iter1, all1) => setup.tie.First.claims_loop0.body tied iter1 all1)
    (iter, all)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.claims_loop1_loop0.body
  (self : setup.tie.First) (tied : Slice glaze_lasting.zq.Zq) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    glaze_lasting.zq.Sum)) (setup.tie.First × (zeroize.Zeroizing
    glaze_lasting.zq.Sum)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some x =>
    let (s, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (zeroize.Zeroize.Blanket
        glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes) sum
    let z ← Slice.index_usize tied x
    let i := Slice.len tied
    let i1 ← l * i
    let i2 ← i1 + x
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.omega i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let s1 ← glaze_lasting.zq.Sum.add_small s z i4
    let sum1 := deref_mut_back s1
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.claims_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (tied : Slice glaze_lasting.zq.Zq) (l : Std.Usize)
  (sum : zeroize.Zeroizing glaze_lasting.zq.Sum) :
  Result (setup.tie.First × (zeroize.Zeroizing glaze_lasting.zq.Sum))
  := do
  loop
    (fun (iter1, sum1) => setup.tie.First.claims_loop1_loop0.body self tied l
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.First.claims_loop1.body
  (tied : Slice glaze_lasting.zq.Zq) (y : Slice glaze_lasting.zq.Zq)
  (lambda : glaze_lasting.zq.Zq) (all : zeroize.Zeroizing glaze_lasting.zq.Sum)
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.tie.First ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let sum ←
      zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
        glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes)
        glaze_lasting.zq.Sum.ZERO
    let i := Slice.len tied
    let (self1, sum1) ←
      setup.tie.First.claims_loop1_loop0 { start := 0#usize, «end» := i } self
        tied l sum
    let s ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes) sum1
    let z ← glaze_lasting.zq.Sum.reduce s
    let s1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
        glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes) all
    let z1 ← glaze_lasting.zq.Sum.reduce s1
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul lambda z2
    let z4 ← Slice.index_usize y l
    let z5 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z3 z4
    let out1 ←
      moulin_core.secret.SecretVec.push
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes out z5
    ok (cont (iter1, self1, out1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.First.claims_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.First)
  (tied : Slice glaze_lasting.zq.Zq) (y : Slice glaze_lasting.zq.Zq)
  (lambda : glaze_lasting.zq.Zq) (all : zeroize.Zeroizing glaze_lasting.zq.Sum)
  (out : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  loop
    (fun (iter1, self1, out1) => setup.tie.First.claims_loop1.body tied y
      lambda all iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::First}::claims]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.First.claims
  (self : setup.tie.First) (pairs : glaze_lasting.pairs.Pairs)
  (digest : Array Std.U8 64#usize) (tied : Slice glaze_lasting.zq.Zq)
  (y : Slice glaze_lasting.zq.Zq) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let s := alloc.vec.Vec.deref pairs.set
  let lambda ← glaze_lasting.zq.lagrange s pairs.place 0#i64
  let all ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes)
      glaze_lasting.zq.Sum.ZERO
  let i := Slice.len tied
  let all1 ←
    setup.tie.First.claims_loop0 { start := 0#usize, «end» := i } tied all
  let v := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq params.TIE_LANES
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v
  let out1 ←
    setup.tie.First.claims_loop1
      { start := 0#usize, «end» := params.TIE_LANES } self tied y lambda all1
      out
  let s1 ← lift (Array.to_slice digest)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) out1
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 ←
    glaze_lasting.pairs.Pairs.add_zero_q pairs (Rust.toStr
      "glaze-lasting/claim-pad") s2 s3
  let v2 := deref_mut_back1 s4
  ok (deref_mut_back v2)

/-- [glaze_lasting_samples::setup::tie::lanes]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.lanes_loop.body
  (shape : setup.shape.Shape) (limbs : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Std.U64) ((alloc.vec.Vec Std.I64) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, off))
  | some l =>
    let i ← 3#usize * l
    let i1 ← i + 1#usize
    let i2 ← Slice.index_usize limbs i1
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← 3#usize * l
    let i5 ← i4 + 2#usize
    let i6 ← Slice.index_usize limbs i5
    let i7 ← lift (UScalar.cast .U128 i6)
    let i8 ← i7 <<< 44#i32
    let i9 ← i3 + i8
    let high ← glaze_lasting.zq.Zq.from_words i9 0#u64
    let i10 ← 3#usize * l
    let i11 ← Slice.index_usize limbs i10
    let z ← glaze_lasting.zq.Zq.from_u64 i11
    let i12 ← 1#u64 <<< 44#i32
    let z1 ← glaze_lasting.zq.Zq.from_u64 i12
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul high z1
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z2
    let w ← glaze_lasting.zq.Zq.centred z3
    let i13 ← setup.shape.Shape.bound shape
    let i14 ← moulin_mpc.ring.int192.I192.from_i128 i13
    let i15 ← moulin_mpc.ring.int192.I192.above w i14
    let off1 ← lift (off ||| i15)
    let i16 ← moulin_mpc.ring.int192.I192.low_i64 w
    let out1 ← alloc.vec.Vec.push out i16
    ok (cont (iter1, out1, off1))

/-- [glaze_lasting_samples::setup::tie::lanes]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (shape : setup.shape.Shape)
  (limbs : Slice Std.U64) (out : alloc.vec.Vec Std.I64) (off : Std.U64) :
  Result ((alloc.vec.Vec Std.I64) × Std.U64)
  := do
  loop
    (fun (iter1, out1, off1) => setup.tie.lanes_loop.body shape limbs iter1
      out1 off1)
    (iter, out, off)

/-- [glaze_lasting_samples::setup::tie::lanes]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.lanes
  (shape : setup.shape.Shape) (limbs : Slice Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.I64) glaze_lasting.error.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity Std.I64 params.TIE_LANES
  let (out1, off) ←
    setup.tie.lanes_loop { start := 0#usize, «end» := params.TIE_LANES } shape
      limbs out 0#u64
  let r ←
    glaze_lasting.error.check glaze_lasting.error.Abort.LaneBound (off = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.I64) (core.convert.FromSame glaze_lasting.error.Abort)
      residual

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (mac : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec moulin_core.field.F3)) (alloc.vec.Vec moulin_core.field.F3))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mac)
  | some _ =>
    let (f, s1) ← glaze_lasting.pairs.draw_p s
    let (f1, s2) ← glaze_lasting.pairs.draw_p s1
    let (f2, s3) ← glaze_lasting.pairs.draw_p s2
    let mac1 ←
      alloc.vec.Vec.push mac (Array.make 3#usize [ f, f1, f2 ] : Array
        moulin_core.field.Fp 3#usize)
    ok (cont (iter1, s3, mac1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (mac : alloc.vec.Vec moulin_core.field.F3) :
  Result (alloc.vec.Vec moulin_core.field.F3)
  := do
  loop
    (fun (iter1, s1, mac1) => setup.tie.Second.new_loop0.body iter1 s1 mac1)
    (iter, s, mac)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop1.body
  (chi : alloc.vec.Vec glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize) (all : glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Sum)
    glaze_lasting.zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) chi l
    let i ← setup.tie.HALF
    let all1 ← glaze_lasting.zq.Sum.add_small all z i
    ok (cont (iter1, all1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (chi : alloc.vec.Vec glaze_lasting.zq.Zq) (all : glaze_lasting.zq.Sum) :
  Result glaze_lasting.zq.Sum
  := do
  loop
    (fun (iter1, all1) => setup.tie.Second.new_loop1.body chi iter1 all1)
    (iter, all)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop body 3:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop2_loop0.body
  (first : setup.tie.First) (n : Std.Usize)
  (chi : alloc.vec.Vec glaze_lasting.zq.Zq) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : glaze_lasting.zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Sum)
    (setup.tie.First × glaze_lasting.zq.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, sum))
  | some l =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) chi l
    let i ← l * n
    let i1 ← i + x
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        first.omega i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let sum1 ← glaze_lasting.zq.Sum.add_small sum z i3
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop 3:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (first : setup.tie.First)
  (n : Std.Usize) (chi : alloc.vec.Vec glaze_lasting.zq.Zq) (x : Std.Usize)
  (sum : glaze_lasting.zq.Sum) :
  Result (setup.tie.First × glaze_lasting.zq.Sum)
  := do
  loop
    (fun (iter1, sum1) => setup.tie.Second.new_loop2_loop0.body first n chi x
      iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop2.body
  (n : Std.Usize) (chi : alloc.vec.Vec glaze_lasting.zq.Zq)
  (all : glaze_lasting.zq.Sum) (iter : core.ops.range.Range Std.Usize)
  (first : setup.tie.First) (joined : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.tie.First ×
    (alloc.vec.Vec glaze_lasting.zq.Zq)) (alloc.vec.Vec glaze_lasting.zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done joined)
  | some x =>
    let (first1, sum) ←
      setup.tie.Second.new_loop2_loop0
        { start := 0#usize, «end» := params.TIE_LANES } first n chi x
        glaze_lasting.zq.Sum.ZERO
    let z ← glaze_lasting.zq.Sum.reduce sum
    let z1 ← glaze_lasting.zq.Sum.reduce all
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z1
    let joined1 ← alloc.vec.Vec.push joined z2
    ok (cont (iter1, first1, joined1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop 2:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop2
  (iter : core.ops.range.Range Std.Usize) (first : setup.tie.First)
  (n : Std.Usize) (chi : alloc.vec.Vec glaze_lasting.zq.Zq)
  (all : glaze_lasting.zq.Sum) (joined : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (alloc.vec.Vec glaze_lasting.zq.Zq)
  := do
  loop
    (fun (iter1, first1, joined1) => setup.tie.Second.new_loop2.body n chi all
      iter1 first1 joined1)
    (iter, first, joined)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop body 5:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop3_loop0.body
  (gamma : alloc.vec.Vec glaze_lasting.zq.Zq) (point : glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize) («at» : glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Zq)
    glaze_lasting.zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some e =>
    let z ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul «at» point
    let i := alloc.vec.Vec.len gamma
    let i1 ← i - 1#usize
    let i2 ← i1 - e
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) gamma i2
    let at1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z z1
    ok (cont (iter1, at1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop 5:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (gamma : alloc.vec.Vec glaze_lasting.zq.Zq) (point : glaze_lasting.zq.Zq)
  («at» : glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  loop
    (fun (iter1, at1) => setup.tie.Second.new_loop3_loop0.body gamma point
      iter1 at1)
    (iter, «at»)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop body 4:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop3.body
  (set : Slice Std.Usize) (gamma : alloc.vec.Vec glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array glaze_lasting.zq.Zq 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_lasting.zq.Zq 2#usize))) (alloc.vec.Vec (Array glaze_lasting.zq.Zq
    2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let lambda ← glaze_lasting.zq.lagrange set j 0#i64
    let i ← lift (UScalar.cast .U64 j)
    let i1 ← i + 1#u64
    let point ← glaze_lasting.zq.Zq.from_u64 i1
    let i2 := alloc.vec.Vec.len gamma
    let «at» ←
      setup.tie.Second.new_loop3_loop0 { start := 0#usize, «end» := i2 } gamma
        point glaze_lasting.zq.Zq.ZERO
    let z ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul lambda point
    let z1 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z «at»
    let factors1 ←
      alloc.vec.Vec.push factors (Array.make 2#usize [ lambda, z1 ] : Array
        glaze_lasting.zq.Zq 2#usize)
    ok (cont (iter1, factors1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]: loop 4:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.new_loop3
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (gamma : alloc.vec.Vec glaze_lasting.zq.Zq)
  (factors : alloc.vec.Vec (Array glaze_lasting.zq.Zq 2#usize)) :
  Result (alloc.vec.Vec (Array glaze_lasting.zq.Zq 2#usize))
  := do
  loop
    (fun (iter1, factors1) => setup.tie.Second.new_loop3.body set gamma iter1
      factors1)
    (iter, factors)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::new]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.Second.new
  (shape : setup.shape.Shape) (first : setup.tie.First) (set : Slice Std.Usize)
  (digest : Array Std.U8 64#usize) (total : Array Std.U8 64#usize) :
  Result setup.tie.Second
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 116#u8, 111#u8, 115#u8, 115#u8,
        45#u8, 98#u8
        ]))
  let s1 ← setup.tie.tossed s digest total
  let n ← params.Form.keyed shape.form
  let (chi, s2) ← setup.tie.residues s1 params.TIE_LANES
  let (zero, s3) ← setup.tie.residues s2 n
  let i ← shape.parties - shape.threshold
  let (gamma, s4) ← setup.tie.residues s3 i
  let mac ←
    setup.tie.Second.new_loop0 { start := 0#usize, «end» := params.TIE_LANES }
      s4 (alloc.vec.Vec.new moulin_core.field.F3)
  let joined := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq n
  let all ←
    setup.tie.Second.new_loop1 { start := 0#usize, «end» := params.TIE_LANES }
      chi glaze_lasting.zq.Sum.ZERO
  let joined1 ←
    setup.tie.Second.new_loop2 { start := 0#usize, «end» := n } first n chi all
      joined
  let i1 := Slice.len set
  let factors :=
    alloc.vec.Vec.with_capacity (Array glaze_lasting.zq.Zq 2#usize) i1
  let i2 := Slice.len set
  let factors1 ←
    setup.tie.Second.new_loop3 { start := 0#usize, «end» := i2 } set gamma
      factors
  ok { chi, joined := joined1, zero, factors := factors1, mac }

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::sum]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.Second.sum
  (self : setup.tie.Second) (j : Std.Usize) (x : Slice glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  let n := alloc.vec.Vec.len self.zero
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_lasting.zq.Zq 2#usize)) self.factors j
  let z ← Array.index_usize a 0#usize
  let s := alloc.vec.Vec.deref self.joined
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_lasting.zq.Zq) x { «end» := n }
  let z1 ← glaze_lasting.zq.dot s s1
  let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_lasting.zq.Zq 2#usize)) self.factors j
  let z3 ← Array.index_usize a1 1#usize
  let s2 := alloc.vec.Vec.deref self.zero
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      glaze_lasting.zq.Zq) x { «end» := n }
  let z4 ← glaze_lasting.zq.dot s2 s3
  let z5 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z3 z4
  let shares ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z2 z5
  let s4 := alloc.vec.Vec.deref self.chi
  let i ← n + params.TIE_LANES
  let s5 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      glaze_lasting.zq.Zq) x { start := n, «end» := i }
  let z6 ← glaze_lasting.zq.dot s4 s5
  let z7 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add shares z6
  let i1 ← n + params.TIE_LANES
  let z8 ← Slice.index_usize x i1
  glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add z7 z8

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::ties]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.ties_loop0.body
  (rho : Slice glaze_lasting.zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (sum : glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Zq)
    glaze_lasting.zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let z ← Slice.index_usize rho j
    let sum1 ←
      glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign sum z
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::ties]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.ties_loop0
  (iter : core.ops.range.Range Std.Usize) (rho : Slice glaze_lasting.zq.Zq)
  (sum : glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  loop
    (fun (iter1, sum1) => setup.tie.Second.ties_loop0.body rho iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::ties]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.ties_loop1.body
  (self : setup.tie.Second) (w : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_lasting.zq.Zq)
    glaze_lasting.zq.Zq)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) self.chi l
    let i ← Slice.index_usize w l
    let z1 ← glaze_lasting.zq.Zq.from_i64 i
    let z2 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z z1
    let sum1 ←
      glaze_lasting.zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign sum z2
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::ties]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.ties_loop1
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.Second)
  (w : Slice Std.I64) (sum : glaze_lasting.zq.Zq) :
  Result glaze_lasting.zq.Zq
  := do
  loop
    (fun (iter1, sum1) => setup.tie.Second.ties_loop1.body self w iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::ties]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.Second.ties
  (self : setup.tie.Second) (rho : Slice glaze_lasting.zq.Zq)
  (w : Slice Std.I64) :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let i := Slice.len rho
  let sum ←
    setup.tie.Second.ties_loop0 { start := 0#usize, «end» := i } rho
      glaze_lasting.zq.Zq.ZERO
  let sum1 ←
    setup.tie.Second.ties_loop1 { start := 0#usize, «end» := params.TIE_LANES }
      self w sum
  let i1 ← glaze_lasting.zq.Zq.any sum1
  glaze_lasting.error.check glaze_lasting.error.Abort.Tie (i1 = 0#u64)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::element]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.element_loop0_loop0.body
  (self : setup.tie.Second) (v : alloc.vec.Vec Std.U32) (n : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.F3)) (setup.tie.Second × (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, factors))
  | some x =>
    let i ← l * n
    let i1 ← i + x
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← setup.tie.HALF
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← i3 - i5
    let omega ← moulin_core.field.Fp.from_i64 i6
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors x
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) self.mac l
    let f2 ← moulin_core.field.F3.scale f1 omega
    let f3 ← moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) factors x
    let factors1 := index_mut_back f3
    ok (cont (iter1, factors1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::element]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.element_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.Second)
  (v : alloc.vec.Vec Std.U32) (n : Std.Usize)
  (factors : alloc.vec.Vec moulin_core.field.F3) (l : Std.Usize) :
  Result (setup.tie.Second × (alloc.vec.Vec moulin_core.field.F3))
  := do
  loop
    (fun (iter1, factors1) => setup.tie.Second.element_loop0_loop0.body self v
      n l iter1 factors1)
    (iter, factors)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::element]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.Second.element_loop0.body
  (v : alloc.vec.Vec Std.U32) (w : Slice Std.I64) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.Second)
  (constant : moulin_core.field.F3)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × setup.tie.Second ×
    moulin_core.field.F3 × (alloc.vec.Vec moulin_core.field.F3))
    (setup.tie.Second × moulin_core.field.F3 × (alloc.vec.Vec
    moulin_core.field.F3)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, constant, factors))
  | some l =>
    let (self1, factors1) ←
      setup.tie.Second.element_loop0_loop0 { start := 0#usize, «end» := n }
        self v n factors l
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.F3) self1.mac l
    let i ← Slice.index_usize w l
    let f1 ← moulin_core.field.Fp.from_i64 i
    let f2 ← moulin_core.field.F3.scale f f1
    let constant1 ←
      moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub constant f2
    ok (cont (iter1, self1, constant1, factors1))

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::element]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.Second.element_loop0
  (iter : core.ops.range.Range Std.Usize) (self : setup.tie.Second)
  (v : alloc.vec.Vec Std.U32) (w : Slice Std.I64) (n : Std.Usize)
  (constant : moulin_core.field.F3)
  (factors : alloc.vec.Vec moulin_core.field.F3) :
  Result (setup.tie.Second × moulin_core.field.F3 × (alloc.vec.Vec
    moulin_core.field.F3))
  := do
  loop
    (fun (iter1, self1, constant1, factors1) =>
      setup.tie.Second.element_loop0.body v w n iter1 self1 constant1 factors1)
    (iter, self, constant, factors)

/-- [glaze_lasting_samples::setup::tie::{glaze_lasting_samples::setup::tie::Second}::element]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.Second.element
  (self : setup.tie.Second) (first : setup.tie.First)
  (row : moulin_mpc.mac.Rows) (w : Slice Std.I64) :
  Result moulin_mpc.mac.Opening
  := do
  let i := alloc.vec.Vec.len first.omega
  let n ← i / params.TIE_LANES
  let factors ←
    alloc.vec.from_elem moulin_core.field.F3.Insts.CoreCloneClone
      moulin_core.field.F3.ZERO n
  let (self1, constant, factors1) ←
    setup.tie.Second.element_loop0
      { start := 0#usize, «end» := params.TIE_LANES } self first.omega w n
      moulin_core.field.F3.ZERO factors
  let s := alloc.vec.Vec.deref self1.mac
  let factors2 ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.F3.Insts.CoreCloneClone
      factors1 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ constant ]))
  moulin_mpc.mac.Rows.combine row factors2 s1

/-- [glaze_lasting_samples::setup::tie::partner]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.partner
  (own : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast_fromBool .Usize (k >= own))
  k + i

/-- [glaze_lasting_samples::setup::tie::hashes]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.hashes_loop.body
  (pairs : glaze_lasting.pairs.Pairs) (step : Std.U8)
  (digest : Array Std.U8 64#usize) (listed : Slice Std.U8)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let h ← setup.tie.partner pairs.place k
    let s ← lift (Array.to_slice digest)
    let s1 ← lift (Array.to_slice digest)
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) sums k
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v
    let a ← samples.hash s1 pairs.place h listed s2
    let s3 ← lift (Array.to_slice a)
    let out1 ← glaze_lasting.pairs.Pairs.hand pairs h step s s3 out
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::setup::tie::hashes]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.hashes_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : glaze_lasting.pairs.Pairs)
  (step : Std.U8) (digest : Array Std.U8 64#usize) (listed : Slice Std.U8)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => setup.tie.hashes_loop.body pairs step digest listed
      sums iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::tie::hashes]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.hashes
  (pairs : glaze_lasting.pairs.Pairs) (step : Std.U8)
  (digest : Array Std.U8 64#usize) (listed : Slice Std.U8)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len sums
  let i1 ← setup.shape.TAGGED
  let i2 ← i1 * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len sums
  setup.tie.hashes_loop { start := 0#usize, «end» := i3 } pairs step digest
    listed sums out

/-- [glaze_lasting_samples::setup::tie::tagged]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.tagged_loop.body
  (pairs : glaze_lasting.pairs.Pairs) (step : Std.U8)
  (digest : Array Std.U8 64#usize) (handed : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some k =>
    let i ← setup.shape.TAGGED
    let i1 ← i * k
    let i2 ← k + 1#usize
    let i3 ← setup.shape.TAGGED
    let i4 ← i3 * i2
    let bytes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) handed { start := i1, «end» := i4 }
    let i5 ← setup.tie.partner pairs.place k
    let s ← lift (Array.to_slice digest)
    let o1 ← glaze_lasting.pairs.Pairs.handed pairs i5 step s bytes
    let b := core.option.Option.is_some o1
    ok (cont (iter1, holds && b))

/-- [glaze_lasting_samples::setup::tie::tagged]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.tagged_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : glaze_lasting.pairs.Pairs)
  (step : Std.U8) (digest : Array Std.U8 64#usize) (handed : Slice Std.U8)
  (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => setup.tie.tagged_loop.body pairs step digest handed
      iter1 holds1)
    (iter, holds)

/-- [glaze_lasting_samples::setup::tie::tagged]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.tagged
  (pairs : glaze_lasting.pairs.Pairs) (step : Std.U8)
  (digest : Array Std.U8 64#usize) (handed : Slice Std.U8) :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let i ← glaze_lasting.pairs.Pairs.len pairs
  let i1 ← i - 1#usize
  let holds ←
    setup.tie.tagged_loop { start := 0#usize, «end» := i1 } pairs step digest
      handed true
  glaze_lasting.error.check glaze_lasting.error.Abort.Tag holds

/-- [glaze_lasting_samples::setup::tie::test]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.tie.test_loop.body
  (pairs : glaze_lasting.pairs.Pairs) (digest : Array Std.U8 64#usize)
  (handed : Slice Std.U8) (listed : Slice Std.U8)
  (due : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some k =>
    let j ← setup.tie.partner pairs.place k
    let s ← lift (Array.to_slice digest)
    let i ← size * j
    let i1 ← j + 1#usize
    let i2 ← size * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listed { start := i, «end» := i2 }
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) due k
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s2 := alloc.vec.Vec.deref v
    let hash1 ← samples.hash s j pairs.place s1 s2
    let i3 ← setup.shape.TAGGED
    let i4 ← i3 * k
    let i5 ← setup.shape.TAGGED
    let i6 ← i5 * k
    let i7 ← i6 + 64#usize
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) handed { start := i4, «end» := i7 }
    let i8 ← samples.differ hash1 s3
    let off1 ← lift (off ||| i8)
    ok (cont (iter1, off1))

/-- [glaze_lasting_samples::setup::tie::test]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.tie.test_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : glaze_lasting.pairs.Pairs)
  (digest : Array Std.U8 64#usize) (handed : Slice Std.U8)
  (listed : Slice Std.U8)
  (due : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (size : Std.Usize) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => setup.tie.test_loop.body pairs digest handed listed
      due size iter1 off1)
    (iter, off)

/-- [glaze_lasting_samples::setup::tie::test]:
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
def _root_.glaze_lasting_samples.setup.tie.test
  (pairs : glaze_lasting.pairs.Pairs) (digest : Array Std.U8 64#usize)
  (handed : Slice Std.U8) (listed : Slice Std.U8)
  (due : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let i := Slice.len listed
  let i1 ← glaze_lasting.pairs.Pairs.len pairs
  let size ← i / i1
  let i2 := alloc.vec.Vec.len due
  let off ←
    setup.tie.test_loop { start := 0#usize, «end» := i2 } pairs digest handed
      listed due size 0#u64
  glaze_lasting.error.check glaze_lasting.error.Abort.Column (off = 0#u64)

end glaze_lasting_samples
