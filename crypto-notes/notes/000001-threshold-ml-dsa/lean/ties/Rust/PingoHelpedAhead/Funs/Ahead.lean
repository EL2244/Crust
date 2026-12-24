-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.PingoHelpedAhead.Funs.AheadBinary
import Rust.PingoHelpedAhead.Funs.AheadFold
import Rust.PingoHelpedAhead.Funs.AheadPowers
import Rust.PingoHelpedAhead.Funs.AheadValues
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::statement]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.statement
  (pid : Array Std.U8 64#usize) (call : ahead.Call) (party : Std.Usize)
  (series : Std.Usize) (chi : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ call.b, party ]))
  let v ← pingo.names.input pid s
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice call.hash)
  let out ← pingo.names.statement s1 call.ct call.k s2
  let a ← pingo.hash.number series
  let s3 ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
  let a1 ← lift (core.num.U16.to_le_bytes chi)
  let s4 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s4

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::depth]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.depth (self : ahead.Sizes) : Result Std.Usize := do
  let i ← self.blocks * self.attempts
  pingo.tree.depth i

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::shown]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.shown (self : ahead.Sizes) : Result Std.Usize := do
  if self.coin
  then ok ahead.fold.POINTS
  else ok pingo.params.FOLD

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::proof]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.proof
  (self : ahead.Sizes) (d : pingo.params.Derived) : Result Std.Usize := do
  let i ← ahead.Sizes.depth self
  let i1 ← 64#usize * i
  let i2 ← 32#usize + i1
  let a ← pingo.params.SIZES
  let s ← lift (Array.to_slice a)
  let i3 ← pingo.wire.masked_len s d.extra
  let i4 ← i2 + i3
  let i5 ← i4 + 2#usize
  let i6 ← ahead.Sizes.shown self
  let i7 ← 32#usize * i6
  i5 + i7

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::layout]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.layout (self : ahead.Sizes) : Result pingo.engine.Layout := do
  let i ← self.series * self.blocks
  ok { blocks := i, attempts := self.attempts }

/-- [glaze_helped::ahead::digests]: loop body 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.digests_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 64#usize * i
    let i2 ← 64#usize * i
    let i3 ← i2 + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::digests]: loop 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.digests_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => ahead.digests_loop.body bytes iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::digests]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.digests
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      count
  ahead.digests_loop { start := 0#usize, «end» := count } bytes out

/-- [glaze_helped::ahead::read_proof]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.read_proof
  (d : pingo.params.Derived) (z : ahead.Sizes) (bytes : Slice Std.U8) :
  Result (core.result.Result ahead.Proof pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let (r1, r2) ← pingo.wire.Reader.array 32#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← ahead.Sizes.depth z
    let i1 ← 64#usize * i
    let (r3, r4) ← pingo.wire.Reader.take r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a ← pingo.params.SIZES
      let s ← lift (Array.to_slice a)
      let i2 ← pingo.wire.masked_len s d.extra
      let (r5, r6) ← pingo.wire.Reader.take r4 i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a1 ← pingo.params.SIZES
        let s1 ← lift (Array.to_slice a1)
        let r7 ← pingo.wire.unpack_masked val2 s1 d.extra
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← pingo.wire.Reader.score r6
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i3 ← ahead.Sizes.shown z
            let i4 ← 32#usize * i3
            let (r10, r11) ← pingo.wire.Reader.take r9 i4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let i5 ← ahead.Sizes.shown z
              let r12 ← ahead.values.read val5 i5
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let r13 ← pingo.wire.Reader.done r11
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r13
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i6 ← ahead.Sizes.depth z
                  let v ← ahead.digests val1 i6
                  ok (core.result.Result.Ok
                    {
                      salt := val,
                      path := v,
                      masked := val3,
                      chi := val4,
                      folding := val6
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    ahead.Proof (core.convert.FromSame pingo.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ahead.Proof (core.convert.FromSame pingo.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ahead.Proof (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ahead.Proof (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ahead.Proof (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ahead.Proof (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ahead.Proof (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ahead.Proof (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::ahead::first_view]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.first_view
  (ct1 : Array Std.U8 64#usize) (call : Slice Std.U8)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice ct1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, call ]))
  let s2 ← pingo.hash.xof_two (Rust.toStr "pingo/helped-first") s1 parts
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (to_slice_mut_back s4)

/-- [glaze_helped::ahead::all_chi]: loop body 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.all_chi_loop.body
  (proofs : Slice ahead.Proof) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some a =>
    let p ← Slice.index_usize proofs a
    let all1 ← alloc.vec.Vec.push all p.chi
    ok (cont (iter1, all1))

/-- [glaze_helped::ahead::all_chi]: loop 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.all_chi_loop
  (iter : core.ops.range.Range Std.Usize) (proofs : Slice ahead.Proof)
  (all : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, all1) => ahead.all_chi_loop.body proofs iter1 all1)
    (iter, all)

/-- [glaze_helped::ahead::all_chi]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.all_chi (proofs : Slice ahead.Proof) : Result ahead.binary.Big := do
  let i := Slice.len proofs
  let all := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len proofs
  let all1 ← ahead.all_chi_loop { start := 0#usize, «end» := i1 } proofs all
  let s := alloc.vec.Vec.deref all1
  ahead.binary.Big.of_bits s

/-- [glaze_helped::ahead::{glaze_helped::ahead::View<'_0>}::form]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.View.form
  (self : ahead.View) (d : pingo.params.Derived) (z : ahead.Sizes)
  (basis : ahead.fold.Basis) (a : Std.Usize) (values : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (one : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  let proof ← Slice.index_usize self.proofs a
  let i ← Slice.index_usize self.parties a
  let «name» ← ahead.statement self.pid self.call i self.series proof.chi
  let s := alloc.vec.Vec.deref «name»
  let (_, v) ← Slice.index_usize self.twists a
  let s1 := alloc.vec.Vec.deref v
  let (i1, _) ← Slice.index_usize self.twists a
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      self.call.scores a
  let s2 := alloc.vec.Vec.deref proof.masked
  let s3 := alloc.vec.Vec.deref proof.folding
  let i3 ← ahead.Sizes.places z
  let i4 ← i3 * a
  let i5 ← ahead.Sizes.places z
  let i6 ← a + 1#usize
  let i7 ← i5 * i6
  let own ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pingo.field.Fe) values { start := i4, «end» := i7 }
  let i8 ← pingo.params.KAPPA * a
  let i9 ← a + 1#usize
  let i10 ← pingo.params.KAPPA * i9
  let kappa1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pingo.field.Fe) kappa { start := i8, «end» := i10 }
  if z.coin
  then
    let i11 ← Slice.index_usize self.parties a
    let h ← ahead.fold.start self.first self.coin i11
    let v1 ← Slice.index_usize self.second a
    let s4 := alloc.vec.Vec.deref v1
    ahead.fold.Basis.check basis d
      {
        st :=
          {
            «name» := s,
            c := self.call.c,
            rotation := s1,
            shift := i1,
            sent := i2
          },
        masked := s2,
        chi := proof.chi,
        folding := s3
      } self.coin h s4 own kappa1 one
  else
    ahead.fold.plain d
      {
        st :=
          {
            «name» := s,
            c := self.call.c,
            rotation := s1,
            shift := i1,
            sent := i2
          },
        masked := s2,
        chi := proof.chi,
        folding := s3
      } own kappa1 one

/-- [glaze_helped::ahead::{glaze_helped::ahead::View<'_0>}::apply]: loop body 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.View.apply_loop.body
  (a : Array Std.U8 64#usize) (c : ahead.Call) (i : Std.Usize)
  (s : Slice Std.Usize) (s1 : Slice ahead.Proof)
  (s2 : Slice (Std.U64 × (alloc.vec.Vec Std.I32))) (s3 : Slice pingo.field.Fe)
  (a1 : Array Std.U8 64#usize) (f : pingo.field.Fe)
  (s4 : Slice (alloc.vec.Vec pingo.field.Fe)) (d : pingo.params.Derived)
  (z : ahead.Sizes) (basis : ahead.fold.Basis) (values : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (one : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a2 =>
    let f1 ← Slice.index_usize s3 a2
    let f2 ←
      ahead.View.form
        {
          pid := a,
          call := c,
          series := i,
          parties := s,
          proofs := s1,
          twists := s2,
          weights := s3,
          first := a1,
          coin := f,
          second := s4
        } d z basis a2 values kappa one
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f2
    let out1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add out f3
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::{glaze_helped::ahead::View<'_0>}::apply]: loop 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.View.apply_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (c : ahead.Call) (i : Std.Usize) (s : Slice Std.Usize)
  (s1 : Slice ahead.Proof) (s2 : Slice (Std.U64 × (alloc.vec.Vec Std.I32)))
  (s3 : Slice pingo.field.Fe) (a1 : Array Std.U8 64#usize) (f : pingo.field.Fe)
  (s4 : Slice (alloc.vec.Vec pingo.field.Fe)) (d : pingo.params.Derived)
  (z : ahead.Sizes) (basis : ahead.fold.Basis) (values : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (one : pingo.field.Fe) (out : pingo.field.Fe)
  :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, out1) => ahead.View.apply_loop.body a c i s s1 s2 s3 a1 f s4 d
      z basis values kappa one iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::{glaze_helped::ahead::View<'_0>}::apply]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.View.apply
  (self : ahead.View) (d : pingo.params.Derived) (z : ahead.Sizes)
  (basis : ahead.fold.Basis) (values : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (one : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  let i := Slice.len self.proofs
  ahead.View.apply_loop { start := 0#usize, «end» := i } self.pid self.call
    self.series self.parties self.proofs self.twists self.weights self.first
    self.coin self.second d z basis values kappa one pingo.field.Fe.ZERO

/-- [glaze_helped::ahead::second_view]: loop body 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.second_view_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some _ =>
    let (f, s1) ← pingo.hash.field s
    let weights1 ← alloc.vec.Vec.push weights f
    ok (cont (iter1, s1, weights1))

/-- [glaze_helped::ahead::second_view]: loop 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.second_view_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, s1, weights1) => ahead.second_view_loop.body iter1 s1
      weights1)
    (iter, s, weights)

/-- [glaze_helped::ahead::second_view]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.second_view
  (first : Array Std.U8 64#usize) (z : pingo.field.Fe)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec pingo.field.Fe))
  := do
  let s ← lift (Array.to_slice first)
  let a ← pingo.field.Fe.encode z
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let s3 ← pingo.hash.xof_two (Rust.toStr "pingo/helped-second") s2 parts
  let vw := Array.repeat 64#usize 0#u8
  let i := Slice.len parts
  let i1 ← i + 1#usize
  let weights := alloc.vec.Vec.with_capacity pingo.field.Fe i1
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut vw)
  let (s5, s6) ← mldsa.keccak.Stream.squeeze s3 s4
  let i2 := Slice.len parts
  let i3 ← i2 + 1#usize
  let vw1 := to_slice_mut_back s6
  let weights1 ←
    ahead.second_view_loop { start := 0#usize, «end» := i3 } s5 weights
  ok (vw1, weights1)

/-- [glaze_helped::ahead::lock]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.lock
  (vw : Array Std.U8 64#usize) (party : Std.Usize) (key1 : pingo.field.Fe)
  (twin : ahead.binary.Big) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice vw)
  let a ← pingo.hash.number party
  let s1 ← lift (Array.to_slice a)
  let a1 ← pingo.field.Fe.encode key1
  let s2 ← lift (Array.to_slice a1)
  let a2 ← ahead.binary.Big.encode twin
  let s3 ← lift (Array.to_slice a2)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  pingo.hash.xof (Rust.toStr "pingo/helped-lock") s4

/-- [glaze_helped::ahead::last_view]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.last_view
  (vw : Array Std.U8 64#usize) (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice vw)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) sums { «end» := 32#usize }
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sums
      { start := 32#usize }
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  pingo.hash.digest (Rust.toStr "pingo/helped-sums") s3

/-- [glaze_helped::ahead::read_roots]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.read_roots
  (d : pingo.params.Derived) (z : ahead.Sizes) (bytes : Slice Std.U8) :
  Result (core.result.Result ahead.Roots pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let i ← pingo.names.kappa_len d
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice pingo.names.KAPPA_SIZES)
    let r3 ← pingo.wire.unpack_masked val s d.extra
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 ← 64#usize * z.series
      let (r4, r5) ← pingo.wire.Reader.take r2 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r6 ← pingo.wire.Reader.done r5
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ← ahead.digests val2 z.series
          ok (core.result.Result.Ok { kappa := val1, roots := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ahead.Roots (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ahead.Roots (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ahead.Roots (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ahead.Roots (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::ahead::request]: loop body 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.request_loop0.body
  (set : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize set p
    let a ← pingo.hash.number i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::request]: loop 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.request_loop0
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.request_loop0.body set iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::request]: loop body 1:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.request_loop1.body
  (signers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize signers a
    let a1 ← pingo.hash.number i
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::request]: loop 1:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.request_loop1
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.request_loop1.body signers iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::request]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.request
  (set : Slice Std.Usize) (signers : Slice Std.Usize) (s : ahead.Shape) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len set
  let i1 := Slice.len signers
  let i2 ← i + i1
  let i3 ← 2#usize * i2
  let i4 ← i3 + 7#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 := Slice.len set
  let out1 ← ahead.request_loop0 { start := 0#usize, «end» := i5 } set out
  let i6 := Slice.len signers
  let out2 ← ahead.request_loop1 { start := 0#usize, «end» := i6 } signers out1
  if s.coin
  then
    let out3 ← alloc.vec.Vec.push out2 2#u8
    let a ← pingo.hash.number s.series
    let s1 ← lift (Array.to_slice a)
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1
    let a1 ← pingo.hash.number s.blocks
    let s2 ← lift (Array.to_slice a1)
    let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s2
    let a2 ← pingo.hash.number s.attempts
    let s3 ← lift (Array.to_slice a2)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s3
  else
    let out3 ← alloc.vec.Vec.push out2 1#u8
    let a ← pingo.hash.number s.series
    let s1 ← lift (Array.to_slice a)
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1
    let a1 ← pingo.hash.number s.blocks
    let s2 ← lift (Array.to_slice a1)
    let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s2
    let a2 ← pingo.hash.number s.attempts
    let s3 ← lift (Array.to_slice a2)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s3

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::new]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.new
  (d : pingo.params.Derived) (s : ahead.Shape) : Result ahead.Sizes := do
  ok
    {
      coin := s.coin,
      series := s.series,
      blocks := s.blocks,
      attempts := s.attempts,
      holders := d.row.t,
      signers := d.row.active
    }

/-- [glaze_helped::ahead::{glaze_helped::ahead::Shape}::fine]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Shape.fine (self : ahead.Shape) : Result Bool := do
  let i ← pingo.params.MOST_ATTEMPTS
  let small : Bool ←
    if self.series < i
    then
      do
      let i1 ← pingo.params.MOST_ATTEMPTS
      if self.blocks < i1
      then let i2 ← pingo.params.MOST_ATTEMPTS
           ok (self.attempts < i2)
      else ok false
    else ok false
  if small
  then
    let i1 ← self.series * self.blocks
    let i2 ← pingo.params.MOST_ATTEMPTS
    if i1 < i2
    then
      let i3 ← self.series * self.blocks
      let i4 ← i3 * self.attempts
      if i4 > 0#usize
      then
        let i5 ← self.series * self.blocks
        let i6 ← i5 * self.attempts
        let i7 ← pingo.params.MOST_ATTEMPTS
        ok (i6 <= i7)
      else ok false
    else ok false
  else ok false

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::of_powers]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.of_powers
  (self : ahead.Sizes) (r : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  if self.coin
  then
    let i ← ahead.powers.ROUNDS
    if r <= i
    then
      let i1 ← ahead.powers.sent self.holders self.series r
      let i2 ← ahead.powers.got self.series r
      ok (i1, i2)
    else ok (0#usize, 0#usize)
  else ok (0#usize, 0#usize)

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::coin_rounds]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.coin_rounds
  (self : ahead.Sizes) (d : pingo.params.Derived) : Result Std.Usize := do
  let l ← ahead.Sizes.layout self
  let v ← pingo.engine.levels d.row l
  let i := alloc.vec.Vec.len v
  27#usize + i

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::of_coins]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.of_coins
  (self : ahead.Sizes) (d : pingo.params.Derived) (r : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let last ← ahead.Sizes.coin_rounds self d
  if r < last
  then
    let l ← ahead.Sizes.layout self
    let i ← pingo.engine.message_bits d.row l r
    let bytes ← core.num.Usize.div_ceil i 8#usize
    ok (bytes, bytes)
  else
    if r = last
    then let i ← self.holders - 1#usize
         let i1 ← 32#usize * i
         ok (i1, 32#usize)
    else ok (0#usize, 0#usize)

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::rounds]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.rounds
  (self : ahead.Sizes) (d : pingo.params.Derived) : Result Std.Usize := do
  let coins ← ahead.Sizes.coin_rounds self d
  if self.coin
  then
    let i ← ahead.powers.ROUNDS
    if coins < i
    then ahead.powers.ROUNDS
    else ok coins
  else ok coins

/-- [glaze_helped::ahead::list]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.list
  (pid : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice pid)
  let s1 ← lift (Array.to_slice digest)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  pingo.hash.digest (Rust.toStr "pingo/helped-list") s2

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::roots]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.roots
  (self : ahead.Sizes) (d : pingo.params.Derived) : Result Std.Usize := do
  let i ← pingo.names.kappa_len d
  let i1 ← 64#usize * self.series
  i + i1

/-- [glaze_helped::ahead::kappas]: loop body 1:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.kappas_loop0_loop0.body
  (roots : Slice ahead.Roots) (values : Slice pingo.field.Fe) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let r ← Slice.index_usize roots a
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        r.kappa t
    let f ← pingo.field.Fe.signed i
    let f1 ← Slice.index_usize values 0#usize
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let i1 ← pingo.params.KAPPA * a
    let i2 ← 1#usize + i1
    let i3 ← i2 + t
    let f3 ← Slice.index_usize values i3
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f2 f3
    let out1 ← alloc.vec.Vec.push out f4
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::kappas]: loop 1:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.kappas_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (roots : Slice ahead.Roots)
  (values : Slice pingo.field.Fe) (out : alloc.vec.Vec pingo.field.Fe)
  (a : Std.Usize) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.kappas_loop0_loop0.body roots values a iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::kappas]: loop body 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.kappas_loop0.body
  (roots : Slice ahead.Roots) (values : Slice pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let out1 ←
      ahead.kappas_loop0_loop0
        { start := 0#usize, «end» := pingo.params.KAPPA } roots values out a
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::kappas]: loop 0:
    Source: 'glaze/helped/src/ahead.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.kappas_loop0
  (iter : core.ops.range.Range Std.Usize) (roots : Slice ahead.Roots)
  (values : Slice pingo.field.Fe) (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.kappas_loop0.body roots values iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::kappas]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.kappas
  (roots : Slice ahead.Roots) (values : Slice pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let i := Slice.len roots
  let i1 ← pingo.params.KAPPA * i
  let out := alloc.vec.Vec.with_capacity pingo.field.Fe i1
  let i2 := Slice.len roots
  ahead.kappas_loop0 { start := 0#usize, «end» := i2 } roots values out

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::deposits]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.deposits (self : ahead.Sizes) : Result Std.Usize := do
  let i ← ahead.Sizes.of_series self
  let i1 ← i + 1#usize
  let series ← i1 + self.signers
  let i2 ← pingo.params.KAPPA * self.signers
  let i3 ← 2#usize + i2
  let i4 ← self.blocks * self.attempts
  let i5 ← series + i4
  let i6 ← self.series * i5
  let i7 ← i3 + i6
  32#usize * i7

/-- [glaze_helped::ahead::{impl core::clone::Clone for glaze_helped::ahead::Shape}::clone]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Shape.Insts.CoreCloneClone.clone
  (self : ahead.Shape) : Result ahead.Shape := do
  ok self

/-- Trait implementation: [glaze_helped::ahead::{impl core::clone::Clone for glaze_helped::ahead::Shape}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.Shape.Insts.CoreCloneClone : core.clone.Clone ahead.Shape := {
  clone := ahead.Shape.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::ahead::{impl core::marker::Copy for glaze_helped::ahead::Shape}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.Shape.Insts.CoreMarkerCopy : core.marker.Copy ahead.Shape := {
  cloneInst := ahead.Shape.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::ahead::{impl core::marker::StructuralPartialEq for glaze_helped::ahead::Shape}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq ahead.Shape := {
}

/-- [glaze_helped::ahead::{impl core::cmp::PartialEq<glaze_helped::ahead::Shape> for glaze_helped::ahead::Shape}::eq]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : ahead.Shape) (other : ahead.Shape) : Result Bool := do
  if self.coin = other.coin
  then
    if self.series = other.series
    then
      if self.blocks = other.blocks
      then ok (self.attempts = other.attempts)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_helped::ahead::{impl core::cmp::PartialEq<glaze_helped::ahead::Shape> for glaze_helped::ahead::Shape}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
impl_def ahead.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  ahead.Shape ahead.Shape := {
  eq := ahead.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    ahead.Shape.Insts.CoreCmpPartialEqShape
}

/-- [glaze_helped::ahead::{impl core::cmp::Eq for glaze_helped::ahead::Shape}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : ahead.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::ahead::{impl core::cmp::Eq for glaze_helped::ahead::Shape}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.Shape.Insts.CoreCmpEq : core.cmp.Eq ahead.Shape := {
  partialEqInst := ahead.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq := ahead.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_helped::ahead::{glaze_helped::ahead::Shape}::layout]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Shape.layout (self : ahead.Shape) : Result pingo.engine.Layout := do
  let i ← self.series * self.blocks
  ok { blocks := i, attempts := self.attempts }

/-- [glaze_helped::ahead::{impl core::clone::Clone for glaze_helped::ahead::Sizes}::clone]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.Insts.CoreCloneClone.clone
  (self : ahead.Sizes) : Result ahead.Sizes := do
  ok self

/-- Trait implementation: [glaze_helped::ahead::{impl core::clone::Clone for glaze_helped::ahead::Sizes}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.Sizes.Insts.CoreCloneClone : core.clone.Clone ahead.Sizes := {
  clone := ahead.Sizes.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::ahead::{impl core::marker::Copy for glaze_helped::ahead::Sizes}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.Sizes.Insts.CoreMarkerCopy : core.marker.Copy ahead.Sizes := {
  cloneInst := ahead.Sizes.Insts.CoreCloneClone
}

/-- [glaze_helped::ahead::{impl core::clone::Clone for glaze_helped::ahead::View<'a>}::clone]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.View.Insts.CoreCloneClone.clone
  (self : ahead.View) : Result ahead.View := do
  ok self

/-- Trait implementation: [glaze_helped::ahead::{impl core::clone::Clone for glaze_helped::ahead::View<'a>}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.View.Insts.CoreCloneClone : core.clone.Clone ahead.View := {
  clone := ahead.View.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::ahead::{impl core::marker::Copy for glaze_helped::ahead::View<'a>}]
    Source: 'glaze/helped/src/ahead.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.View.Insts.CoreMarkerCopy : core.marker.Copy ahead.View := {
  cloneInst := ahead.View.Insts.CoreCloneClone
}

end glaze_helped
