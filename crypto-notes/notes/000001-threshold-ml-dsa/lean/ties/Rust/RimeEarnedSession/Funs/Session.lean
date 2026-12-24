-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedSession.Types
import Rust.RimeEarnedSession.Funs.Process
import Rust.RimeEarnedSession.Funs.Respond
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::session::take_sum]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.take_sum
  (row : params.Row) (b : Slice Std.U8) (out : alloc.vec.Vec Std.U16) :
  Result (Bool × (alloc.vec.Vec Std.U16))
  := do
  let r ← pack.take_coarse row b
  match r with
  | core.result.Result.Ok v =>
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s
    ok (true, out1)
  | core.result.Result.Err _ => ok (false, out)

/-- [rime_earned::session::take_sums]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.take_sums_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (b : Slice Std.U8) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Bool) ((alloc.vec.Vec Std.U16) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some j =>
    let i47 ← len * j
    let i48 ← j + 1#usize
    let i49 ← len * i48
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i47, «end» := i49 }
    let (b1, out1) ←
      session.take_sum
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } s1 out
    ok (cont (iter1, out1, fine && b1))

/-- [rime_earned::session::take_sums]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.take_sums_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (b : Slice Std.U8) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U16) (fine : Bool) :
  Result ((alloc.vec.Vec Std.U16) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => session.take_sums_loop.body i k s i1 i2 i3 i4
      i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 b len iter1 out1 fine1)
    (iter, out, fine)

/-- [rime_earned::session::take_sums]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.take_sums
  (row : params.Row) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let len ← pack.coarse_len row
  let i ← params.Row.places row
  let i1 ← i * row.k
  let out := alloc.vec.Vec.with_capacity Std.U16 i1
  let (out1, fine) ←
    session.take_sums_loop { start := 0#usize, «end» := row.k } row.number
      row.kind row.set row.t row.n row.h row.b1 row.bw row.ba row.bb 
      row.l0 row.l row.ratio row.fine row.m row.hw row.ha row.hb row.cw 
      row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak
      row.squares row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1
      row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm 
      row.fe row.nc row.lv row.dl row.counts row.sizes b len out true
  if fine
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::session::message_hash]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.message_hash
  (g : group.Group) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice g.tr)
  let i := Slice.len ctx
  let i1 ← lift (UScalar.cast .U8 i)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, i1 ]))
  let v ← pack.join s s1
  let s2 := alloc.vec.Vec.deref v
  let v1 ← pack.join s2 ctx
  let s3 := alloc.vec.Vec.deref v1
  let input ← pack.join s3 msg
  let mu := Array.repeat 64#usize 0#u8
  let s4 := alloc.vec.Vec.deref input
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut mu)
  let s6 ← capped.hash.shake256 s4 s5
  ok (to_slice_mut_back s6)

/-- [rime_earned::session::ended]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.ended
  {T : Type} (S : Type) (result : core.result.Result T Abort) :
  Result (core.result.Result T (session.Stop S))
  := do
  match result with
  | core.result.Result.Ok x => ok (core.result.Result.Ok x)
  | core.result.Result.Err e =>
    ok (core.result.Result.Err (session.Stop.Ended e))

/-- [rime_earned::session::{rime_earned::session::Name}::fits]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Name.fits
  (self : session.Name) (p : process.Process) (step : Std.U8)
  (request : Slice Std.U8) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← process.Process.home p self.home self.gid self.account
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len request
    let i1 ← wire.HEAD
    if i < i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← Slice.index_usize request 0#usize
      if i2 = step
      then
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
            { start := 1#usize, «end» := wire.NAMED }
        let b ←
          Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s self.cm
        if b
        then ok (core.result.Result.Ok val)
        else ok (core.result.Result.Err Abort.Refused)
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

/-- [rime_earned::session::residue]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.residue
  (x : Std.U32) (m : Std.U32) (inverse : Std.U64) : Result Std.U16 := do
  let i ← lift (core.convert.num.FromU64U32.from x)
  let i1 ← lift (core.num.U64.wrapping_mul i inverse)
  let i2 ← i1 >>> 32#i32
  let whole ← lift (UScalar.cast .U32 i2)
  let i3 ← lift (core.num.U32.wrapping_mul whole m)
  let i4 ← lift (core.num.U32.wrapping_sub x i3)
  ok (UScalar.cast .U16 i4)

/-- [rime_earned::session::inverse]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.inverse (m : Std.U32) : Result Std.U64 := do
  let i ← 1#u64 <<< 32#i32
  let i1 ← lift (core.convert.num.FromU64U32.from m)
  let i2 ← i / i1
  i2 + 1#u64

/-- [rime_earned::session::put_padded]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.put_padded_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (x : nonce.Nonce) (low : Slice Std.U8) (top : Slice Std.U8) (wide : Std.U64)
  (other : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some p =>
    let l ←
      params.Row.steps
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } p
    let inv ← if p < 256#usize
              then ok wide
              else ok other
    let turn ← 16#u32 * l
    let i47 ← Slice.index_usize low p
    let i48 ← lift (core.convert.num.FromU32U8.from i47)
    let i49 ← view.nibble top p
    let i50 ← lift (core.convert.num.FromU32U8.from i49)
    let i51 ← lift (core.num.U32.wrapping_mul l i50)
    let pad ← lift (core.num.U32.wrapping_add i48 i51)
    let v3 := x.k
    let i52 ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        256#usize)) v3 i52
    let i53 ← p % 256#usize
    let i54 ← Array.index_usize a i53
    let i55 ← lift (core.convert.num.FromI32I16.from i54)
    let k1 ← lift (IScalar.hcast .U32 i55)
    let i56 ← lift (core.num.U32.wrapping_add k1 turn)
    let i57 ← lift (core.num.U32.wrapping_add i56 pad)
    let i58 ← session.residue i57 turn inv
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        v2 p
    let v4 := index_mut_back i58
    ok (cont (iter1, v4))

/-- [rime_earned::session::put_padded]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.put_padded_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (x : nonce.Nonce) (low : Slice Std.U8)
  (top : Slice Std.U8) (wide : Std.U64) (other : Std.U64)
  (v2 : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v3) => session.put_padded_loop.body i k s i1 i2 i3 i4 i5 i6 i7
      i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26
      i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44
      i45 i46 v v1 x low top wide other iter1 v3)
    (iter, v2)

/-- [rime_earned::session::put_padded]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.put_padded
  (row : params.Row) (x : nonce.Nonce) (low : Slice Std.U8)
  (top : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← 16#u32 * row.l0
  let wide ← session.inverse i
  let i1 ← 16#u32 * row.l
  let other ← session.inverse i1
  let i2 ← params.Row.places row
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i2
  let i3 := alloc.vec.Vec.len v
  let v1 ←
    session.put_padded_loop { start := 0#usize, «end» := i3 } row.number
      row.kind row.set row.t row.n row.h row.b1 row.bw row.ba row.bb 
      row.l0 row.l row.ratio row.fine row.m row.hw row.ha row.hb row.cw 
      row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak
      row.squares row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1
      row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm 
      row.fe row.nc row.lv row.dl row.counts row.sizes x low top wide other v
  let s := alloc.vec.Vec.deref v1
  ct.open_slice core.marker.CopyU16 s
  let s1 := alloc.vec.Vec.deref v1
  pack.put_coarse out row s1

/-- [rime_earned::session::put_refined]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.put_refined_loop.body
  (i : Std.U32) (r : Slice Std.I32) (pads : Slice Std.U8) (inv : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i1 =>
    let i2 ← Slice.index_usize r i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let i4 ← 2#u32 * i
    let i5 ← lift (core.num.U32.wrapping_add i3 i4)
    let i6 ← Slice.index_usize pads i1
    let i7 ← lift (core.convert.num.FromU32U8.from i6)
    let x ← lift (core.num.U32.wrapping_add i5 i7)
    let i8 ← session.residue x i inv
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        i1
    let v1 := index_mut_back i8
    ok (cont (iter1, v1))

/-- [rime_earned::session::put_refined]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.put_refined_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (r : Slice Std.I32)
  (pads : Slice Std.U8) (inv : Std.U64) (v : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v1) => session.put_refined_loop.body i r pads inv iter1 v1)
    (iter, v)

/-- [rime_earned::session::put_refined]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.put_refined
  (row : params.Row) (r : Slice Std.I32) (pads : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let inv ← session.inverse row.fine
  let i := Slice.len r
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  let i1 := Slice.len r
  let v1 ←
    session.put_refined_loop { start := 0#usize, «end» := i1 } row.fine r pads
      inv v
  let s := alloc.vec.Vec.deref v1
  ct.open_slice core.marker.CopyU16 s
  let s1 := alloc.vec.Vec.deref v1
  pack.put_fine out row s1

/-- [rime_earned::session::draw_all]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.draw_all_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (tk : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec nonce.Nonce)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    nonce.Nonce) × Bool) (alloc.vec.Vec nonce.Nonce))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if good
    then
      let i48 ← lift (UScalar.cast .U16 j)
      let o1 ←
        nonce.draw
          {
            row :=
              {
                number := i,
                kind := k,
                set := s,
                t := i1,
                n := i2,
                h := i3,
                b1 := i4,
                bw := i5,
                ba := i6,
                bb := i7,
                l0 := i8,
                l := i9,
                ratio := i10,
                fine := i11,
                m := i12,
                hw := i13,
                ha := i14,
                hb := i15,
                cw := i16,
                ca := i17,
                cb := i18,
                d0 := i19,
                cap := i20,
                s0 := i21,
                ng := i22,
                nk := i23,
                listed := i24,
                peak := i25,
                squares := i26,
                k := i27,
                price := i28,
                ceiling := i29,
                lm := i30,
                x1 := i31,
                x2 := i32,
                p1 := i33,
                p2 := i34,
                gam := i35,
                nb1 := i36,
                nb2 := i37,
                chi := i38,
                a1 := i39,
                a2 := i40,
                nr := i41,
                fm := i42,
                fe := i43,
                nc := i44,
                lv := i45,
                dl := i46,
                counts := v,
                sizes := v1
              },
            did := a,
            gid := a1,
            a := m,
            a1 := v2,
            pk := v3,
            tr := a2,
            low := v4,
            images := v5,
            «public» := pk,
            wide := g,
            coarse := g1,
            fine := g2,
            first := p,
            tables := t,
            admit := a3,
            moves := v6,
            «seal» := i47
          } tk i48
      match o1 with
      | none => ok (cont (iter1, out, false))
      | some x =>
        let out1 ← alloc.vec.Vec.push out x
        ok (cont (iter1, out1, true))
    else ok (cont (iter1, out, false))

/-- [rime_earned::session::draw_all]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.draw_all_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (tk : Array Std.U8 64#usize)
  (out : alloc.vec.Vec nonce.Nonce) (good : Bool) :
  Result (alloc.vec.Vec nonce.Nonce)
  := do
  loop
    (fun (iter1, out1, good1) => session.draw_all_loop.body i k s i1 i2 i3 i4
      i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 a a1 m v2 v3 a2 v4 v5 pk g g1 g2 p t a3 v6 i47
      tk iter1 out1 good1)
    (iter, out, good)

/-- [rime_earned::session::draw_all]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.draw_all
  (g : group.Group) (tk : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec nonce.Nonce)
  := do
  let out := alloc.vec.Vec.with_capacity nonce.Nonce g.row.k
  session.draw_all_loop { start := 0#usize, «end» := g.row.k } g.row.number
    g.row.kind g.row.set g.row.t g.row.n g.row.h g.row.b1 g.row.bw g.row.ba
    g.row.bb g.row.l0 g.row.l g.row.ratio g.row.fine g.row.m g.row.hw 
    g.row.ha g.row.hb g.row.cw g.row.ca g.row.cb g.row.d0 g.row.cap g.row.s0
    g.row.ng g.row.nk g.row.listed g.row.peak g.row.squares g.row.k g.row.price
    g.row.ceiling g.row.lm g.row.x1 g.row.x2 g.row.p1 g.row.p2 g.row.gam
    g.row.nb1 g.row.nb2 g.row.chi g.row.a1 g.row.a2 g.row.nr g.row.fm 
    g.row.fe g.row.nc g.row.lv g.row.dl g.row.counts g.row.sizes g.did 
    g.gid g.a g.a1 g.pk g.tr g.low g.images g.public g.wide g.coarse 
    g.fine g.first g.tables g.admit g.moves g.seal tk out true

/-- [rime_earned::session::token]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.token
  (s : signer.Signer) (fresh : Array Std.U8 48#usize) (stamp : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 116#u8, 111#u8, 107#u8, 101#u8, 110#u8 ]))
  let f ← frame.h s1
  let s2 ← lift (Array.to_slice s.g.gid)
  let f1 ← frame.Framed.part f s2
  let f2 ← frame.Framed.word f1 s.i
  let s3 ← lift (Array.to_slice fresh)
  let f3 ← frame.Framed.part f2 s3
  let f4 ← frame.Framed.part f3 stamp
  let label ← frame.Framed.secret 64#usize f4
  let a := Array.repeat 136#usize 0#u8
  let a1 := Array.repeat 1#usize a
  let block ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 1#usize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) a1
  let a2 ← signer.Signer.own s
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U8 136#usize)))
      block ()
  let s5 ← capped.hash.f a2 frame.TOKEN 0#u32 label s4
  let a3 := index_mut_back s5
  let a4 ← Array.index_usize a3 0#usize
  let s6 ← lift (Array.to_slice a4)
  capped.wipe.cut 64#usize s6 0#usize

/-- [rime_earned::session::commit_step]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.commit_step_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (places : Std.Usize) (nonces : alloc.vec.Vec nonce.Nonce)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w1 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (capped.wipe.Wiped (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i47 ← places * j
    let i48 ← j + 1#usize
    let i49 ← places * i48
    let pads ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) w
        { start := i47, «end» := i49 }
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nonce.Nonce)
        nonces j
    let i50 ← places / 2#usize
    let i51 ← i50 * j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) w1 { start := i51 }
    let out1 ←
      session.put_padded
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } n pads s1 out
    ok (cont (iter1, w, w1, out1))

/-- [rime_earned::session::commit_step]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.commit_step_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (places : Std.Usize)
  (nonces : alloc.vec.Vec nonce.Nonce)
  (w : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (w1 : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, w2, w3, out1) => session.commit_step_loop.body i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 places nonces iter1 w2 w3 out1)
    (iter, w, w1, out)

/-- [rime_earned::session::commit_step]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.commit_step
  (s : signer.Signer) (home : Array Std.U8 74#usize)
  (account : Array Std.U8 32#usize) (fresh : Array Std.U8 48#usize)
  (stamp : Slice Std.U8) (request : Slice Std.U8) :
  Result (core.result.Result (session.Committed × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← respond.still_sound s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← signer.Signer.group s
    let places ← params.Row.places s.g.row
    let tk ← session.token s fresh stamp
    let nonces ← session.draw_all g tk
    let i := alloc.vec.Vec.len nonces
    if i != s.g.row.k
    then ok (core.result.Result.Err Abort.Nobody)
    else
      let s1 ←
        lift (Array.to_slice
          (Array.make 5#usize [ 115#u8, 101#u8, 101#u8, 100#u8, 115#u8 ]))
      let f ← frame.h s1
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) tk ()
      let f1 ← frame.Framed.part f s2
      let seeds ← frame.Framed.secret 96#usize f1
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) seeds
          { «end» := view.SEED }
      let r1 ← view.low g s.i s3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) seeds
            { start := view.SEED }
        let r2 ← view.high g s.i s4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let i1 ← pack.coarse_len s.g.row
          let i2 ← s.g.row.k * i1
          let i3 ← view.PAIR + i2
          let out ← wire.reply request s5 i3
          let s6 ← lift (Array.to_slice val.cm)
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
          let s7 ← lift (Array.to_slice val1.cm)
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s7
          let out3 ←
            session.commit_step_loop { start := 0#usize, «end» := s.g.row.k }
              s.g.row.number s.g.row.kind s.g.row.set s.g.row.t s.g.row.n
              s.g.row.h s.g.row.b1 s.g.row.bw s.g.row.ba s.g.row.bb s.g.row.l0
              s.g.row.l s.g.row.ratio s.g.row.fine s.g.row.m s.g.row.hw
              s.g.row.ha s.g.row.hb s.g.row.cw s.g.row.ca s.g.row.cb 
              s.g.row.d0 s.g.row.cap s.g.row.s0 s.g.row.ng s.g.row.nk
              s.g.row.listed s.g.row.peak s.g.row.squares s.g.row.k
              s.g.row.price s.g.row.ceiling s.g.row.lm s.g.row.x1 s.g.row.x2
              s.g.row.p1 s.g.row.p2 s.g.row.gam s.g.row.nb1 s.g.row.nb2
              s.g.row.chi s.g.row.a1 s.g.row.a2 s.g.row.nr s.g.row.fm
              s.g.row.fe s.g.row.nc s.g.row.lv s.g.row.dl s.g.row.counts
              s.g.row.sizes places nonces val.pads val1.top out2
          ok (core.result.Result.Ok
            ({
               «name» := { home, gid := g.gid, account, cm := val.cm },
               second := val1.cm,
               tk := tk,
               seeds := seeds,
               fine := val1.fine,
               nonces
             }, out3))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (session.Committed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Committed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Committed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime_earned::session::{rime_earned::process::Process}::commit]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Process.commit
  (self : process.Process) (account : Array Std.U8 32#usize)
  (fresh : Array Std.U8 48#usize) (request : Slice Std.U8) :
  Result ((core.result.Result (session.Committed × (alloc.vec.Vec Std.U8))
    Abort) × process.Process)
  := do
  let i := Slice.len request
  let i1 ← wire.HEAD
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let i2 ← Slice.index_usize request 0#usize
    if i2 != wire.COMMIT
    then ok (core.result.Result.Err Abort.Refused, self)
    else
      let a := Array.repeat 48#usize 0#u8
      let s ← lift (Array.to_slice fresh)
      let s1 ← lift (Array.to_slice a)
      let b ← capped.wipe.same s s1
      if b
      then ok (core.result.Result.Err Abort.Refused, self)
      else
        let gid ← pack.digest_at request 1#usize
        let (r, self1) ← process.Process.stamp self gid account
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r1 ← process.Process.seat self1 gid
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let r2 ← process.Process.home self1 val1 gid account
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s2 := alloc.vec.Vec.deref val
              let r3 ← session.commit_step val2 val1 account fresh s2 request
              ok (r3, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (session.Committed × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
              ok (r3, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (session.Committed × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
            ok (r2, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (session.Committed × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame Abort) residual
          ok (r1, self1)

/-- [rime_earned::session::own_place]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.own_place
  (s : signer.Signer) (set : Std.U64) (named : Slice Std.U8) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let i ← params.Row.first_party s.g.row
  let own ← s.i - i
  let a ← lift (core.num.U64.to_le_bytes set)
  let i1 := Slice.len named
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := i1 }
  let b ← capped.wipe.same named s1
  if b
  then
    let b1 ← view.quorum s.g.row set
    if b1
    then
      let i2 ← set >>> own
      let i3 ← lift (i2 &&& 1#u64)
      if i3 = 0#u64
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i4 ← 1#u64 <<< own
        let i5 ← i4 - 1#u64
        let i6 ← lift (set &&& i5)
        let v ← view.members s.g.row i6
        let i7 := alloc.vec.Vec.len v
        ok (core.result.Result.Ok i7)
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::session::seated]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.seated
  (s : signer.Signer) (set : Std.U64) (mirror : Std.U64) :
  Result (core.result.Result Unit Abort)
  := do
  let i ← params.Row.first_party s.g.row
  let own ← s.i - i
  let i1 ← lift (~~~ mirror)
  if set = i1
  then
    let b ← view.quorum s.g.row set
    if b
    then
      let i2 ← set >>> own
      let i3 ← lift (i2 &&& 1#u64)
      if i3 = 1#u64
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err Abort.Fault)
    else ok (core.result.Result.Err Abort.Fault)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::session::open_tests]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.open_tests
  (d : session.Drawn) (p : process.Process) (file1 : file.File) (set : Std.U64)
  (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U16)
    × (Array Std.U8 64#usize)) Abort)
  := do
  let r ← session.Name.fits d.name p wire.OPEN request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← respond.still_sound val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b ← group.Group.sound val.g
      if b
      then
        let i ← wire.HEAD
        let i1 ← i + 64#usize
        let i2 ← params.Row.set_len val.g.row
        let list_at ← i1 + i2
        let i3 ← view.PAIR * val.g.row.t
        let «at» ← list_at + i3
        let i4 := Slice.len request
        let i5 ← pack.coarse_len val.g.row
        let i6 ← val.g.row.k * i5
        let i7 ← «at» + i6
        if i4 != i7
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
              { start := «at» }
          let r2 ← session.take_sums val.g.row s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i8 ← wire.HEAD
            let i9 ← i8 + 64#usize
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                { start := i9, «end» := list_at }
            let r3 ← session.own_place val set s1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let i10 ← view.PAIR * val2
              let own ← list_at + i10
              let i11 ← own + 64#usize
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                  { start := own, «end» := i11 }
              let b1 ←
                Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s2
                  d.name.cm
              if b1
              then ok (core.result.Result.Err Abort.Coordinator)
              else
                let i12 ← own + 64#usize
                let i13 ← own + view.PAIR
                let s3 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                    { start := i12, «end» := i13 }
                let b2 ←
                  Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s3
                    d.second
                if b2
                then ok (core.result.Result.Err Abort.Coordinator)
                else
                  let b3 ←
                    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                      file1.gid d.name.gid
                  if b3
                  then ok (core.result.Result.Err Abort.Refused)
                  else
                    let i14 ← wire.HEAD
                    let i15 ← i14 + 64#usize
                    let i16 ← wire.HEAD
                    let s4 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := i16, «end» := i15 }
                    let b4 ←
                      Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8
                        s4 file1.fd
                    if b4
                    then ok (core.result.Result.Err Abort.Refused)
                    else
                      let s5 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                          request { start := list_at, «end» := «at» }
                      let s6 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                          Std.U8) request { start := «at» }
                      let vw ← view.first val.g file1.fd set s5 s6
                      let s7 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                          request { start := list_at, «end» := «at» }
                      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
                      ok (core.result.Result.Ok (v, val1, vw))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U16) × (Array
                Std.U8 64#usize)) (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U16) × (Array Std.U8
              64#usize)) (core.convert.FromSame Abort) residual
      else ok (core.result.Result.Err Abort.Fault)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U16) × (Array Std.U8
        64#usize)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U16) × (Array Std.U8
      64#usize)) (core.convert.FromSame Abort) residual

/-- [rime_earned::session::open_step]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.open_step
  (d : session.Drawn) (p : process.Process) (file1 : file.File) (set : Std.U64)
  (request : Slice Std.U8) :
  Result ((core.result.Result (session.Opened × (alloc.vec.Vec Std.U8)) Abort)
    × process.Process)
  := do
  let r ← session.open_tests d p file1 set request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (list, sums, vw) := val
    let (r1, p1) ← process.Process.formed p d.name.gid set
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let p2 ← process.Process.raise p1 d.name.gid d.name.account
      let a := d.seeds
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := view.SEED }
      ct.open_slice core.marker.CopyU8 s
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let out ← wire.reply request s1 view.SEED
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := view.SEED }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
      let i ← lift (~~~ set)
      ok (core.result.Result.Ok
        ({ d, set, mirror := i, formed := val1, fd := file1.fd, list, sums, vw
         }, out1), p2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Opened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
      ok (r2, p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Opened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, p)

/-- [rime_earned::session::{rime_earned::session::Committed}::handle]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Committed.handle
  (self : session.Committed) : Result (Array Std.U8 64#usize) := do
  ok self.name.cm

/-- [rime_earned::session::{rime_earned::session::Committed}::account]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Committed.account
  (self : session.Committed) : Result (Array Std.U8 32#usize) := do
  ok self.name.account

/-- [rime_earned::session::{rime_earned::session::Committed}::open]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Committed.open
  (self : session.Committed) (p : process.Process)
  (account : Array Std.U8 32#usize) (file1 : file.File) (set : Std.U64)
  (request : Slice Std.U8) :
  Result ((core.result.Result (session.Opened × (alloc.vec.Vec Std.U8))
    (session.Stop session.Committed)) × process.Process)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 account
      self.name.account
  if b
  then ok (core.result.Result.Err (session.Stop.Stranger self), p)
  else
    let (r, p1) ← session.open_step self p file1 set request
    let r1 ← session.ended session.Committed r
    ok (r1, p1)

/-- [rime_earned::session::{rime_earned::session::Committed}::expire]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Committed.expire
  (self : session.Committed) (account : Array Std.U8 32#usize) :
  Result (Option session.Committed)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 account
      self.name.account
  if b
  then ok none
  else ok (some self)

/-- [rime_earned::session::refine_one]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.refine_one
  (g : group.Group) (file1 : file.File) (o : session.Opened)
  (seeds : Slice Std.U8) (base : Slice Std.U16) (j : Std.Usize) (e : Std.U16)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Option session.Kept) × session.Opened × (alloc.vec.Vec Std.U8))
  := do
  let o1 ← file.File.off file1 g e base
  let count ← params.Row.refined g.row
  let i ← lift (UScalar.cast .U16 j)
  let s := alloc.vec.Vec.deref o1.o
  let o2 ← view.places g.row o.vw seeds i base s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := o.d.tk
    let i1 ← lift (UScalar.cast .U16 j)
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        nonce.Nonce) o.d.nonces j
    let ((r, keep), n1) ← nonce.finer g a i1 n val
    if keep
    then
      let s1 := alloc.vec.Vec.deref r
      let v := o.d.fine
      let i2 ← count * j
      let i3 ← j + 1#usize
      let i4 ← count * i3
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v { start := i2, «end» := i4 }
      let out1 ← session.put_refined g.row s1 s2 out
      let v1 := index_mut_back n1
      ok (some
        { o := o1.o, places := val, sum := (alloc.vec.Vec.new Std.U16) },
        { o with d := { o.d with nonces := v1 } }, out1)
    else
      let v := index_mut_back n1
      ok (none, { o with d := { o.d with nonces := v } }, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o3 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        session.Kept residual
    ok (o3, o, out)

/-- [rime_earned::session::refine_step]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.refine_step_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 256#usize))
  (v1 : alloc.vec.Vec (Array Std.I16 512#usize))
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize)) (a2 : Array Std.I32 256#usize)
  (v3 : alloc.vec.Vec (Array Std.U32 256#usize)) (request : Slice Std.U8)
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v4 : alloc.vec.Vec Std.U64) (v5 : alloc.vec.Vec params.Size)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v6 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v7 : alloc.vec.Vec Std.U8) (a5 : Array Std.U8 64#usize)
  (v8 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a6 : admit.Admit) (v10 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (places : Std.Usize) (named : alloc.vec.Vec Bool)
  (seeds : Slice Std.U8) (base : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (o : session.Opened)
  (kept : alloc.vec.Vec (Option session.Kept)) (bits : alloc.vec.Vec Bool)
  (values : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × session.Opened ×
    (alloc.vec.Vec (Option session.Kept)) × (alloc.vec.Vec Bool) ×
    (alloc.vec.Vec Std.U8) × Std.Usize) (session.Opened × (alloc.vec.Vec
    (Option session.Kept)) × (alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (o, kept, bits, values))
  | some j =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) named j
    let (o2, values1, at1, x) ←
      if b
      then
        do
        let i48 ← Slice.index_usize request «at»
        let i49 ← «at» + 1#usize
        let i50 ← Slice.index_usize request i49
        let e ←
          lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i48, i50 ]))
        let i51 ← places * j
        let i52 ← j + 1#usize
        let i53 ← places * i52
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U16) base { start := i51, «end» := i53 }
        let (x1, o3, values2) ←
          session.refine_one
            {
              row :=
                {
                  number := i,
                  kind := k,
                  set := s,
                  t := i1,
                  n := i2,
                  h := i3,
                  b1 := i4,
                  bw := i5,
                  ba := i6,
                  bb := i7,
                  l0 := i8,
                  l := i9,
                  ratio := i10,
                  fine := i11,
                  m := i12,
                  hw := i13,
                  ha := i14,
                  hb := i15,
                  cw := i16,
                  ca := i17,
                  cb := i18,
                  d0 := i19,
                  cap := i20,
                  s0 := i21,
                  ng := i22,
                  nk := i23,
                  listed := i24,
                  peak := i25,
                  squares := i26,
                  k := i27,
                  price := i28,
                  ceiling := i29,
                  lm := i30,
                  x1 := i31,
                  x2 := i32,
                  p1 := i33,
                  p2 := i34,
                  gam := i35,
                  nb1 := i36,
                  nb2 := i37,
                  chi := i38,
                  a1 := i39,
                  a2 := i40,
                  nr := i41,
                  fm := i42,
                  fe := i43,
                  nc := i44,
                  lv := i45,
                  dl := i46,
                  counts := v4,
                  sizes := v5
                },
              did := a3,
              gid := a4,
              a := m,
              a1 := v6,
              pk := v7,
              tr := a5,
              low := v8,
              images := v9,
              «public» := pk,
              wide := g,
              coarse := g1,
              fine := g2,
              first := p,
              tables := t,
              admit := a6,
              moves := v10,
              «seal» := i47
            }
            {
              gid := a,
              fd := a1,
              dual := v,
              mu := v1,
              y := v2,
              v0 := a2,
              high := v3
            } o seeds s1 j e values
        let at2 ← «at» + 2#usize
        ok (o3, values2, at2, x1)
      else ok (o, values, «at», none)
    let b1 := core.option.Option.is_some x
    let bits1 ← alloc.vec.Vec.push bits b1
    let kept1 ← alloc.vec.Vec.push kept x
    ok (cont (iter1, o2, kept1, bits1, values1, at1))

/-- [rime_earned::session::refine_step]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.refine_step_loop
  (iter : core.ops.range.Range Std.Usize) (o : session.Opened)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 256#usize))
  (v1 : alloc.vec.Vec (Array Std.I16 512#usize))
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize)) (a2 : Array Std.I32 256#usize)
  (v3 : alloc.vec.Vec (Array Std.U32 256#usize)) (request : Slice Std.U8)
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v4 : alloc.vec.Vec Std.U64) (v5 : alloc.vec.Vec params.Size)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v6 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v7 : alloc.vec.Vec Std.U8) (a5 : Array Std.U8 64#usize)
  (v8 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a6 : admit.Admit) (v10 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (places : Std.Usize) (named : alloc.vec.Vec Bool)
  (seeds : Slice Std.U8) (base : alloc.vec.Vec Std.U16)
  (kept : alloc.vec.Vec (Option session.Kept)) (bits : alloc.vec.Vec Bool)
  (values : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (session.Opened × (alloc.vec.Vec (Option session.Kept)) ×
    (alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, o1, kept1, bits1, values1, at1) =>
      session.refine_step_loop.body a a1 v v1 v2 a2 v3 request i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v4 v5 a3 a4 m v6 v7 a5 v8 v9 pk g g1 g2 p t a6 v10
      i47 places named seeds base iter1 o1 kept1 bits1 values1 at1)
    (iter, o, kept, bits, values, «at»)

/-- [rime_earned::session::refine_step]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.refine_step
  (o : session.Opened) (p : process.Process) (file1 : file.File)
  (request : Slice Std.U8) :
  Result (core.result.Result (session.Refined × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← session.Name.fits o.d.name p wire.REFINE request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← respond.still_sound val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← session.seated val o.set o.mirror
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let g ← signer.Signer.group val
        let places ← params.Row.places val.g.row
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 
            file1.gid o.d.name.gid
        if b
        then ok (core.result.Result.Err Abort.Refused)
        else
          let b1 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 
              file1.fd o.fd
          if b1
          then ok (core.result.Result.Err Abort.Refused)
          else
            let i ← view.SEED * g.row.t
            let i1 ← wire.HEAD
            let named_at ← i1 + i
            let i2 ← view.SEED * g.row.t
            let i3 ← wire.HEAD
            let i4 ← i3 + i2
            let i5 ← pack.bits_len val.g.row.k
            let offsets_at ← i4 + i5
            let i6 := Slice.len request
            if i6 < offsets_at
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                  { start := named_at, «end» := offsets_at }
              let r3 ← pack.take_bits s val.g.row.k
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let i7 := Slice.len request
                let s1 := alloc.vec.Vec.deref val1
                let i8 ← pack.ones s1
                let i9 ← 2#usize * i8
                let i10 ← offsets_at + i9
                if i7 != i10
                then ok (core.result.Result.Err Abort.Malformed)
                else
                  let i11 ← wire.HEAD
                  let seeds ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                      request { start := i11, «end» := named_at }
                  let v ← view.members g.row o.set
                  let s2 := alloc.vec.Vec.deref v
                  let s3 := alloc.vec.Vec.deref o.list
                  let s4 := alloc.vec.Vec.deref o.sums
                  let r4 ← view.unpadded g s2 s3 seeds s4
                  let r5 ← session.relayed r4
                  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
                  match cf4 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let (o1, kept, bits, values) ←
                      session.refine_step_loop
                        { start := 0#usize, «end» := val.g.row.k } o 
                        file1.gid file1.fd file1.dual file1.mu file1.y 
                        file1.v0 file1.high request g.row.number g.row.kind
                        g.row.set g.row.t g.row.n g.row.h g.row.b1 g.row.bw
                        g.row.ba g.row.bb g.row.l0 g.row.l g.row.ratio
                        g.row.fine g.row.m g.row.hw g.row.ha g.row.hb 
                        g.row.cw g.row.ca g.row.cb g.row.d0 g.row.cap 
                        g.row.s0 g.row.ng g.row.nk g.row.listed g.row.peak
                        g.row.squares g.row.k g.row.price g.row.ceiling
                        g.row.lm g.row.x1 g.row.x2 g.row.p1 g.row.p2 
                        g.row.gam g.row.nb1 g.row.nb2 g.row.chi g.row.a1
                        g.row.a2 g.row.nr g.row.fm g.row.fe g.row.nc 
                        g.row.lv g.row.dl g.row.counts g.row.sizes g.did 
                        g.gid g.a g.a1 g.pk g.tr g.low g.images g.public 
                        g.wide g.coarse g.fine g.first g.tables g.admit 
                        g.moves g.seal places val1 seeds val2
                        (alloc.vec.Vec.new (Option session.Kept))
                        (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new Std.U8)
                        offsets_at
                    let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                    let out ← wire.reply request s5 0#usize
                    let s6 := alloc.vec.Vec.deref bits
                    let out1 ← pack.put_bits out s6
                    let s7 := alloc.vec.Vec.deref values
                    let out2 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1
                        s7
                    let s8 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := named_at, «end» := offsets_at }
                    let s9 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                        request { start := offsets_at }
                    let vw ← view.second g.row o1.vw seeds s8 s9
                    ok (core.result.Result.Ok
                      ({
                         d := o1.d,
                         set := o1.set,
                         mirror := o1.mirror,
                         formed := o1.formed,
                         list := o1.list,
                         base := val2,
                         kept,
                         vw
                       }, out2))
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (session.Refined × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (session.Refined × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Refined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Refined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Refined × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::session::{rime_earned::session::Opened}::handle]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Opened.handle
  (self : session.Opened) : Result (Array Std.U8 64#usize) := do
  ok self.d.name.cm

/-- [rime_earned::session::{rime_earned::session::Opened}::account]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Opened.account
  (self : session.Opened) : Result (Array Std.U8 32#usize) := do
  ok self.d.name.account

/-- [rime_earned::session::{rime_earned::session::Opened}::file]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Opened.file
  (self : session.Opened) : Result (Array Std.U8 64#usize) := do
  ok self.fd

/-- [rime_earned::session::{rime_earned::session::Opened}::refine]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Opened.refine
  (self : session.Opened) (p : process.Process)
  (account : Array Std.U8 32#usize) (file1 : file.File)
  (request : Slice Std.U8) :
  Result (core.result.Result (session.Refined × (alloc.vec.Vec Std.U8))
    (session.Stop session.Opened))
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 account
      self.d.name.account
  if b
  then ok (core.result.Result.Err (session.Stop.Stranger self))
  else
    let r ← session.refine_step self p file1 request
    session.ended session.Opened r

/-- [rime_earned::session::{rime_earned::session::Opened}::expire]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Opened.expire
  (self : session.Opened) (account : Array Std.U8 32#usize) :
  Result (Option session.Opened)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 account
      self.d.name.account
  if b
  then ok none
  else ok (some self)

/-- [rime_earned::session::enliven]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.enliven
  (row : params.Row) (kept : Option session.Kept) (b : Slice Std.U8) :
  Result (core.result.Result session.Kept Abort)
  := do
  let r ← pack.take_fine row b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match kept with
    | none => ok (core.result.Result.Err Abort.Refused)
    | some x => ok (core.result.Result.Ok { x with sum := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      session.Kept (core.convert.FromSame Abort) residual

/-- [rime_earned::session::keep_live]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.keep_live_loop.body
  (row : params.Row) (live : Slice Bool) (sums : Slice Std.U8)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice (Option session.Kept)) («at» : Std.Usize)
  (result : core.result.Result Unit Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    session.Kept)) × Std.Usize × (core.result.Result Unit Abort))
    ((core.result.Result Unit Abort) × (Slice (Option session.Kept))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, kept))
  | some j =>
    let (o1, index_mut_back) ← Slice.index_mut_usize kept j
    let (x, o2) := core.option.Option.take o1
    let b ← Slice.index_usize live j
    if b
    then
      let i ← «at» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) sums
          { start := «at», «end» := i }
      let r ← session.enliven row x s
      let (kept1, result1) ←
        match r with
        | core.result.Result.Ok y =>
          do
          let kept2 := index_mut_back o2
          let (o3, index_mut_back1) ← Slice.index_mut_usize kept2 j
          let kept3 := index_mut_back1 o3
          let s1 ← Slice.update kept3 j (some y)
          ok (s1, result)
        | core.result.Result.Err e =>
          let s1 := index_mut_back o2
          ok (s1, core.result.Result.Err e)
      let at1 ← «at» + len
      ok (cont (iter1, kept1, at1, result1))
    else let s := index_mut_back o2
         ok (cont (iter1, s, «at», result))

/-- [rime_earned::session::keep_live]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.keep_live_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (kept : Slice (Option session.Kept)) (live : Slice Bool)
  (sums : Slice Std.U8) (len : Std.Usize) («at» : Std.Usize)
  (result : core.result.Result Unit Abort) :
  Result ((core.result.Result Unit Abort) × (Slice (Option session.Kept)))
  := do
  loop
    (fun (iter1, kept1, at1, result1) => session.keep_live_loop.body row live
      sums len iter1 kept1 at1 result1)
    (iter, kept, «at», result)

/-- [rime_earned::session::keep_live]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.keep_live
  (row : params.Row) (kept : Slice (Option session.Kept)) (live : Slice Bool)
  (sums : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice (Option session.Kept)))
  := do
  let len ← pack.fine_len row
  let i := Slice.len kept
  session.keep_live_loop { start := 0#usize, «end» := i } row kept live sums
    len 0#usize (core.result.Result.Ok ())

/-- [rime_earned::session::reveal_step]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.reveal_step
  (r : session.Refined) (p : process.Process) (gid : Array Std.U8 64#usize)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) (request : Slice Std.U8) :
  Result (core.result.Result (session.Revealed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r1 ← session.Name.fits r.d.name p wire.REVEAL request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r2 ← respond.still_sound val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r3 ← session.seated val r.set r.mirror
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← pack.bits_len val.g.row.k
        let i1 ← wire.HEAD
        let sums_at ← i1 + i
        let i2 := Slice.len request
        if i2 < sums_at
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i3 ← wire.HEAD
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
              { start := i3, «end» := sums_at }
          let r4 ← pack.take_bits s val.g.row.k
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i4 ← pack.fine_len val.g.row
            let s1 := alloc.vec.Vec.deref val1
            let i5 ← pack.ones s1
            let i6 ← i4 * i5
            let ctx_at ← sums_at + i6
            let i7 := Slice.len request
            if i7 <= ctx_at
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let i8 := Slice.len request
              let i9 ← i8 - ctx_at
              let i10 ← i9 - 1#usize
              let i11 ← Slice.index_usize request ctx_at
              let i12 ← lift (core.convert.num.FromUsizeU8.from i11)
              if i10 < i12
              then ok (core.result.Result.Err Abort.Malformed)
              else
                let (s2, deref_mut_back) ←
                  lift (alloc.vec.Vec.deref_mut r.kept)
                let s3 := alloc.vec.Vec.deref val1
                let s4 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                    { start := sums_at, «end» := ctx_at }
                let (r5, s5) ← session.keep_live val.g.row s2 s3 s4
                let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf4 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let i13 ← ctx_at + 1#usize
                  let i14 ← Slice.index_usize request ctx_at
                  let i15 ← lift (core.convert.num.FromUsizeU8.from i14)
                  let msg_at ← i13 + i15
                  let b ←
                    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                      gid r.d.name.gid
                  if b
                  then ok (core.result.Result.Err Abort.Refused)
                  else
                    let i16 ← ctx_at + 1#usize
                    let s6 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                        request { start := i16, «end» := msg_at }
                    let b1 ← capped.wipe.same s6 ctx
                    if b1
                    then
                      let s7 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                          Std.U8) request { start := msg_at }
                      let b2 ← capped.wipe.same s7 msg
                      if b2
                      then
                        let mu ← session.message_hash val.g ctx msg
                        let i17 ← wire.HEAD
                        let s8 ←
                          core.slice.index.Slice.index
                            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                            request { start := i17, «end» := sums_at }
                        let s9 ←
                          core.slice.index.Slice.index
                            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                            request { start := sums_at, «end» := ctx_at }
                        let a ← view.third val.g.row r.vw mu s8 s9
                        let i18 ← params.Row.tag_len val.g.row
                        let i19 ← i18 * val.g.row.t
                        let v := alloc.vec.Vec.with_capacity Std.U8 i19
                        let tags ←
                          capped.wipe.Wiped.new
                            (alloc.vec.Vec.Insts.ZeroizeZeroize
                            (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) v
                        let v1 ← respond.put_tags val r.set a tags
                        let r6 ← respond.still_sound val
                        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
                        match cf5 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let a1 := r.d.seeds
                          let s10 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFromUsizeSlice
                              Std.U8)) a1 { start := view.SEED }
                          ct.open_slice core.marker.CopyU8 s10
                          let s11 ←
                            lift (Array.to_slice (Std.Array.empty Std.U8))
                          let i20 := alloc.vec.Vec.len v1
                          let i21 ← view.SEED + i20
                          let out ← wire.reply request s11 i21
                          let s12 ←
                            core.array.Array.index (core.ops.index.IndexSlice
                              (core.slice.index.SliceIndexRangeFromUsizeSlice
                              Std.U8)) a1 { start := view.SEED }
                          let out1 ←
                            alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                              out s12
                          let s13 := alloc.vec.Vec.deref v1
                          let out2 ←
                            alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                              out1 s13
                          let v2 := deref_mut_back s5
                          ok (core.result.Result.Ok
                            ({ r := { r with kept := v2, vw := a }, mu },
                            out2))
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            (session.Revealed × (alloc.vec.Vec Std.U8))
                            (core.convert.FromSame Abort) residual
                      else ok (core.result.Result.Err Abort.Refused)
                    else ok (core.result.Result.Err Abort.Refused)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (session.Revealed × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (session.Revealed × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::session::{rime_earned::session::Refined}::handle]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Refined.handle
  (self : session.Refined) : Result (Array Std.U8 64#usize) := do
  ok self.d.name.cm

/-- [rime_earned::session::{rime_earned::session::Refined}::account]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Refined.account
  (self : session.Refined) : Result (Array Std.U8 32#usize) := do
  ok self.d.name.account

/-- [rime_earned::session::{rime_earned::session::Refined}::signers]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Refined.signers (self : session.Refined) : Result Std.U64 := do
  ok self.set

/-- [rime_earned::session::{rime_earned::session::Refined}::reveal]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Refined.reveal
  (self : session.Refined) (p : process.Process)
  (account : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) (request : Slice Std.U8) :
  Result (core.result.Result (session.Revealed × (alloc.vec.Vec Std.U8))
    (session.Stop session.Refined))
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 account
      self.d.name.account
  if b
  then ok (core.result.Result.Err (session.Stop.Stranger self))
  else
    let r ← session.reveal_step self p gid ctx msg request
    session.ended session.Refined r

/-- [rime_earned::session::{rime_earned::session::Refined}::expire]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Refined.expire
  (self : session.Refined) (account : Array Std.U8 32#usize) :
  Result (Option session.Refined)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 account
      self.d.name.account
  if b
  then ok none
  else ok (some self)

/-- [rime_earned::session::flag]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.flag
  (g : group.Group) (v : session.Revealed) (highs : view.Highs)
  (seeds : Slice Std.U8) (j : Std.Usize) (x : session.Kept) :
  Result (Option session.Ready)
  := do
  let nonce1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nonce.Nonce)
      v.r.d.nonces j
  let count ← params.Row.refined g.row
  let places ← params.Row.places g.row
  let i ← places * j
  let i1 ← j + 1#usize
  let i2 ← places * i1
  let base ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      v.r.base { start := i, «end» := i2 }
  let i3 ← places * j
  let i4 ← j + 1#usize
  let i5 ← places * i4
  let top ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      highs.top { start := i3, «end» := i5 }
  let s := alloc.vec.Vec.deref x.sum
  let i6 ← count * j
  let i7 ← j + 1#usize
  let i8 ← count * i7
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)
      highs.fine { start := i6, «end» := i8 }
  let s2 := alloc.vec.Vec.deref x.o
  let a ← pick.point g.row base top s s1 x.places s2
  let a1 ← pick.label v.r.vw seeds j
  let s3 := alloc.vec.Vec.deref a
  let o ← pick.pick g v.mu a1 s3 x.places
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← admit.Admit.admits g.admit g.tables val.fit.spec x.places
    if b
    then
      let v1 := v.r.formed.rest
      let s4 := alloc.vec.Vec.deref v1
      let v2 := nonce1.y
      let s5 := alloc.vec.Vec.deref v2
      let v3 := nonce1.n
      let s6 := alloc.vec.Vec.deref v3
      let e ← test.exponent g.row s4 val.fit.c s5 s6 x.places
      let a2 := v.r.d.tk
      let i9 ← lift (UScalar.cast .U16 j)
      let w ← frame.bytes a2 frame.COIN i9 0#u16 0#u8 12#usize
      let s7 := alloc.vec.Vec.deref w
      let b1 ← test.accept e s7
      let b2 ← ct.open core.core.marker.CopyBool b1
      if b2
      then
        let s8 := alloc.vec.Vec.deref v2
        let v4 ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
            core.clone.CloneI32) s8
        let w1 ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
            I32.Insts.ZeroizeDefaultIsZeroes))) v4
        ok (some { y := w1, c := val.fit.c, ctilde := val.ctilde })
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      session.Ready residual

/-- [rime_earned::session::sign_step]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.sign_step_loop.body
  (n : session.Name) (a : Array Std.U8 64#usize)
  (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 96#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec nonce.Nonce) (i : Std.U64) (i1 : Std.U64)
  (f : signer.Formed) (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec (Option session.Kept)) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i2 : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U64) (i9 : Std.U64) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.U32) (i13 : Std.U32) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.Usize) (i17 : Std.Usize) (i18 : Std.U64)
  (i19 : Std.U64) (i20 : Std.U64) (i21 : Std.U32) (i22 : Std.U32)
  (i23 : Std.U32) (i24 : Std.Usize) (i25 : Std.Usize) (i26 : Std.Usize)
  (i27 : Std.U32) (i28 : Std.U32) (i29 : Std.Usize) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U64) (i37 : Std.U64) (i38 : Std.U32)
  (i39 : Std.U32) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U64) (i44 : Std.U64) (i45 : Std.U32) (i46 : Std.U64)
  (i47 : Std.U64) (i48 : Std.U64) (v4 : alloc.vec.Vec Std.U64)
  (v5 : alloc.vec.Vec params.Size) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v6 : alloc.vec.Vec (Array Std.U32 256#usize)) (v7 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a6 : admit.Admit) (v10 : alloc.vec.Vec Std.U16)
  (i49 : Std.U64) (seeds : Slice Std.U8) (highs : view.Highs)
  (iter : core.ops.range.Range Std.Usize)
  (ready : alloc.vec.Vec (Option session.Ready)) (flags : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option session.Ready)) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec (Option
    session.Ready)) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ready, flags))
  | some j =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        session.Kept)) v3 j
    let x ←
      match o1 with
      | none => ok none
      | some x1 =>
        session.flag
          {
            row :=
              {
                number := i2,
                kind := k,
                set := s,
                t := i3,
                n := i4,
                h := i5,
                b1 := i6,
                bw := i7,
                ba := i8,
                bb := i9,
                l0 := i10,
                l := i11,
                ratio := i12,
                fine := i13,
                m := i14,
                hw := i15,
                ha := i16,
                hb := i17,
                cw := i18,
                ca := i19,
                cb := i20,
                d0 := i21,
                cap := i22,
                s0 := i23,
                ng := i24,
                nk := i25,
                listed := i26,
                peak := i27,
                squares := i28,
                k := i29,
                price := i30,
                ceiling := i31,
                lm := i32,
                x1 := i33,
                x2 := i34,
                p1 := i35,
                p2 := i36,
                gam := i37,
                nb1 := i38,
                nb2 := i39,
                chi := i40,
                a1 := i41,
                a2 := i42,
                nr := i43,
                fm := i44,
                fe := i45,
                nc := i46,
                lv := i47,
                dl := i48,
                counts := v4,
                sizes := v5
              },
            did := a3,
            gid := a4,
            a := m,
            a1 := v6,
            pk := v7,
            tr := a5,
            low := v8,
            images := v9,
            «public» := pk,
            wide := g,
            coarse := g1,
            fine := g2,
            first := p,
            tables := t,
            admit := a6,
            moves := v10,
            «seal» := i49
          }
          {
            r :=
              {
                d :=
                  {
                    «name» := n,
                    second := a,
                    tk := w,
                    seeds := w1,
                    fine := w2,
                    nonces := v
                  },
                set := i,
                mirror := i1,
                formed := f,
                list := v1,
                base := v2,
                kept := v3,
                vw := a1
              },
            mu := a2
          } highs seeds j x1
    let b := core.option.Option.is_some x
    let flags1 ← alloc.vec.Vec.push flags b
    let ready1 ← alloc.vec.Vec.push ready x
    ok (cont (iter1, ready1, flags1))

/-- [rime_earned::session::sign_step]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.sign_step_loop
  (iter : core.ops.range.Range Std.Usize) (n : session.Name)
  (a : Array Std.U8 64#usize) (w : capped.wipe.Wiped (Array Std.U8 64#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 96#usize))
  (w2 : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec nonce.Nonce) (i : Std.U64) (i1 : Std.U64)
  (f : signer.Formed) (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U16)
  (v3 : alloc.vec.Vec (Option session.Kept)) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i2 : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U64) (i9 : Std.U64) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.U32) (i13 : Std.U32) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.Usize) (i17 : Std.Usize) (i18 : Std.U64)
  (i19 : Std.U64) (i20 : Std.U64) (i21 : Std.U32) (i22 : Std.U32)
  (i23 : Std.U32) (i24 : Std.Usize) (i25 : Std.Usize) (i26 : Std.Usize)
  (i27 : Std.U32) (i28 : Std.U32) (i29 : Std.Usize) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U64) (i37 : Std.U64) (i38 : Std.U32)
  (i39 : Std.U32) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U64) (i44 : Std.U64) (i45 : Std.U32) (i46 : Std.U64)
  (i47 : Std.U64) (i48 : Std.U64) (v4 : alloc.vec.Vec Std.U64)
  (v5 : alloc.vec.Vec params.Size) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v6 : alloc.vec.Vec (Array Std.U32 256#usize)) (v7 : alloc.vec.Vec Std.U8)
  (a5 : Array Std.U8 64#usize) (v8 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v9 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a6 : admit.Admit) (v10 : alloc.vec.Vec Std.U16)
  (i49 : Std.U64) (seeds : Slice Std.U8) (highs : view.Highs)
  (ready : alloc.vec.Vec (Option session.Ready)) (flags : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec (Option session.Ready)) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, ready1, flags1) => session.sign_step_loop.body n a w w1 w2 v i
      i1 f v1 v2 v3 a1 a2 i2 k s i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15
      i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33
      i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45 i46 i47 i48 v4 v5 a3 a4 m
      v6 v7 a5 v8 v9 pk g g1 g2 p t a6 v10 i49 seeds highs iter1 ready1 flags1)
    (iter, ready, flags)

/-- [rime_earned::session::sign_step]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.sign_step
  (v : session.Revealed) (p : process.Process) (request : Slice Std.U8) :
  Result (core.result.Result (session.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← session.Name.fits v.r.d.name p wire.SIGN request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← respond.still_sound val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← session.seated val v.r.set v.r.mirror
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← view.SEED * val.g.row.t
        let i1 ← wire.HEAD
        let tags_at ← i1 + i
        let i2 := Slice.len request
        let i3 ← params.Row.tag_len val.g.row
        let i4 ← val.g.row.t - 1#usize
        let i5 ← i3 * i4
        let i6 ← tags_at + i5
        if i2 != i6
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i7 ← wire.HEAD
          let seeds ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
              { start := i7, «end» := tags_at }
          let v1 ← view.members val.g.row v.r.set
          let s := alloc.vec.Vec.deref v1
          let s1 := alloc.vec.Vec.deref v.r.list
          let r3 ← view.highs val.g s s1 seeds
          let r4 ← session.relayed r3
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
                { start := tags_at }
            let tagged ← respond.tagged val v.r.set v.r.vw s2
            let r5 ← respond.still_sound val
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              if tagged
              then
                let (ready, flags) ←
                  session.sign_step_loop
                    { start := 0#usize, «end» := val.g.row.k } v.r.d.name
                    v.r.d.second v.r.d.tk v.r.d.seeds v.r.d.fine v.r.d.nonces
                    v.r.set v.r.mirror v.r.formed v.r.list v.r.base v.r.kept
                    v.r.vw v.mu val.g.row.number val.g.row.kind val.g.row.set
                    val.g.row.t val.g.row.n val.g.row.h val.g.row.b1
                    val.g.row.bw val.g.row.ba val.g.row.bb val.g.row.l0
                    val.g.row.l val.g.row.ratio val.g.row.fine val.g.row.m
                    val.g.row.hw val.g.row.ha val.g.row.hb val.g.row.cw
                    val.g.row.ca val.g.row.cb val.g.row.d0 val.g.row.cap
                    val.g.row.s0 val.g.row.ng val.g.row.nk val.g.row.listed
                    val.g.row.peak val.g.row.squares val.g.row.k
                    val.g.row.price val.g.row.ceiling val.g.row.lm val.g.row.x1
                    val.g.row.x2 val.g.row.p1 val.g.row.p2 val.g.row.gam
                    val.g.row.nb1 val.g.row.nb2 val.g.row.chi val.g.row.a1
                    val.g.row.a2 val.g.row.nr val.g.row.fm val.g.row.fe
                    val.g.row.nc val.g.row.lv val.g.row.dl val.g.row.counts
                    val.g.row.sizes val.g.did val.g.gid val.g.a val.g.a1
                    val.g.pk val.g.tr val.g.low val.g.images val.g.public
                    val.g.wide val.g.coarse val.g.fine val.g.first val.g.tables
                    val.g.admit val.g.moves val.g.seal seeds val1
                    (alloc.vec.Vec.new (Option session.Ready))
                    (alloc.vec.Vec.new Bool)
                let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                let out ← wire.reply request s3 0#usize
                let s4 := alloc.vec.Vec.deref flags
                let out1 ← pack.put_bits out s4
                ok (core.result.Result.Ok
                  ({
                     «name» := v.r.d.name,
                     set := v.r.set,
                     mirror := v.r.mirror,
                     answer := v.r.formed.answer,
                     vw := v.r.vw,
                     ready,
                     given := 0#usize
                   }, out1))
              else ok (core.result.Result.Err Abort.Nobody)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (session.Flagged × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime_earned::session::{rime_earned::session::Revealed}::handle]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Revealed.handle
  (self : session.Revealed) : Result (Array Std.U8 64#usize) := do
  ok self.r.d.name.cm

/-- [rime_earned::session::{rime_earned::session::Revealed}::account]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Revealed.account
  (self : session.Revealed) : Result (Array Std.U8 32#usize) := do
  ok self.r.d.name.account

/-- [rime_earned::session::{rime_earned::session::Revealed}::sign]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Revealed.sign
  (self : session.Revealed) (p : process.Process)
  (account : Array Std.U8 32#usize) (request : Slice Std.U8) :
  Result (core.result.Result (session.Flagged × (alloc.vec.Vec Std.U8))
    (session.Stop session.Revealed))
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 account
      self.r.d.name.account
  if b
  then ok (core.result.Result.Err (session.Stop.Stranger self))
  else
    let r ← session.sign_step self p request
    session.ended session.Revealed r

/-- [rime_earned::session::{rime_earned::session::Revealed}::expire]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Revealed.expire
  (self : session.Revealed) (account : Array Std.U8 32#usize) :
  Result (Option session.Revealed)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 account
      self.r.d.name.account
  if b
  then ok none
  else ok (some self)

/-- [rime_earned::session::take_list]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.take_list_loop.body
  (b : Slice Std.U8) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (fine : Bool) (least : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool × Std.Usize) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some a =>
    let i ← 2#usize * a
    let i1 ← Slice.index_usize b i
    let i2 ← 2#usize * a
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize b i3
    let i5 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i1, i4 ]))
    let j ← lift (core.convert.num.FromUsizeU16.from i5)
    let b1 ← if least <= j
             then ok (j < k)
             else ok false
    let least1 ← j + 1#usize
    let out1 ← alloc.vec.Vec.push out j
    ok (cont (iter1, out1, fine && b1, least1))

/-- [rime_earned::session::take_list]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.take_list_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (k : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (fine : Bool) (least : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1, least1) => session.take_list_loop.body b k iter1
      out1 fine1 least1)
    (iter, out, fine, least)

/-- [rime_earned::session::take_list]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.take_list
  (b : Slice Std.U8) (k : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let i := Slice.len b
  let i1 ← 2#usize * k
  if i > i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len b
    let i3 ← i2 % 2#usize
    let fine : Bool ←
      if i3 = 0#usize
      then do
           let b1 ← core.slice.Slice.is_empty b
           ok (¬ b1)
      else ok false
    let i4 := Slice.len b
    let i5 ← i4 / 2#usize
    let (out, fine1) ←
      session.take_list_loop { start := 0#usize, «end» := i5 } b k
        (alloc.vec.Vec.new Std.Usize) fine 0#usize
    if fine1
    then ok (core.result.Result.Ok out)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::session::flagged]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.flagged_loop.body
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some a =>
    let i ← Slice.index_usize list a
    let o1 ← Slice.index_usize ready i
    let b := core.option.Option.is_some o1
    let i1 ← lift (core.convert.num.FromUsizeBool.from b)
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [rime_earned::session::flagged]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.flagged_loop
  (iter : core.ops.range.Range Std.Usize)
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => session.flagged_loop.body ready list iter1 count1)
    (iter, count)

/-- [rime_earned::session::flagged]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.flagged
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len list
  session.flagged_loop { start := 0#usize, «end» := i } ready list 0#usize

/-- [rime_earned::session::picks]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.picks_loop.body
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize list a
    let o1 ← Slice.index_usize ready i
    match o1 with
    | none => ok (cont (iter1, out))
    | some x =>
      let s := alloc.vec.Vec.deref x.ctilde
      let out1 ← wire.put_pick s x.c out
      ok (cont (iter1, out1))

/-- [rime_earned::session::picks]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.picks_loop
  (iter : core.ops.range.Range Std.Usize)
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => session.picks_loop.body ready list iter1 out1)
    (iter, out)

/-- [rime_earned::session::picks]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.picks
  (ready : Slice (Option session.Ready)) (list : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len list
  session.picks_loop { start := 0#usize, «end» := i } ready list
    (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::session::responses]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.responses
  (f : session.Flagged) (p : process.Process) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let r ← session.Name.fits f.name p wire.RESPOND request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← respond.still_sound val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← session.seated val f.set f.mirror
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i ← wire.HEAD
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
            { start := i }
        let r3 ← session.take_list s val.g.row.k
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 := alloc.vec.Vec.deref f.ready
          let s2 := alloc.vec.Vec.deref val1
          let i1 ← session.flagged s1 s2
          let i2 := alloc.vec.Vec.len val1
          if i1 != i2
          then ok (core.result.Result.Err Abort.Refused)
          else
            let i3 := alloc.vec.Vec.len val1
            let i4 ← f.given + i3
            if i4 > params.RESPONSES
            then ok (core.result.Result.Err Abort.Refused)
            else
              let s3 := alloc.vec.Vec.deref f.ready
              let s4 := alloc.vec.Vec.deref val1
              let v ← session.picks s3 s4
              let s5 := alloc.vec.Vec.deref v
              let i5 := alloc.vec.Vec.len val1
              let i6 ← respond.room val.g.row i5
              let out ← wire.reply request s5 i6
              let v1 := f.answer
              let s6 := alloc.vec.Vec.deref v1
              let s7 := alloc.vec.Vec.deref f.ready
              let s8 := alloc.vec.Vec.deref val1
              let (r4, out1) ←
                respond.put_responses val f.set f.mirror f.vw s6 s7 s8 out
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (val1, out1))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [rime_earned::session::respond_step]: loop body 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop_body]
def _root_.rime_earned.session.respond_step_loop.body
  (list : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option session.Ready)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option session.Ready))) (alloc.vec.Vec (Option session.Ready)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list a
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        session.Ready)) v i
    let (_, o2) := core.option.Option.take o1
    let v1 := index_mut_back o2
    ok (cont (iter1, v1))

/-- [rime_earned::session::respond_step]: loop 0:
    Source: 'rime-earned/src/session.rs' -/
@[rust_loop]
def _root_.rime_earned.session.respond_step_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option session.Ready)) (list : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (Option session.Ready))
  := do
  loop
    (fun (iter1, v1) => session.respond_step_loop.body list iter1 v1)
    (iter, v)

/-- [rime_earned::session::respond_step]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.respond_step
  (f : session.Flagged) (p : process.Process) (request : Slice Std.U8) :
  Result ((core.result.Result (session.Flagged × (alloc.vec.Vec Std.U8)) Abort)
    × process.Process)
  := do
  let r ← session.responses f p request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (list, out) := val
    let i := alloc.vec.Vec.len list
    let p1 ← process.Process.charge p f.name.gid f.name.account i
    let i1 := alloc.vec.Vec.len list
    let i2 ← f.given + i1
    let i3 := alloc.vec.Vec.len list
    let v ←
      session.respond_step_loop { start := 0#usize, «end» := i3 } f.ready list
    ok (core.result.Result.Ok ({ f with ready := v, given := i2 }, out), p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
    ok (r1, p)

/-- [rime_earned::session::asked]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.asked (request : Slice Std.U8) : Result Std.Usize := do
  let i := Slice.len request
  let i1 ← wire.HEAD
  if i > i1
  then
    let i2 := Slice.len request
    let i3 ← wire.HEAD
    let i4 ← i2 - i3
    i4 / 2#usize
  else ok 0#usize

/-- [rime_earned::session::{rime_earned::session::Flagged}::handle]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Flagged.handle
  (self : session.Flagged) : Result (Array Std.U8 64#usize) := do
  ok self.name.cm

/-- [rime_earned::session::{rime_earned::session::Flagged}::account]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Flagged.account
  (self : session.Flagged) : Result (Array Std.U8 32#usize) := do
  ok self.name.account

/-- [rime_earned::session::{rime_earned::session::Flagged}::respond]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Flagged.respond
  (self : session.Flagged) (p : process.Process)
  (account : Array Std.U8 32#usize) (request : Slice Std.U8) :
  Result ((core.result.Result (session.Flagged × (alloc.vec.Vec Std.U8))
    (session.Stop session.Flagged)) × process.Process)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 account
      self.name.account
  if b
  then ok (core.result.Result.Err (session.Stop.Stranger self), p)
  else
    let i ← session.asked request
    let b1 ← process.Process.covers p self.name.gid self.name.account i
    if b1
    then
      let (r, p1) ← session.respond_step self p request
      let r1 ← session.ended session.Flagged r
      ok (r1, p1)
    else
      let a ← wire.wait request
      let s ← lift (Array.to_slice a)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (core.result.Result.Err (session.Stop.Wait self v), p)

/-- [rime_earned::session::{rime_earned::session::Flagged}::expire]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.Flagged.expire
  (self : session.Flagged) (account : Array Std.U8 32#usize) :
  Result (Option session.Flagged)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 account
      self.name.account
  if b
  then ok none
  else ok (some self)

end rime_earned
