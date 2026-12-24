-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedPieces.Types
import Rust.RimeEarnedPieces.Funs.PiecesDescribe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::record::low_at]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.low_at (row : params.Row) : Result Std.Usize := do
  let i ← mldsa.params.Set.pk_len row.set
  let i1 ← pieces.describe.HEAD
  i1 + i

/-- [rime_earned::pieces::record::low_part]: loop body 0:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.record.low_part_loop.body
  (row : params.Row) (record : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← pieces.record.low_at row
    let i1 ← 416#usize * l
    let i2 ← i + i1
    let a ← mldsa.encode.unpack_centred record i2 4096#u32 13#u32
    let a1 ← mldsa.ring.centred a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::record::low_part]: loop 0:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.record.low_part_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (record : Slice Std.U8) (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => pieces.record.low_part_loop.body row record iter1
      out1)
    (iter, out)

/-- [rime_earned::pieces::record::low_part]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.low_part
  (row : params.Row) (record : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let i ← params.Row.k2 row
  let out := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i
  let i1 ← params.Row.k2 row
  pieces.record.low_part_loop { start := 0#usize, «end» := i1 } row record out

/-- [rime_earned::pieces::record::read]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.read
  (d : pieces.describe.Description) (record : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let gid ← pieces.ramp.group record
  let i ← pieces.record.low_at d.row
  let i1 ← pieces.describe.HEAD
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) record { start := i1, «end» := i }
  let v ← pieces.record.low_part d.row record
  group.Group.new d.row d.did gid s v (alloc.vec.Vec.new (alloc.vec.Vec (Array
    Std.U32 256#usize)))

/-- [rime_earned::pieces::record::identifier]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.identifier
  (d : pieces.describe.Description) (first : Array Std.U8 64#usize)
  (record : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← pieces.describe.HEAD
  let i1 ← i + 32#usize
  let i2 ← pieces.describe.HEAD
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) record { start := i2, «end» := i1 }
  let a ← pieces.ramp.group record
  pieces.labels.key_identifier d.did first s a

/-- [rime_earned::pieces::record::salt_at]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.salt_at (row : params.Row) : Result Std.Usize := do
  let i ← pieces.record.low_at row
  let i1 ← params.Row.k2 row
  let i2 ← 416#usize * i1
  i + i2

/-- [rime_earned::pieces::record::record]: loop body 0:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.record.record_loop.body
  (t : Slice (Array Std.U32 256#usize)) (low : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize t l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← 416#usize * l
    let i1 ← low + i
    let s1 ← mldsa.encode.pack_centred a 4096#u32 13#u32 s i1
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::record::record]: loop 0:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.record.record_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (low : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.record.record_loop.body t low iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::record::record]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.record
  (d : pieces.describe.Description) (rho : Array Std.U8 32#usize)
  (t : Slice (Array Std.U32 256#usize)) (salt : Array Std.U8 64#usize)
  (digests : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (Slice (Array Std.U32 256#usize)))
  := do
  let low ← pieces.record.low_at d.row
  let i ← pieces.record.salt_at d.row
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← pieces.describe.HEAD
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := i1 }
  let i2 ← pieces.describe.HEAD
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      d.bytes { «end» := i2 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let i3 ← pieces.describe.HEAD
  let (s3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      out1 { start := i3, «end» := low }
  let (t1, s4) ← mldsa.sign.split_public d.row.set rho t s3
  let i4 ← params.Row.k2 d.row
  let out2 := index_mut_back1 s4
  let out3 ←
    pieces.record.record_loop { start := 0#usize, «end» := i4 } t1 low out2
  let s5 ← lift (Array.to_slice salt)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s5
  let s6 ← lift (Array.to_slice d.did)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s6
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 digests
  ok (out6, t1)

/-- [rime_earned::pieces::record::all_certify]: loop body 0:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.record.all_certify_loop.body
  (v : alloc.vec.Vec Std.U8) (i : Std.U8) (k : params.Kind)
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
  (i45 : Std.U64) (i46 : Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec params.Size) (a : Array Std.U8 64#usize)
  (kid : Array Std.U8 64#usize) (signatures : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a1 =>
    let i47 ← capped.ext.SIGNATURE * a1
    let i48 ← a1 + 1#usize
    let i49 ← capped.ext.SIGNATURE * i48
    let sig ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) signatures { start := i47, «end» := i49 }
    if fine
    then
      let i50 ← lift (UScalar.cast .U16 a1)
      let i51 ← i50 + 1#u16
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let fine1 ←
        pieces.describe.Description.signed
          {
            bytes := v,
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
                counts := v1,
                sizes := v2
              },
            did := a
          } kid 8#u8 i51 s1 sig
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime_earned::pieces::record::all_certify]: loop 0:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.record.all_certify_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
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
  (v1 : alloc.vec.Vec Std.U64) (v2 : alloc.vec.Vec params.Size)
  (a : Array Std.U8 64#usize) (kid : Array Std.U8 64#usize)
  (signatures : Slice Std.U8) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.record.all_certify_loop.body v i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v1 v2 a kid signatures iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::record::all_certify]:
    Source: 'rime-earned/src/pieces/record.rs' -/
@[reducible]
def _root_.rime_earned.pieces.record.all_certify
  (d : pieces.describe.Description) (kid : Array Std.U8 64#usize)
  (signatures : Slice Std.U8) :
  Result Bool
  := do
  pieces.record.all_certify_loop { start := 0#usize, «end» := d.row.n } 
    d.bytes d.row.number d.row.kind d.row.set d.row.t d.row.n d.row.h 
    d.row.b1 d.row.bw d.row.ba d.row.bb d.row.l0 d.row.l d.row.ratio 
    d.row.fine d.row.m d.row.hw d.row.ha d.row.hb d.row.cw d.row.ca d.row.cb
    d.row.d0 d.row.cap d.row.s0 d.row.ng d.row.nk d.row.listed d.row.peak
    d.row.squares d.row.k d.row.price d.row.ceiling d.row.lm d.row.x1 
    d.row.x2 d.row.p1 d.row.p2 d.row.gam d.row.nb1 d.row.nb2 d.row.chi 
    d.row.a1 d.row.a2 d.row.nr d.row.fm d.row.fe d.row.nc d.row.lv d.row.dl
    d.row.counts d.row.sizes d.did kid signatures true

/-- [rime_earned::pieces::record::origin_at]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.origin_at (row : params.Row) : Result Std.Usize := do
  let i ← pieces.record.salt_at row
  i + 64#usize

/-- [rime_earned::pieces::record::record_len]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.record_len (row : params.Row) : Result Std.Usize := do
  let i ← pieces.record.origin_at row
  let i1 ← i + 64#usize
  let i2 ← 64#usize * row.n
  i1 + i2

/-- [rime_earned::pieces::record::check]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.check
  (d : pieces.describe.Description) (record : Slice Std.U8)
  (first : Array Std.U8 64#usize) (signatures : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let i := Slice.len record
  let i1 ← pieces.record.record_len d.row
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len signatures
    let i3 ← capped.ext.SIGNATURE * d.row.n
    if i2 != i3
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let origin ← pieces.record.origin_at d.row
      let i4 ← pieces.describe.HEAD
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) record
          { «end» := i4 }
      let i5 ← pieces.describe.HEAD
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) d.bytes { «end» := i5 }
      let b ← capped.wipe.same s s1
      if b
      then
        let i6 ← origin + 64#usize
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record
            { start := origin, «end» := i6 }
        let s3 ← lift (Array.to_slice d.did)
        let b1 ← capped.wipe.same s2 s3
        if b1
        then
          let a ← pieces.record.identifier d first record
          let b2 ← pieces.record.all_certify d a signatures
          if b2
          then pieces.record.read d record
          else ok (core.result.Result.Err Abort.Nobody)
        else ok (core.result.Result.Err Abort.Refused)
      else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::pieces::record::salt]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.salt
  (row : params.Row) (record : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← pieces.record.salt_at row
  pack.digest_at record i

/-- [rime_earned::pieces::record::group]:
    Source: 'rime-earned/src/pieces/record.rs' -/
def _root_.rime_earned.pieces.record.group
  (description : Slice Std.U8) (record : Slice Std.U8)
  (first : Array Std.U8 64#usize) (signatures : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← pieces.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    pieces.record.check val record first signatures
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

end rime_earned
