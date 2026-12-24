-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.Picks
import Rust.RimeEarnedHeld.Funs.RimeWiderSrcSets
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::family::size]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.size (s : Std.U64) : Result Std.Usize := do
  let i ← core.num.U64.count_ones s
  ok (UScalar.cast .Usize i)

/-- [rime_earned::pieces::family::least]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.least (s : Std.U64) : Result Std.U16 := do
  let i ← core.num.U64.trailing_zeros s
  let i1 ← lift (UScalar.cast .U16 i)
  i1 + 1#u16

/-- [rime_earned::pieces::family::choose]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.choose_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← n - a
    let i1 ← out * i
    let i2 ← a + 1#usize
    let out1 ← i1 / i2
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::family::choose]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.choose_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => pieces.family.choose_loop.body n iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::family::choose]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.choose
  (n : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  if k > n
  then ok 0#usize
  else pieces.family.choose_loop { start := 0#usize, «end» := k } n 1#usize

/-- [rime_earned::pieces::family::picked]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.picked_loop.body
  (pick1 : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some a =>
    let i ← Slice.index_usize pick1 a
    let i1 ← 1#u64 <<< i
    let s1 ← lift (s ||| i1)
    ok (cont (iter1, s1))

/-- [rime_earned::pieces::family::picked]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.picked_loop
  (iter : core.ops.range.Range Std.Usize) (pick1 : Slice Std.Usize)
  (s : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, s1) => pieces.family.picked_loop.body pick1 iter1 s1)
    (iter, s)

/-- [rime_earned::pieces::family::picked]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.picked (pick1 : Slice Std.Usize) : Result Std.U64 := do
  let i := Slice.len pick1
  pieces.family.picked_loop { start := 0#usize, «end» := i } pick1 0#u64

/-- [rime_earned::pieces::family::all]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.all_loop.body
  (n : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (pick1 : alloc.vec.Vec Std.Usize) (more : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.Usize) ×
    Bool) (alloc.vec.Vec Std.U64))
  := do
  if more
  then
    let s := alloc.vec.Vec.deref pick1
    let i ← pieces.family.picked s
    let out1 ← alloc.vec.Vec.push out i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pick1)
    let (more1, s2) ← picks.next s1 n
    let pick2 := deref_mut_back s2
    ok (cont (out1, pick2, more1))
  else ok (done out)

/-- [rime_earned::pieces::family::all]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.all_loop
  (n : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (pick1 : alloc.vec.Vec Std.Usize) (more : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (out1, pick2, more1) => pieces.family.all_loop.body n out1 pick2
      more1)
    (out, pick1, more)

/-- [rime_earned::pieces::family::all]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.all
  (n : Std.Usize) (count : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  if count > n
  then ok (alloc.vec.Vec.new Std.U64)
  else
    let pick1 ← picks.first count
    pieces.family.all_loop n (alloc.vec.Vec.new Std.U64) pick1 true

/-- [rime_earned::pieces::family::holders]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.holders
  (row : params.Row) : Result (alloc.vec.Vec Std.U64) := do
  let i ← params.Row.holders row
  pieces.family.all row.n i

/-- [rime_earned::pieces::family::groups]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.groups_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec params.Size)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size) v
        a
    let v1 ← pieces.family.all i s.k
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::family::groups]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.groups_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec params.Size) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => pieces.family.groups_loop.body i v iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::family::groups]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.groups
  (row : params.Row) : Result (alloc.vec.Vec Std.U64) := do
  let i := alloc.vec.Vec.len row.sizes
  pieces.family.groups_loop { start := 0#usize, «end» := i } row.n row.sizes
    (alloc.vec.Vec.new Std.U64)

/-- [rime_earned::pieces::family::held]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.held (row : params.Row) : Result Std.Usize := do
  let i ← row.n - 1#usize
  let i1 ← params.Row.holders row
  let i2 ← i1 - 1#usize
  pieces.family.choose i i2

/-- [rime_earned::pieces::family::pick]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.pick_loop.body
  (list : Slice Std.U64) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize places a
    let i1 ← Slice.index_usize list i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::family::pick]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.pick_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U64)
  (places : Slice Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => pieces.family.pick_loop.body list places iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::family::pick]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.pick
  (list : Slice Std.U64) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len places
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len places
  pieces.family.pick_loop { start := 0#usize, «end» := i1 } list places out

/-- [rime_earned::pieces::family::quorums]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.quorums
  (row : params.Row) (i : Std.U16) : Result (alloc.vec.Vec Std.U64) := do
  let list ← pieces.family.all row.n row.t
  let s := alloc.vec.Vec.deref list
  let s1 := alloc.vec.Vec.deref list
  let i1 ← pieces.sets.one i
  let v ← pieces.sets.holding s1 i1
  let s2 := alloc.vec.Vec.deref v
  pieces.family.pick s s2

/-- [rime_earned::pieces::family::dealt]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.dealt_loop.body
  (holders : Slice Std.U64) (i : Std.U16) (l : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    if l != i
    then
      let i1 ← Slice.index_usize holders m
      let i2 ← pieces.family.least i1
      if i2 = i
      then
        let i3 ← Slice.index_usize holders m
        let b ← pieces.sets.has i3 l
        if b
        then let out1 ← alloc.vec.Vec.push out m
             ok (cont (iter1, out1))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [rime_earned::pieces::family::dealt]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (holders : Slice Std.U64)
  (i : Std.U16) (l : Std.U16) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pieces.family.dealt_loop.body holders i l iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::family::dealt]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.dealt
  (holders : Slice Std.U64) (i : Std.U16) (l : Std.U16) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i1 := Slice.len holders
  pieces.family.dealt_loop { start := 0#usize, «end» := i1 } holders i l
    (alloc.vec.Vec.new Std.Usize)

/-- [rime_earned::pieces::family::place_in]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.place_in_loop.body
  (list : Slice Std.Usize) (x : Std.Usize) (lo : Std.Usize) (hi : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i ← hi - lo
  if i > 1#usize
  then
    let i1 ← lo + hi
    let mid ← i1 / 2#usize
    let i2 ← Slice.index_usize list mid
    if i2 <= x
    then ok (cont (mid, hi))
    else ok (cont (lo, mid))
  else ok (done lo)

/-- [rime_earned::pieces::family::place_in]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.place_in_loop
  (list : Slice Std.Usize) (x : Std.Usize) (lo : Std.Usize) (hi : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (lo1, hi1) => pieces.family.place_in_loop.body list x lo1 hi1)
    (lo, hi)

/-- [rime_earned::pieces::family::place_in]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.place_in
  (list : Slice Std.Usize) (x : Std.Usize) : Result Std.Usize := do
  let hi := Slice.len list
  pieces.family.place_in_loop list x 0#usize hi

/-- [rime_earned::pieces::family::inside]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.inside_loop.body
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
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size) (u : Std.Usize)
  (i47 : Std.Usize) (v2 : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i48 ← j - 1#usize
    let i49 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v2
        i48
    let i50 ← u - 1#usize
    let i51 ← j - 1#usize
    let i52 ← pieces.family.choose i50 i51
    let i53 ←
      params.Row.holders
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
        }
    let i54 ← i53 - u
    let i55 ← i47 - j
    let i56 ← pieces.family.choose i54 i55
    let i57 ← i52 * i56
    let i58 ← lift (UScalar.hcast .I64 i57)
    let i59 ← i49 * i58
    let sum1 ← sum + i59
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::family::inside]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.inside_loop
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
  (v1 : alloc.vec.Vec params.Size) (u : Std.Usize) (i47 : Std.Usize)
  (v2 : alloc.vec.Vec Std.I64) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => pieces.family.inside_loop.body i k s i1 i2 i3 i4 i5
      i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24
      i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42
      i43 i44 i45 i46 v v1 u i47 v2 iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::family::inside]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.inside
  (row : params.Row) (s : Std.Usize) (u : Std.Usize) : Result Std.I64 := do
  let size ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Size)
      row.sizes s
  let i := alloc.vec.Vec.len size.w
  let i1 ← i + 1#usize
  pieces.family.inside_loop { start := 1#usize, «end» := i1 } row.number
    row.kind row.set row.t row.n row.h row.b1 row.bw row.ba row.bb row.l0 
    row.l row.ratio row.fine row.m row.hw row.ha row.hb row.cw row.ca 
    row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak row.squares
    row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1 row.p2 row.gam
    row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm row.fe row.nc 
    row.lv row.dl row.counts row.sizes u size.k size.w 0#i64

/-- [rime_earned::pieces::family::piece_weight]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.piece_weight_loop.body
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
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s1 =>
    let i47 ←
      pieces.family.inside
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
        } s1 u
    let sum1 ← sum + i47
    ok (cont (iter1, sum1))

/-- [rime_earned::pieces::family::piece_weight]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.piece_weight_loop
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
  (v1 : alloc.vec.Vec params.Size) (u : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => pieces.family.piece_weight_loop.body i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 u iter1 sum1)
    (iter, sum)

/-- [rime_earned::pieces::family::piece_weight]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.piece_weight
  (row : params.Row) (u : Std.Usize) : Result Std.I64 := do
  let i := alloc.vec.Vec.len row.sizes
  let sum ←
    pieces.family.piece_weight_loop { start := 0#usize, «end» := i } 
      row.number row.kind row.set row.t row.n row.h row.b1 row.bw row.ba 
      row.bb row.l0 row.l row.ratio row.fine row.m row.hw row.ha row.hb 
      row.cw row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed
      row.peak row.squares row.k row.price row.ceiling row.lm row.x1 
      row.x2 row.p1 row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 
      row.nr row.fm row.fe row.nc row.lv row.dl row.counts row.sizes u 0#i64
  let i1 ← params.Row.den row
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← lift (UScalar.hcast .I64 u)
  let i4 ← i2 / i3
  let i5 ← params.Row.odd row
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← i6 * sum
  i4 - i7

/-- [rime_earned::pieces::family::piece_weights]: loop body 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.family.piece_weights_loop.body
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
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i47 ←
      pieces.family.piece_weight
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
        } u
    let out1 ← alloc.vec.Vec.push out i47
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::family::piece_weights]: loop 0:
    Source: 'rime-earned/src/pieces/family.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.family.piece_weights_loop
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
  (v1 : alloc.vec.Vec params.Size) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => pieces.family.piece_weights_loop.body i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 iter1 out1)
    (iter, out)

/-- [rime_earned::pieces::family::piece_weights]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.piece_weights
  (row : params.Row) : Result (alloc.vec.Vec Std.I64) := do
  let i ← params.Row.holders row
  let most ← if row.t < i
             then ok row.t
             else params.Row.holders row
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.I64) 0#i64
  let i1 ← most + 1#usize
  pieces.family.piece_weights_loop { start := 1#usize, «end» := i1 } 
    row.number row.kind row.set row.t row.n row.h row.b1 row.bw row.ba 
    row.bb row.l0 row.l row.ratio row.fine row.m row.hw row.ha row.hb 
    row.cw row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed
    row.peak row.squares row.k row.price row.ceiling row.lm row.x1 row.x2
    row.p1 row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr 
    row.fm row.fe row.nc row.lv row.dl row.counts row.sizes out

/-- [rime_earned::pieces::family::noise_weight]:
    Source: 'rime-earned/src/pieces/family.rs' -/
def _root_.rime_earned.pieces.family.noise_weight
  (row : params.Row) (g : Std.U64) (set : Std.U64) : Result Std.I64 := do
  let i ← params.Row.odd row
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← -. i1
  let i3 ← pieces.family.size g
  let i4 ← lift (g &&& set)
  let i5 ← pieces.family.size i4
  let i6 ← params.Row.weight row i3 i5
  i2 * i6

end rime_earned
