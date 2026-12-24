-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineSupply.Types
import Rust.LargeEngineSupply.Funs.Supply
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::wedge::aim]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.aim_loop0_loop0.body
  (w : Std.Usize)
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (i : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × (Array Std.U64 8#usize)))) unknowns u
    let i1 ← k / w
    let (s, x) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (Array Std.U64 8#usize))) v1 i1
    let i2 ← k % w
    let i3 ← Array.index_usize x i2
    let i4 ← s * w
    let i5 ← k % w
    let i6 ← i4 + i5
    let i7 ← i6 * i
    let i8 ← i7 + u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i8
    let v2 := index_mut_back i3
    ok (cont (iter1, v2))

/-- [large_engine::wedge::aim]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.aim_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize)
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (u : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => wedge.aim_loop0_loop0.body w unknowns i u iter1 v1)
    (iter, v)

/-- [large_engine::wedge::aim]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.aim_loop0.body
  (w : Std.Usize)
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some u =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × (Array Std.U64 8#usize)))) unknowns u
    let i1 := alloc.vec.Vec.len v1
    let i2 ← i1 * w
    let v2 ←
      wedge.aim_loop0_loop0 { start := 0#usize, «end» := i2 } w unknowns i v u
    ok (cont (iter1, v2))

/-- [large_engine::wedge::aim]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.aim_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize)
  (unknowns : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (Array Std.U64
  8#usize)))) (i : Std.Usize) (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => wedge.aim_loop0.body w unknowns i iter1 v1)
    (iter, v)

/-- [large_engine::wedge::aim]: loop body 3:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.aim_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U64) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let bit ←
      if r < i
      then
        do
        let s ←
          base.Matrix.row { rows := i, cols := i1, «at» := v, high := v1 } r
        let i2 ← Slice.index_usize s u
        ok (i2 &&& 1#u64)
      else do
           let i2 ← r - i
           ok (UScalar.cast_fromBool .U64 (i2 = u))
    let i2 ← u % 64#usize
    let i3 ← bit <<< i2
    let i4 ← u / 64#usize
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        row i4
    let i6 ← lift (i5 ||| i3)
    let row1 := index_mut_back i6
    ok (cont (iter1, row1))

/-- [large_engine::wedge::aim]: loop 3:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.aim_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64) (r : Std.Usize)
  (row : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, row1) => wedge.aim_loop1_loop0.body i i1 v v1 r iter1 row1)
    (iter, row)

/-- [large_engine::wedge::aim]: loop body 2:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.aim_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (taken : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec Std.U64))) × (alloc.vec.Vec Std.Usize))
    (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done taken)
  | some r =>
    let i2 ← core.num.Usize.div_ceil i1 64#usize
    let row ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
    let row1 ←
      wedge.aim_loop1_loop0 { start := 0#usize, «end» := i1 } i i1 v v1 r row
    let i3 := alloc.vec.Vec.len taken
    if i3 < i1
    then
      let r1 ← baseBaseInst.RING
      let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r1 base.Ring.Q
      if b
      then
        let taken1 ← alloc.vec.Vec.push taken r
        ok (cont (iter1, base1, taken1))
      else
        let (b1, base2) ← supply.independent base1 row1
        if b1
        then
          let taken1 ← alloc.vec.Vec.push taken r
          ok (cont (iter1, base2, taken1))
        else ok (cont (iter1, base2, taken))
    else ok (cont (iter1, base1, taken))

/-- [large_engine::wedge::aim]: loop 2:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.aim_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (base1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U64)))
  (taken : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, base2, taken1) => wedge.aim_loop1.body baseBaseInst i i1 v v1
      iter1 base2 taken1)
    (iter, base1, taken)

/-- [large_engine::wedge::aim]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.aim
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (kind : supply.Kind) (p : Std.Usize) :
  Result (base.Matrix × (alloc.vec.Vec Std.Usize))
  := do
  let b ← supply.Kind.Insts.CoreCmpPartialEqKind.eq kind supply.Kind.Gate
  let last ←
    if b
    then supply.weights baseBaseInst terms p
    else ok (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let s := alloc.vec.Vec.deref last
  let unknowns ← supply.Kind.unknowns baseBaseInst kind terms s
  let i ← supply.Kind.slots kind terms
  let i1 ← i * w
  let i2 := alloc.vec.Vec.len unknowns
  let map ← base.Matrix.new i1 i2
  let v ←
    wedge.aim_loop0 { start := 0#usize, «end» := map.cols } w unknowns 
      map.cols map.at
  let i3 ← map.rows + map.cols
  let taken ←
    wedge.aim_loop1 baseBaseInst { start := 0#usize, «end» := i3 } map.rows
      map.cols v map.high (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec
      Std.U64))) (alloc.vec.Vec.new Std.Usize)
  ok ({ map with «at» := v }, taken)

/-- [large_engine::wedge::list]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.list_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (slots : base.Planes B Clause0_Word) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (taken : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cover : Option ((base.Planes B Clause0_Word) × (base.Planes B
  Clause0_Word))) (square : base.Matrix) (known : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option ((base.Planes
    B Clause0_Word) × (base.Planes B Clause0_Word))) × base.Matrix ×
    (base.Planes B Clause0_Word)) (base.Matrix × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (square, known))
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        taken i2
    if i3 < i
    then
      let i4 ← i2 * i1
      let i5 ← i2 + 1#usize
      let i6 ← i5 * i1
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) square.at { start := i4, «end» := i6 }
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          taken i2
      let s1 ←
        base.Matrix.row { rows := i, cols := i1, «at» := v, high := v1 } i7
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      let (s3, plane_mut_back) ← base.Planes.plane_mut baseBaseInst known i2
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          taken i2
      let s4 ← base.Planes.plane baseBaseInst slots i8
      let s5 ←
        core.slice.Slice.copy_from_slice
          baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s3 s4
      let known1 := plane_mut_back s5
      let v2 := index_mut_back s2
      ok (cont (iter1, cover, { square with «at» := v2 }, known1))
    else
      match cover with
      | none => ok (cont (iter1, none, square, known))
      | some p =>
        let (_, own) := p
        let i4 ← i2 * i1
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            taken i2
        let i6 ← i4 + i5
        let i7 ← i6 - i
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U64) square.at i7
        let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst known i2
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            taken i2
        let i9 ← i8 - i
        let s1 ← base.Planes.plane baseBaseInst own i9
        let s2 ←
          core.slice.Slice.copy_from_slice
            baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s s1
        let known1 := plane_mut_back s2
        let v2 := index_mut_back 1#u64
        ok (cont (iter1, cover, { square with «at» := v2 }, known1))

/-- [large_engine::wedge::list]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.list_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (cover : Option ((base.Planes B Clause0_Word) × (base.Planes B
  Clause0_Word))) (slots : base.Planes B Clause0_Word) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (taken : alloc.vec.Vec Std.Usize) (square : base.Matrix)
  (known : base.Planes B Clause0_Word) :
  Result (base.Matrix × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, cover1, square1, known1) => wedge.list_loop0.body baseBaseInst
      slots i i1 v v1 taken iter1 cover1 square1 known1)
    (iter, cover, square, known)

/-- [large_engine::wedge::list]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.list_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (slots : base.Planes B Clause0_Word) (taken : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let s := alloc.vec.Vec.deref taken
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s r
    if b
    then ok (cont (iter1, out))
    else
      let p ← base.Planes.rows baseBaseInst slots r 1#usize
      let r1 ← baseBaseInst.RING
      let i ← base.Ring.bits r1
      let out1 ← text.Text.put_all baseBaseInst out p i
      ok (cont (iter1, out1))

/-- [large_engine::wedge::list]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.list_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : text.Text)
  (slots : base.Planes B Clause0_Word) (taken : alloc.vec.Vec Std.Usize) :
  Result text.Text
  := do
  loop
    (fun (iter1, out1) => wedge.list_loop1.body baseBaseInst slots taken iter1
      out1)
    (iter, out)

/-- [large_engine::wedge::list]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.list
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (p : (points.Terms × Std.Usize))
  (p1 : (supply.Kind × (base.Planes B Clause0_Word)))
  (cover : Option ((base.Planes B Clause0_Word) × (base.Planes B
  Clause0_Word))) (out : text.Text) :
  Result ((base.Planes B Clause0_Word) × text.Text)
  := do
  let (terms, me) := p
  let (kind, slots) := p1
  let (map, taken) ← wedge.aim baseBaseInst terms kind me
  let square ← base.Matrix.new map.cols map.cols
  let known ← base.Planes.new baseBaseInst map.cols slots.count
  let (cover1, slots1) ←
    match cover with
    | none => ok (none, slots)
    | some p2 =>
      do
      let (values, _) := p2
      let (lanes, _) ←
        wedge.aim baseBaseInst terms (supply.Kind.Wire program.Shape.Lanes) me
      let p3 ← base.Matrix.times baseBaseInst lanes values
      let i ← baseBaseInst.neg 1#u64
      let slots2 ← base.Planes.add_scaled baseBaseInst slots p3 i
      ok (cover, slots2)
  let i := alloc.vec.Vec.len taken
  let (square1, known1) ←
    wedge.list_loop0 baseBaseInst { start := 0#usize, «end» := i } cover1
      slots1 map.rows map.cols map.at map.high taken square known
  let o ← base.Matrix.inverse baseBaseInst square1
  let m ← core.option.Option.expect o (Rust.toStr "an information set")
  let unknowns ← base.Matrix.times baseBaseInst m known1
  let p2 ← base.Matrix.times baseBaseInst map unknowns
  let i1 ← baseBaseInst.neg 1#u64
  let slots2 ← base.Planes.add_scaled baseBaseInst slots1 p2 i1
  let out1 ←
    wedge.list_loop1 baseBaseInst { start := 0#usize, «end» := map.rows } out
      slots2 taken
  ok (unknowns, out1)

/-- [large_engine::wedge::listed]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.listed
  (words : Std.Usize) (s : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← words / s
  let i2 ← i1 * i
  let i3 ← words % s
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i3
  i2 + i4

/-- [large_engine::wedge::rows]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.rows_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (me : Std.Usize) (dealt : supply.Dealt B Clause0_Word)
  (deals : Std.Usize) (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec (Std.Usize × Std.Usize))
  («at» : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (blocks, «at»))
  | some k =>
    let i3 ← k % terms.n
    if i3 != me
    then
      let k1 ← if k < terms.n
               then ok k
               else ok me
      let b ←
        supply.Dealt.deals baseBaseInst dealt
          { n, f := i, slots := i1, base := i2, numbers := a } k1
      if b
      then
        let i4 := alloc.vec.Vec.len blocks
        let first ← i4 * deals
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) «at» k
        if k < terms.n
        then
          let blocks1 ← alloc.vec.Vec.push blocks (k, me)
          let at1 := index_mut_back first
          ok (cont (iter1, blocks1, at1))
        else
          let i5 ← k - terms.n
          let blocks1 ← alloc.vec.Vec.push blocks (me, i5)
          let at1 := index_mut_back first
          ok (cont (iter1, blocks1, at1))
      else ok (cont (iter1, blocks, «at»))
    else ok (cont (iter1, blocks, «at»))

/-- [large_engine::wedge::rows]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.rows_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (dealt : supply.Dealt B Clause0_Word) (deals : Std.Usize)
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 256#usize) (blocks : alloc.vec.Vec (Std.Usize × Std.Usize))
  («at» : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, blocks1, at1) => wedge.rows_loop0.body baseBaseInst terms me
      dealt deals n i i1 i2 a iter1 blocks1 at1)
    (iter, blocks, «at»)

/-- [large_engine::wedge::rows]: loop body 2:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.rows_loop1_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (me : Std.Usize) (deals : Std.Usize) (w : Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (p : Std.Usize) (a : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (up : base.Planes B Clause0_Word)
  (down : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word) × (base.Planes B Clause0_Word)) ((base.Planes B Clause0_Word)
    × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (up, down))
  | some c =>
    let (up1, iter2) ←
      if b != me
      then
        do
        let p1 ← if p = me
                 then terms.n + a
                 else ok p
        let «to» ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            «at» p1
        let i ← b * w
        let i1 ← i + c
        let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst up i1
        let s1 := alloc.vec.Vec.deref v
        let i2 ← c * deals
        let s2 ← baseBaseInst.add_lanes s «to» s1 i2 deals
        let up2 := plane_mut_back s2
        ok (up2, iter1)
      else ok (up, iter1)
    if a != me
    then
      let p1 ← if p = me
               then terms.n + b
               else ok p
      let «to» ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          «at» p1
      let i ← a * w
      let i1 ← i + c
      let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst down i1
      let s1 := alloc.vec.Vec.deref v
      let i2 ← c * deals
      let s2 ← baseBaseInst.add_lanes s «to» s1 i2 deals
      let down1 := plane_mut_back s2
      ok (cont (iter2, up1, down1))
    else ok (cont (iter2, up1, down))

/-- [large_engine::wedge::rows]: loop 2:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.rows_loop1_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (deals : Std.Usize) (w : Std.Usize)
  («at» : alloc.vec.Vec Std.Usize) (up : base.Planes B Clause0_Word)
  (down : base.Planes B Clause0_Word) (v : alloc.vec.Vec Clause0_Word)
  (p : Std.Usize) (a : Std.Usize) (b : Std.Usize) :
  Result ((base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, up1, down1) => wedge.rows_loop1_loop0.body baseBaseInst terms
      me deals w «at» v p a b iter1 up1 down1)
    (iter, up, down)

/-- [large_engine::wedge::rows]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.rows_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (me : Std.Usize) (dealt : supply.Dealt B Clause0_Word)
  (deals : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize) (w : Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 3#usize)) («at» : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (streams : Slice mldsa.keccak.Stream)
  (up : base.Planes B Clause0_Word) (down : base.Planes B Clause0_Word)
  (one : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    mldsa.keccak.Stream) × (base.Planes B Clause0_Word) × (base.Planes B
    Clause0_Word) × (base.Planes B Clause0_Word)) ((Slice mldsa.keccak.Stream)
    × (base.Planes B Clause0_Word) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (streams, up, down))
  | some i4 =>
    let i5 ← i4 / 3#usize
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i5
    let i6 ← i4 % 3#usize
    let i7 ← Array.index_usize g i6
    let p ← lift (UScalar.cast .Usize i7)
    let i8 ← i4 % 3#usize
    let i9 ← lift (UScalar.cast_fromBool .Usize (i8 = 0#usize))
    let i10 ← Array.index_usize g i9
    let a1 ← lift (UScalar.cast .Usize i10)
    let i11 ← i4 % 3#usize
    let i12 ← lift (UScalar.cast_fromBool .Usize (i11 = 2#usize))
    let i13 ← 2#usize - i12
    let i14 ← Array.index_usize g i13
    let b ← lift (UScalar.cast .Usize i14)
    let b1 ←
      supply.Dealt.deals baseBaseInst dealt
        { n := i, f := i1, slots := i2, base := i3, numbers := a } p
    if b1
    then
      let i15 ← i4 / 3#usize
      let (s, index_mut_back) ← Slice.index_mut_usize streams i15
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one.data)
      let i16 ← w * deals
      let r ← baseBaseInst.RING
      let i17 ← base.Ring.bits r
      let (s2, s3) ← baseBaseInst.draw s s1 i16 i17
      let v := deref_mut_back s3
      let (up1, down1) ←
        wedge.rows_loop1_loop0 baseBaseInst terms
          { start := 0#usize, «end» := w } me deals w «at» up down v p a1 b
      let s4 := index_mut_back s2
      ok (cont (iter1, s4, up1, down1, { one with data := v }))
    else ok (cont (iter1, streams, up, down, one))

/-- [large_engine::wedge::rows]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.rows_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (streams : Slice mldsa.keccak.Stream)
  (dealt : supply.Dealt B Clause0_Word) (deals : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (w : Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 3#usize)) («at» : alloc.vec.Vec Std.Usize)
  (up : base.Planes B Clause0_Word) (down : base.Planes B Clause0_Word)
  (one : base.Planes B Clause0_Word) :
  Result ((Slice mldsa.keccak.Stream) × (base.Planes B Clause0_Word) ×
    (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, streams1, up1, down1, one1) => wedge.rows_loop1.body
      baseBaseInst terms me dealt deals i i1 i2 i3 a w all «at» iter1 streams1
      up1 down1 one1)
    (iter, streams, up, down, one)

/-- [large_engine::wedge::rows]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.rows
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (p : (points.Terms × Std.Usize)) (streams : Slice mldsa.keccak.Stream)
  (dealt : supply.Dealt B Clause0_Word) (deals : Std.Usize) :
  Result (((base.Planes B Clause0_Word) × (alloc.vec.Vec (Std.Usize ×
    Std.Usize))) × (Slice mldsa.keccak.Stream))
  := do
  let (terms, me) := p
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let all ← groups.of terms.n me
  let i ← 2#usize * terms.n
  let «at» ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 ← 2#usize * terms.n
  let (blocks, at1) ←
    wedge.rows_loop0 baseBaseInst terms { start := 0#usize, «end» := i1 } me
      dealt deals terms.n terms.f terms.slots terms.base terms.numbers
      (alloc.vec.Vec.new (Std.Usize × Std.Usize)) «at»
  let i2 ← terms.n * w
  let i3 := alloc.vec.Vec.len blocks
  let i4 ← i3 * deals
  let up ← base.Planes.new baseBaseInst i2 i4
  let down ←
    base.Planes.Insts.CoreCloneClone.clone
      baseBaseInst.coremarkerCopyInst.cloneInst baseBaseInst
      baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst up
  let i5 ← w * deals
  let one ← base.Planes.new baseBaseInst 1#usize i5
  let i6 := Slice.len streams
  let i7 ← 3#usize * i6
  let (streams1, up1, down1) ←
    wedge.rows_loop1 baseBaseInst terms { start := 0#usize, «end» := i7 } me
      streams dealt deals terms.n terms.f terms.slots terms.base terms.numbers
      w all at1 up down one
  let i8 ← baseBaseInst.neg 1#u64
  let up2 ← base.Planes.add_scaled baseBaseInst up1 down1 i8
  ok ((up2, blocks), streams1)

/-- [large_engine::wedge::extend]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.extend_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (w : Std.Usize) («from» : Std.Usize) (len : Std.Usize) (p : Std.Usize)
  (point : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (x : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let i ← p * w
    let i1 ← i + c
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst x i1
    let s1 ← base.Planes.plane baseBaseInst point c
    let s2 ← baseBaseInst.add_lanes s «from» s1 0#usize len
    let x1 := plane_mut_back s2
    ok (cont (iter1, x1))

/-- [large_engine::wedge::extend]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.extend_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes B Clause0_Word)
  (w : Std.Usize) («from» : Std.Usize) (len : Std.Usize) (p : Std.Usize)
  (point : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, x1) => wedge.extend_loop0_loop0.body baseBaseInst w «from» len
      p point iter1 x1)
    (iter, x)

/-- [large_engine::wedge::extend]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.extend_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (weights : Slice (Array Std.U64 8#usize)) (nodes : Std.Usize)
  (spans : Slice (Std.Usize × Std.Usize × Std.Usize)) (w : Std.Usize)
  (gap : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (x : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let («from», _, _) ← Slice.index_usize spans i
    let (_, len, _) ← Slice.index_usize spans i
    let (_, _, p) ← Slice.index_usize spans i
    if p < nodes
    then
      let a ← Slice.index_usize weights p
      let a1 ← points.inverse baseBaseInst a
      let s ← lift (Array.to_slice (Array.make 1#usize [ a1 ]))
      let m ← points.expand baseBaseInst s 1#usize
      let p1 ← base.Planes.part baseBaseInst gap «from» len
      let point ← base.Matrix.times baseBaseInst m p1
      let x1 ←
        wedge.extend_loop0_loop0 baseBaseInst { start := 0#usize, «end» := w }
          x w «from» len p point
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [large_engine::wedge::extend]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.extend_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (x : base.Planes B Clause0_Word)
  (weights : Slice (Array Std.U64 8#usize)) (nodes : Std.Usize)
  (spans : Slice (Std.Usize × Std.Usize × Std.Usize)) (w : Std.Usize)
  (gap : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, x1) => wedge.extend_loop0.body baseBaseInst weights nodes
      spans w gap iter1 x1)
    (iter, x)

/-- [large_engine::wedge::extend]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.extend
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : base.Planes B Clause0_Word) (weights : Slice (Array Std.U64 8#usize))
  (nodes : Std.Usize) (spans : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result ((base.Planes B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i ← nodes * w
  let gap ← base.Planes.rows baseBaseInst x i w
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.U64 8#usize)) weights { «end» := nodes }
  let m ← points.expand baseBaseInst s nodes
  let i1 ← nodes * w
  let p ← base.Planes.rows baseBaseInst x 0#usize i1
  let p1 ← base.Matrix.times baseBaseInst m p
  let i2 ← baseBaseInst.neg 1#u64
  let gap1 ← base.Planes.add_scaled baseBaseInst gap p1 i2
  let i3 := Slice.len spans
  let x1 ←
    wedge.extend_loop0 baseBaseInst { start := 0#usize, «end» := i3 } x weights
      nodes spans w gap1
  let m1 ← points.expand baseBaseInst weights nodes
  let i4 ← nodes * w
  let p2 ← base.Planes.rows baseBaseInst x1 0#usize i4
  let p3 ← base.Matrix.times baseBaseInst m1 p2
  ok (p3, x1)

/-- [large_engine::wedge::tied]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.tied_loop.body
  (degree : Std.Usize) (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← degree + 1#usize
    let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize p i
    if j != i1
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::wedge::tied]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.tied_loop
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize) (p : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => wedge.tied_loop.body degree p iter1 out1)
    (iter, out)

/-- [large_engine::wedge::tied]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.tied
  (terms : points.Terms) (degree : Std.Usize) (p : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize terms.n
  let i ← degree + 1#usize
  wedge.tied_loop { start := i, «end» := terms.n } degree p out

/-- [large_engine::wedge::sizes]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.sizes
  (terms : points.Terms) (kind : supply.Kind) :
  Result (Std.Usize × Std.Usize)
  := do
  let i ← supply.Kind.slots kind terms
  let i1 ← terms.f + i
  let degree ← i1 - 1#usize
  let i2 ← terms.n - degree
  let i3 ← i2 - 2#usize
  ok (degree, i3)

/-- [large_engine::wedge::deal]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (nodes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (Array Std.U64 8#usize))
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64 8#usize)))
    ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64
    8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, rest))
  | some j =>
    let point ←
      if j < i
      then
        points.Terms.point baseBaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } j
      else
        do
        let i4 ← j - i
        points.Terms.slot baseBaseInst
          { n := i, f := i1, slots := i2, base := i3, numbers := a } i4
    if j < nodes
    then
      let first1 ← alloc.vec.Vec.push first point
      ok (cont (iter1, first1, rest))
    else
      let rest1 ← alloc.vec.Vec.push rest point
      ok (cont (iter1, first, rest1))

/-- [large_engine::wedge::deal]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (nodes : Std.Usize) (first : alloc.vec.Vec (Array Std.U64 8#usize))
  (rest : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result ((alloc.vec.Vec (Array Std.U64 8#usize)) × (alloc.vec.Vec (Array
    Std.U64 8#usize)))
  := do
  loop
    (fun (iter1, first1, rest1) => wedge.deal_loop0.body baseBaseInst i i1 i2
      i3 a nodes iter1 first1 rest1)
    (iter, first, rest)

/-- [large_engine::wedge::deal]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop1.body
  (deals : Std.Usize) (blocks : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize
    × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spans)
  | some k =>
    let i ← k * deals
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) blocks k
    let spans1 ← alloc.vec.Vec.push spans (i, deals, i1)
    ok (cont (iter1, spans1))

/-- [large_engine::wedge::deal]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (deals : Std.Usize)
  (blocks : alloc.vec.Vec (Std.Usize × Std.Usize))
  (spans : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, spans1) => wedge.deal_loop1.body deals blocks iter1 spans1)
    (iter, spans)

/-- [large_engine::wedge::deal]: loop body 4:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop2_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (s : Std.Usize) (w : Std.Usize) (nodes : Std.Usize) (deals : Std.Usize)
  (drafts : base.Planes B Clause0_Word) (k : Std.Usize)
  (tied : alloc.vec.Vec Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Clause0_Word))
    (Slice Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plane)
  | some q =>
    let i ← q % s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        tied i
    let i2 ← i1 - nodes
    let i3 ← i2 * w
    let i4 ← i3 + c
    let s1 ← base.Planes.plane baseBaseInst drafts i4
    let i5 ← k * deals
    let i6 ← q / s
    let i7 ← i5 + i6
    let i8 ← baseBaseInst.get s1 i7
    let plane1 ← baseBaseInst.put plane q i8
    ok (cont (iter1, plane1))

/-- [large_engine::wedge::deal]: loop 4:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop2_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize) (w : Std.Usize)
  (nodes : Std.Usize) (deals : Std.Usize) (drafts : base.Planes B Clause0_Word)
  (k : Std.Usize) (tied : alloc.vec.Vec Std.Usize) (c : Std.Usize)
  (plane : Slice Clause0_Word) :
  Result (Slice Clause0_Word)
  := do
  loop
    (fun (iter1, plane1) => wedge.deal_loop2_loop0_loop0.body baseBaseInst s w
      nodes deals drafts k tied c iter1 plane1)
    (iter, plane)

/-- [large_engine::wedge::deal]: loop body 3:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop2_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize) (s : Std.Usize) (w : Std.Usize)
  (words : Std.Usize) (nodes : Std.Usize) (deals : Std.Usize)
  (drafts : base.Planes B Clause0_Word) (k : Std.Usize) (p : Std.Usize)
  (a1 : Std.Usize) (tied : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (dealt : supply.Dealt B Clause0_Word)
  (all : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Word) × (base.Planes B Clause0_Word)) ((supply.Dealt B
    Clause0_Word) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dealt, all))
  | some c =>
    let i4 ← a1 * w
    let i5 ← i4 + c
    let (plane, plane_mut_back) ← base.Planes.plane_mut baseBaseInst all i5
    let plane1 ←
      wedge.deal_loop2_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := words } s w nodes deals drafts k tied c
        plane
    if p != me
    then
      let dealt1 ←
        supply.Dealt.add baseBaseInst dealt
          { n := i, f := i1, slots := i2, base := i3, numbers := a } p c plane1
      let t ←
        baseBaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
      let plane2 ←
        core.slice.Slice.fill
          baseBaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
          plane1 t
      let all1 := plane_mut_back plane2
      ok (cont (iter1, dealt1, all1))
    else let all1 := plane_mut_back plane1
         ok (cont (iter1, dealt, all1))

/-- [large_engine::wedge::deal]: loop 3:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop2_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (dealt : supply.Dealt B Clause0_Word)
  (s : Std.Usize) (w : Std.Usize) (words : Std.Usize) (nodes : Std.Usize)
  (deals : Std.Usize) (drafts : base.Planes B Clause0_Word)
  (all : base.Planes B Clause0_Word) (k : Std.Usize) (p : Std.Usize)
  (a1 : Std.Usize) (tied : alloc.vec.Vec Std.Usize) :
  Result ((supply.Dealt B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, dealt1, all1) => wedge.deal_loop2_loop0.body baseBaseInst me i
      i1 i2 i3 a s w words nodes deals drafts k p a1 tied iter1 dealt1 all1)
    (iter, dealt, all)

/-- [large_engine::wedge::deal]: loop body 2:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop2.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize) (degree : Std.Usize)
  (s : Std.Usize) (w : Std.Usize) (words : Std.Usize) (nodes : Std.Usize)
  (deals : Std.Usize) (blocks : alloc.vec.Vec (Std.Usize × Std.Usize))
  (drafts : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (dealt : supply.Dealt B Clause0_Word) (all : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Word) × (base.Planes B Clause0_Word)) ((supply.Dealt B
    Clause0_Word) × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dealt, all))
  | some k =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) blocks k
    let (i4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) blocks k
    let tied ←
      wedge.tied { n := i, f := i1, slots := i2, base := i3, numbers := a }
        degree i4
    let (p1, a1) := p
    let (dealt1, all1) ←
      wedge.deal_loop2_loop0 baseBaseInst { start := 0#usize, «end» := w } me i
        i1 i2 i3 a dealt s w words nodes deals drafts all k p1 a1 tied
    ok (cont (iter1, dealt1, all1))

/-- [large_engine::wedge::deal]: loop 2:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop2
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (dealt : supply.Dealt B Clause0_Word)
  (degree : Std.Usize) (s : Std.Usize) (w : Std.Usize) (words : Std.Usize)
  (nodes : Std.Usize) (deals : Std.Usize)
  (blocks : alloc.vec.Vec (Std.Usize × Std.Usize))
  (drafts : base.Planes B Clause0_Word) (all : base.Planes B Clause0_Word) :
  Result ((supply.Dealt B Clause0_Word) × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, dealt1, all1) => wedge.deal_loop2.body baseBaseInst me i i1 i2
      i3 a degree s w words nodes deals blocks drafts iter1 dealt1 all1)
    (iter, dealt, all)

/-- [large_engine::wedge::deal]: loop body 5:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop3.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (me : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize) (w : Std.Usize)
  (nodes : Std.Usize) (all : base.Planes B Clause0_Word)
  (met : base.Planes B Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (dealt : supply.Dealt B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Word)) (supply.Dealt B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dealt)
  | some c =>
    let own ←
      if me < nodes
      then
        do
        let i4 ← me * w
        let i5 ← i4 + c
        base.Planes.plane baseBaseInst all i5
      else
        do
        let i4 ← me - nodes
        let i5 ← i4 * w
        let i6 ← i5 + c
        base.Planes.plane baseBaseInst met i6
    let dealt1 ←
      supply.Dealt.add baseBaseInst dealt
        { n := i, f := i1, slots := i2, base := i3, numbers := a } me c own
    ok (cont (iter1, dealt1))

/-- [large_engine::wedge::deal]: loop 5:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop3
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (dealt : supply.Dealt B Clause0_Word)
  (w : Std.Usize) (nodes : Std.Usize) (all : base.Planes B Clause0_Word)
  (met : base.Planes B Clause0_Word) :
  Result (supply.Dealt B Clause0_Word)
  := do
  loop
    (fun (iter1, dealt1) => wedge.deal_loop3.body baseBaseInst me i i1 i2 i3 a
      w nodes all met iter1 dealt1)
    (iter, dealt)

/-- [large_engine::wedge::deal]: loop body 7:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop4_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (s : Std.Usize) (words : Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (list1 : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list1)
  | some d =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut list1.data)
    let i1 ← d * i
    let s2 := alloc.vec.Vec.deref v
    let i2 ← d * s
    let i3 ← d * s
    let i4 ← words - i3
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i4
    let s3 ← baseBaseInst.add_lanes s1 i1 s2 i2 i5
    let v1 := deref_mut_back s3
    ok (cont (iter1, { list1 with data := v1 }))

/-- [large_engine::wedge::deal]: loop 7:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop4_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize) (words : Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (list1 : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, list2) => wedge.deal_loop4_loop0.body baseBaseInst s words i v
      iter1 list2)
    (iter, list1)

/-- [large_engine::wedge::deal]: loop body 6:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.deal_loop4.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (s : Std.Usize) (w : Std.Usize) (words : Std.Usize) (nodes : Std.Usize)
  (deals : Std.Usize) (all : base.Planes B Clause0_Word)
  (tied : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : text.Text) (met : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word)) (text.Text × (base.Planes B Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, met))
  | some k =>
    let i ← k / w
    let i1 ← k / w
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        tied i1
    let c ← k % w
    let i2 ← j * w
    let i3 ← i2 + c
    let gap ← base.Planes.rows baseBaseInst all i3 1#usize
    let i4 ← wedge.listed words s i
    let list1 ← base.Planes.new baseBaseInst 1#usize i4
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut gap.data)
    let i5 ← j - nodes
    let i6 ← i5 * w
    let i7 ← i6 + c
    let (s2, plane_mut_back) ← base.Planes.plane_mut baseBaseInst met i7
    let i8 ← baseBaseInst.neg 1#u64
    let s3 ← baseBaseInst.add_scaled s1 s2 i8
    let v := deref_mut_back s3
    let met1 := plane_mut_back s2
    let list2 ←
      wedge.deal_loop4_loop0 baseBaseInst { start := 0#usize, «end» := deals }
        s words i v list1
    let r ← baseBaseInst.RING
    let i9 ← base.Ring.bits r
    let out1 ← text.Text.put_all baseBaseInst out list2 i9
    ok (cont (iter1, out1, met1))

/-- [large_engine::wedge::deal]: loop 6:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.deal_loop4
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : text.Text) (s : Std.Usize)
  (w : Std.Usize) (words : Std.Usize) (nodes : Std.Usize) (deals : Std.Usize)
  (all : base.Planes B Clause0_Word) (met : base.Planes B Clause0_Word)
  (tied : alloc.vec.Vec Std.Usize) :
  Result (text.Text × (base.Planes B Clause0_Word))
  := do
  loop
    (fun (iter1, out1, met1) => wedge.deal_loop4.body baseBaseInst s w words
      nodes deals all tied iter1 out1 met1)
    (iter, out, met)

/-- [large_engine::wedge::deal]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.deal
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (p : (points.Terms × Std.Usize)) (streams : Slice mldsa.keccak.Stream)
  (p1 : (supply.Kind × (supply.Dealt B Clause0_Word))) (out : text.Text) :
  Result ((Option (base.Planes B Clause0_Word)) × (Slice mldsa.keccak.Stream) ×
    (supply.Dealt B Clause0_Word) × text.Text)
  := do
  let (terms, me) := p
  let (kind, dealt) := p1
  let p2 ← wedge.sizes terms kind
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let words ← supply.Dealt.words baseBaseInst dealt
  let (degree, s) := p2
  let nodes ← degree + 1#usize
  let deals ← core.num.Usize.div_ceil words s
  let i ← supply.Kind.slots kind terms
  let i1 ← terms.n + i
  let (first, rest) ←
    wedge.deal_loop0 baseBaseInst { start := 0#usize, «end» := i1 } terms.n
      terms.f terms.slots terms.base terms.numbers nodes (alloc.vec.Vec.new
      (Array Std.U64 8#usize)) (alloc.vec.Vec.new (Array Std.U64 8#usize))
  let s1 := alloc.vec.Vec.deref first
  let s2 := alloc.vec.Vec.deref rest
  let weights ← points.lagrange baseBaseInst s1 s2
  let ((x, blocks), streams1) ← wedge.rows baseBaseInst p streams dealt deals
  let i2 := alloc.vec.Vec.len blocks
  let spans ←
    wedge.deal_loop1 { start := 0#usize, «end» := i2 } deals blocks
      (alloc.vec.Vec.new (Std.Usize × Std.Usize × Std.Usize))
  let i3 ← s + 1#usize
  let i4 ← i3 * nodes
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
      Std.U64 8#usize)) weights { «end» := i4 }
  let s4 := alloc.vec.Vec.deref spans
  let (met, x1) ← wedge.extend baseBaseInst x s3 nodes s4
  let i5 ← nodes * w
  let i6 ← s + 1#usize
  let i7 ← i6 * w
  let drafts ← base.Planes.rows baseBaseInst x1 i5 i7
  let i8 ← terms.n * w
  let all ← base.Planes.new baseBaseInst i8 words
  let i9 ← baseBaseInst.neg 1#u64
  let drafts1 ← base.Planes.add_scaled baseBaseInst drafts met i9
  let i10 := alloc.vec.Vec.len blocks
  let (dealt1, all1) ←
    wedge.deal_loop2 baseBaseInst { start := 0#usize, «end» := i10 } me 
      terms.n terms.f terms.slots terms.base terms.numbers dealt degree s w
      words nodes deals blocks drafts1 all
  let b ← supply.Dealt.deals baseBaseInst dealt1 terms me
  if b
  then
    let s5 := alloc.vec.Vec.deref weights
    let s6 ←
      lift (Array.to_slice (Array.make 1#usize [ (0#usize, words, me) ]))
    let (met1, all2) ← wedge.extend baseBaseInst all1 s5 nodes s6
    let tied ← wedge.tied terms degree me
    let dealt2 ←
      wedge.deal_loop3 baseBaseInst { start := 0#usize, «end» := w } me 
        terms.n terms.f terms.slots terms.base terms.numbers dealt1 w nodes
        all2 met1
    let i11 ← s * w
    let (out1, met2) ←
      wedge.deal_loop4 baseBaseInst { start := w, «end» := i11 } out s w words
        nodes deals all2 met1 tied
    let i12 ← s + 1#usize
    let i13 ← i12 * w
    let i14 ← supply.Kind.slots kind terms
    let i15 ← i14 * w
    let p3 ← base.Planes.rows baseBaseInst met2 i13 i15
    ok (some p3, streams1, dealt2, out1)
  else ok (none, streams1, dealt1, out)

/-- [large_engine::wedge::serves]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.serves
  (terms : points.Terms) (kind : supply.Kind) (words : Std.Usize) :
  Result Bool
  := do
  let (_, s) ← wedge.sizes terms kind
  let (kind1, plain) ←
    match kind with
    | supply.Kind.Wire s1 =>
      do
      let b : Bool ←
        match s1 with
        | program.Shape.Lanes => ok false
        | program.Shape.Whole => ok false
        | program.Shape.Equal => ok false
        | program.Shape.Plain => ok true
        | program.Shape.Level => ok true
        | program.Shape.Low _ => ok false
        | program.Shape.OneLanes => ok false
        | program.Shape.OneWhole => ok false
        | program.Shape.OnePlain => ok false
        | program.Shape.OneTrace => ok false
      ok (kind, b)
    | supply.Kind.Aimed _ => ok (kind, false)
    | supply.Kind.Zero _ => ok (kind, false)
    | supply.Kind.Gate => ok (supply.Kind.Gate, false)
  let b : Bool ←
    match kind1 with
    | supply.Kind.Wire _ => ok true
    | supply.Kind.Aimed _ => ok false
    | supply.Kind.Zero _ => ok false
    | supply.Kind.Gate => ok true
  if b
  then
    if plain
    then ok false
    else if s >= 2#usize
         then let i ← 2#usize * words
              ok (i >= s)
         else ok false
  else ok false

/-- [large_engine::wedge::take_column]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.take_column_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (s : Std.Usize) (i : Std.Usize) (c : Std.Usize) (tied : Slice Std.Usize)
  (w : Std.Usize) (v : alloc.vec.Vec Clause0_Word) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i1 ← Slice.index_usize tied t
    let i2 ← i1 * w
    let i3 ← i2 + c
    let (s1, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out i3
    let i4 ← d * s
    let i5 ← i4 + i
    let s2 := alloc.vec.Vec.deref v
    let i6 ← d * i
    let i7 ← i6 + t
    let i8 ← baseBaseInst.get s2 i7
    let i9 ← baseBaseInst.neg i8
    let s3 ← baseBaseInst.put s1 i5 i9
    let out1 := plane_mut_back s3
    ok (cont (iter1, out1))

/-- [large_engine::wedge::take_column]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.take_column_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize) (i : Std.Usize)
  (c : Std.Usize) (out : base.Planes B Clause0_Word) (tied : Slice Std.Usize)
  (w : Std.Usize) (v : alloc.vec.Vec Clause0_Word) (d : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => wedge.take_column_loop0_loop0.body baseBaseInst s i c
      tied w v d iter1 out1)
    (iter, out)

/-- [large_engine::wedge::take_column]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.take_column_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (s : Std.Usize) (words : Std.Usize) (i : Std.Usize) (c : Std.Usize)
  (tied : Slice Std.Usize) (w : Std.Usize) (list1 : base.Planes B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i1 ← Slice.index_usize tied i
    let i2 ← i1 * w
    let i3 ← i2 + c
    let (s1, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out i3
    let i4 ← d * s
    let s2 := alloc.vec.Vec.deref list1.data
    let i5 ← d * i
    let i6 ← d * s
    let i7 ← words - i6
    let i8 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i7
    let s3 ← baseBaseInst.add_lanes s1 i4 s2 i5 i8
    let i9 ← d * s
    let i10 ← i9 + i
    let (out1, i11) ←
      if i10 < words
      then let out2 := plane_mut_back s3
           ok (out2, i)
      else let out2 := plane_mut_back s3
           ok (out2, 0#usize)
    let out2 ←
      wedge.take_column_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := i11 } s i c out1 tied w list1.data d
    ok (cont (iter1, out2))

/-- [large_engine::wedge::take_column]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.take_column_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize) (words : Std.Usize)
  (i : Std.Usize) (c : Std.Usize) (out : base.Planes B Clause0_Word)
  (tied : Slice Std.Usize) (w : Std.Usize) (list1 : base.Planes B Clause0_Word)
  :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => wedge.take_column_loop0.body baseBaseInst s words i c
      tied w list1 iter1 out1)
    (iter, out)

/-- [large_engine::wedge::take_column]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.take_column
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (t : ((Slice Std.Usize) × Std.Usize × Std.Usize))
  (p : (Std.Usize × Std.Usize)) (text1 : text.Text)
  (out : base.Planes B Clause0_Word) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (base.Planes B Clause0_Word))
  := do
  let (tied, s, words) := t
  let (i, c) := p
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i1 ← wedge.listed words s i
  let r1 ← baseBaseInst.RING
  let i2 ← base.Ring.bits r1
  let (r2, text2) ← text.Text.take_all baseBaseInst text1 1#usize i1 i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← core.num.Usize.div_ceil words s
    let out1 ←
      wedge.take_column_loop0 baseBaseInst { start := 0#usize, «end» := i3 } s
        words i c out tied w val
    ok (core.result.Result.Ok (), text2, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r3, text2, out)

/-- [large_engine::wedge::take]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.take_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (words : Std.Usize) (s : Std.Usize) (w : Std.Usize)
  (tied : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (text1 : text.Text) (out : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word) × (core.result.Result Unit seed_engine.Abort))
    (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (text1, out, good))
  | some k =>
    let b ← core.result.Result.is_ok good
    if b
    then
      let s1 := alloc.vec.Vec.deref tied
      let i ← k / w
      let i1 ← k % w
      let (good1, text2, out1) ←
        wedge.take_column baseBaseInst (s1, s, words) (i, i1) text1 out
      ok (cont (iter1, text2, out1, good1))
    else ok (cont (iter1, text1, out, good))

/-- [large_engine::wedge::take]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.take_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (text1 : text.Text) (s : Std.Usize) (w : Std.Usize)
  (tied : alloc.vec.Vec Std.Usize) (out : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, text2, out1, good1) => wedge.take_loop0.body baseBaseInst
      words s w tied iter1 text2 out1 good1)
    (iter, text1, out, good)

/-- [large_engine::wedge::take]: loop body 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.take_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (words : Std.Usize) (w : Std.Usize) (bits : Std.Usize)
  (taken : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (text1 : text.Text) (out : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word) × (core.result.Result Unit seed_engine.Abort))
    (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (text1, out, good))
  | some r =>
    let b ← core.result.Result.is_ok good
    if b
    then
      let s := alloc.vec.Vec.deref taken
      let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize s r
      if b1
      then ok (cont (iter1, text1, out, good))
      else
        let i1 ← i * w
        let i2 ← i1 + r
        let (s1, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out i2
        let (good1, text2, s2) ←
          text.Text.take baseBaseInst text1 s1 0#usize words bits
        let out1 := plane_mut_back s2
        ok (cont (iter1, text2, out1, good1))
    else ok (cont (iter1, text1, out, good))

/-- [large_engine::wedge::take]: loop 1:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.take_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (words : Std.Usize)
  (text1 : text.Text) (w : Std.Usize) (bits : Std.Usize)
  (out : base.Planes B Clause0_Word)
  (good : core.result.Result Unit seed_engine.Abort)
  (taken : alloc.vec.Vec Std.Usize) :
  Result (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, text2, out1, good1) => wedge.take_loop1.body baseBaseInst i
      words w bits taken iter1 text2 out1 good1)
    (iter, text1, out, good)

/-- [large_engine::wedge::take]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.take
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (terms : points.Terms) (t : (supply.Kind × Std.Usize × Std.Usize))
  (text1 : text.Text) :
  Result ((core.result.Result (base.Planes B Clause0_Word) seed_engine.Abort) ×
    text.Text)
  := do
  let (kind, p, words) := t
  let p1 ← wedge.sizes terms kind
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let r1 ← baseBaseInst.RING
  let bits ← base.Ring.bits r1
  let (degree, s) := p1
  let tied ← wedge.tied terms degree p
  let i ← supply.Kind.slots kind terms
  let i1 ← terms.n + i
  let i2 ← i1 * w
  let out ← base.Planes.new baseBaseInst i2 words
  let i3 ← s * w
  let (text2, out1, good) ←
    wedge.take_loop0 baseBaseInst { start := w, «end» := i3 } words text1 s w
      tied out (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch good
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (_, taken) ← wedge.aim baseBaseInst terms kind p
    let i4 ← supply.Kind.slots kind terms
    let i5 ← i4 * w
    let (text3, out2, good1) ←
      wedge.take_loop1 baseBaseInst { start := 0#usize, «end» := i5 } 
        terms.n words text2 w bits out1 good taken
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch good1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok out2, text3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (base.Planes B Clause0_Word) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r2, text3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (base.Planes B Clause0_Word) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r2, text2)

/-- [large_engine::wedge::streams]: loop body 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop_body]
def _root_.large_engine.wedge.streams_loop.body
  (keys1 : Slice (Array Std.U8 32#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (rid : Array Std.U8 64#usize) (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Stream)) (alloc.vec.Vec mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i4 =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i4
    let i5 ← Array.index_usize a1 0#usize
    let i6 ← lift (UScalar.cast .Usize i5)
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i4
    let i7 ← Array.index_usize a2 1#usize
    let i8 ← lift (UScalar.cast .Usize i7)
    let low ←
      points.Terms.ends
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i6 i8
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        3#usize)) all i4
    let i9 ← Array.index_usize a3 2#usize
    let i10 ← lift (UScalar.cast .Usize i9)
    let top ←
      points.Terms.number
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i10
    let a4 ← Slice.index_usize keys1 i4
    let s ← lift (Array.to_slice rid)
    let s1 ← lift (Array.to_slice low)
    let i11 ← lift (UScalar.cast .U8 top)
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ i11 ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf a4 (Rust.toStr "large-engine/wedge") s3
    let out1 ← alloc.vec.Vec.push out s4
    ok (cont (iter1, out1))

/-- [large_engine::wedge::streams]: loop 0:
    Source: 'large-engine/src/wedge.rs' -/
@[rust_loop]
def _root_.large_engine.wedge.streams_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : Slice (Array Std.U8 32#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (rid : Array Std.U8 64#usize) (all : alloc.vec.Vec (Array Std.U8 3#usize))
  (out : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1) => wedge.streams_loop.body keys1 i i1 i2 i3 a rid all
      iter1 out1)
    (iter, out)

/-- [large_engine::wedge::streams]:
    Source: 'large-engine/src/wedge.rs' -/
def _root_.large_engine.wedge.streams
  (keys1 : Slice (Array Std.U8 32#usize)) (terms : points.Terms)
  (me : Std.Usize) (rid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  let all ← groups.of terms.n me
  let i := Slice.len keys1
  let out := alloc.vec.Vec.with_capacity mldsa.keccak.Stream i
  let i1 := Slice.len keys1
  wedge.streams_loop { start := 0#usize, «end» := i1 } keys1 terms.n 
    terms.f terms.slots terms.base terms.numbers rid all out

end large_engine
