-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineRun.Types
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::run::gathered]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.gathered_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (plan : program.Plan) (part : base.Data)
  (nodes : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) («to» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × Std.Usize) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize nodes i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        plan.nodes i1
    match n.op with
    | program.Op.Drawn words =>
      let i2 ← Slice.index_usize nodes i
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) plan.nodes i2
      let out1 ← supply.gather baseHeldInst out «to» part words.at n1.count
      let to1 ← «to» + n1.count
      ok (cont (iter1, out1, to1))
    | program.Op.Given => ok (cont (iter1, out, «to»))
    | program.Op.Chosen _ => ok (cont (iter1, out, «to»))
    | program.Op.Kept _ => ok (cont (iter1, out, «to»))
    | program.Op.Root _ => ok (cont (iter1, out, «to»))
    | program.Op.Iota _ => ok (cont (iter1, out, «to»))
    | program.Op.Sum _ _ => ok (cont (iter1, out, «to»))
    | program.Op.Parity _ => ok (cont (iter1, out, «to»))
    | program.Op.Cast _ => ok (cont (iter1, out, «to»))
    | program.Op.Part _ _ => ok (cont (iter1, out, «to»))
    | program.Op.Join _ => ok (cont (iter1, out, «to»))
    | program.Op.Pick _ _ => ok (cont (iter1, out, «to»))

/-- [large_engine::run::gathered]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.gathered_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (part : base.Data) (nodes : Slice Std.Usize)
  (out : base.Planes B Clause0_Clause0_Word) («to» : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, out1, to1) => run.gathered_loop.body baseHeldInst plan part
      nodes iter1 out1 to1)
    (iter, out, «to»)

/-- [large_engine::run::gathered]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.gathered
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (plan : program.Plan)
  (p : ((Slice Std.Usize) × Std.Usize)) (part : base.Data) (planes : Std.Usize)
  :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let (nodes, lanes) := p
  let out ← base.Planes.new baseHeldInst.BaseInst planes lanes
  let i := Slice.len nodes
  run.gathered_loop baseHeldInst { start := 0#usize, «end» := i } plan part
    nodes out 0#usize

/-- [large_engine::run::STACK]
    Source: 'large-engine/src/run.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.run.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [large_engine::run::stored]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.stored
  (keys1 : keys.Keys) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let v ← points.Terms.encode keys1.terms
  let s := alloc.vec.Vec.deref v
  let i ← lift (UScalar.cast .U8 keys1.me)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice keys1.name)
  let s3 := alloc.vec.Vec.deref keys1.pairs
  let s4 ← core.slice.SliceArray.as_flattened s3
  let s5 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s4 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "large-engine/stored") s5
  let s6 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [large_engine::run::fits]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.fits_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (count : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some c =>
    let s ←
      base.Planes.plane baseHeldInst.BaseInst
        { planes := i, count := i1, data := v } c
    let i2 ← count / 64#usize
    let i3 ← baseHeldInst.BaseInst.word s i2
    let i4 ← count % 64#usize
    let i5 ← i3 >>> i4
    let over1 ← lift («over» ||| i5)
    ok (cont (iter1, over1))

/-- [large_engine::run::fits]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.fits_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Clause0_Word) («over» : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => run.fits_loop0.body baseHeldInst count i i1 v iter1
      over1)
    (iter, «over»)

/-- [large_engine::run::fits]: loop body 1:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.fits_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (v : alloc.vec.Vec Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i2 ← i1 - 1#u64
    let s := alloc.vec.Vec.deref v
    let i3 ← baseHeldInst.BaseInst.get s i
    let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
    let i5 ← i4 >>> 63#i32
    let over1 ← lift («over» ||| i5)
    ok (cont (iter1, over1))

/-- [large_engine::run::fits]: loop 1:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.fits_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_Clause0_Word) («over» : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => run.fits_loop1.body baseHeldInst v iter1 over1)
    (iter, «over»)

/-- [large_engine::run::fits]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.fits
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (x : base.Data) (planes : Std.Usize)
  (count : Std.Usize) :
  Result Bool
  := do
  let o ← baseHeldInst.view x
  match o with
  | none => ok false
  | some x1 =>
    let sizes : Bool ←
      if x1.planes = planes
      then
        if x1.count = count
        then
          do
          let i := alloc.vec.Vec.len x1.data
          let i1 ← baseHeldInst.BaseInst.words count
          let i2 ← planes * i1
          ok (i = i2)
        else ok false
      else ok false
    let i ←
      if sizes
      then
        do
        let r ← baseHeldInst.BaseInst.RING
        let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Bit
        if b
        then
          let b1 ← core.num.Usize.is_multiple_of count 64#usize
          if b1
          then ok 0#usize
          else ok planes
        else ok 0#usize
      else ok 0#usize
    let «over» ←
      run.fits_loop0 baseHeldInst { start := 0#usize, «end» := i } count
        x1.planes x1.count x1.data 0#u64
    let i1 ←
      if sizes
      then
        do
        let r ← baseHeldInst.BaseInst.RING
        let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Q
        if b
        then ok (alloc.vec.Vec.len x1.data)
        else ok 0#usize
      else ok 0#usize
    let over1 ←
      run.fits_loop1 baseHeldInst { start := 0#usize, «end» := i1 } x1.data
        «over»
    if sizes
    then ct.open core.core.marker.CopyBool (over1 = 0#u64)
    else ok false

/-- [large_engine::run::fits_at]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.fits_at
  (all : Slice base.Data) («at» : Std.Usize) (ring : base.Ring)
  (planes : Std.Usize) (count : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len all
  if «at» < i
  then
    match ring with
    | base.Ring.Bit =>
      let d ← Slice.index_usize all «at»
      run.fits base.Bit.Insts.Large_engineBaseHeldU64 d planes count
    | base.Ring.Small =>
      let d ← Slice.index_usize all «at»
      run.fits base.Small.Insts.Large_engineBaseHeldU32 d planes count
    | base.Ring.Wide =>
      let d ← Slice.index_usize all «at»
      run.fits base.Wide.Insts.Large_engineBaseHeldU64 d planes count
    | base.Ring.Q =>
      let d ← Slice.index_usize all «at»
      run.fits base.Q.Insts.Large_engineBaseHeldU32 d planes count
    | base.Ring.Huge =>
      let d ← Slice.index_usize all «at»
      run.fits base.Wide.Insts.Large_engineBaseHeldU64 d planes count
  else ok false

/-- [large_engine::run::values]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.values
  (terms : points.Terms) (node : program.Node) : Result Std.Usize := do
  let b ←
    program.Shape.Insts.CoreCmpPartialEqShape.eq node.shape program.Shape.Equal
  if b
  then ok 1#usize
  else points.Terms.values terms node.ring

/-- [large_engine::run::admits]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.admits_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Node) (given : Slice base.Data)
  (chosen : Slice base.Data) (iter : core.ops.range.Range Std.Usize)
  (first : Std.Usize) (second : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × Bool) (Std.Usize × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second, good))
  | some i =>
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    match node.op with
    | program.Op.Drawn _ => ok (cont (iter1, first, second, good))
    | program.Op.Given =>
      let i1 ← base.Ring.planes node.ring
      let b ← run.fits_at given first node.ring i1 node.count
      let first1 ← first + 1#usize
      ok (cont (iter1, first1, second, good && b))
    | program.Op.Chosen _ =>
      let i1 ← run.values t node
      let b ← run.fits_at chosen second node.ring i1 node.count
      let second1 ← second + 1#usize
      ok (cont (iter1, first, second1, good && b))
    | program.Op.Kept _ => ok (cont (iter1, first, second, good))
    | program.Op.Root _ => ok (cont (iter1, first, second, good))
    | program.Op.Iota _ => ok (cont (iter1, first, second, good))
    | program.Op.Sum _ _ => ok (cont (iter1, first, second, good))
    | program.Op.Parity _ => ok (cont (iter1, first, second, good))
    | program.Op.Cast _ => ok (cont (iter1, first, second, good))
    | program.Op.Part _ _ => ok (cont (iter1, first, second, good))
    | program.Op.Join _ => ok (cont (iter1, first, second, good))
    | program.Op.Pick _ _ => ok (cont (iter1, first, second, good))

/-- [large_engine::run::admits]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.admits_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec program.Node) (given : Slice base.Data)
  (chosen : Slice base.Data) (first : Std.Usize) (second : Std.Usize)
  (good : Bool) :
  Result (Std.Usize × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, first1, second1, good1) => run.admits_loop.body t v given
      chosen iter1 first1 second1 good1)
    (iter, first, second, good)

/-- [large_engine::run::admits]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.admits
  (plan : program.Plan) (given : Slice base.Data) (chosen : Slice base.Data) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len plan.nodes
  let (first, second, good) ←
    run.admits_loop { start := 0#usize, «end» := i } plan.terms plan.nodes
      given chosen 0#usize 0#usize true
  if good
  then
    let i1 := Slice.len given
    if first = i1
    then let i2 := Slice.len chosen
         ok (second = i2)
    else ok false
  else ok false

/-- [large_engine::run::names]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.names
  (keys1 : keys.Keys) (terms : points.Terms) (request : keys.Request)
  (salt : keys.Salt) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 request.kid
      salt.kid
  let (keys2, named) ←
    if b
    then
      do
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          request.setup salt.setup
      if b1
      then
        let named1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            request.setup keys1.name
        ok (keys1, named1)
      else ok (keys1, false)
    else ok (keys1, false)
  let b1 ← points.Terms.Insts.CoreCmpPartialEqTerms.eq keys2.terms terms
  if b1
  then
    if named
    then
      let i := alloc.vec.Vec.len request.salts
      if i = terms.n
      then
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) request.salts keys2.me
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a salt.bytes
      else ok false
    else ok false
  else ok false

/-- [large_engine::run::streams]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.streams
  (keys1 : keys.Keys) (plan : program.Plan) (rid : Array Std.U8 64#usize)
  (p : ((Array Std.U8 32#usize) × (Slice Std.U8))) :
  Result supply.Streams
  := do
  let (fresh, kept) := p
  let s ← lift (Array.to_slice rid)
  let i ← points.Terms.number plan.terms keys1.me
  let i1 ← lift (UScalar.cast .U8 i)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, kept ]))
  let a ← seed_engine.hash.short fresh (Rust.toStr "large-engine/own") s2
  let own ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s3 := alloc.vec.Vec.deref keys1.pairs
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) own
  let out ← supply.Streams.new (plan.terms, keys1.me) s3 a1 rid
  if plan.groups
  then
    let s4 := alloc.vec.Vec.deref keys1.groups
    let v ← wedge.streams s4 plan.terms keys1.me rid
    ok { out with groups := v }
  else ok out

/-- [large_engine::run::deal_all]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.deal_all_loop.body
  (t : points.Terms) (v : alloc.vec.Vec (program.Code × Std.Usize))
  (me : Std.Usize) (without : Std.U64) (rid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (streams : supply.Streams)
  (text1 : text.Text) (out : alloc.vec.Vec (alloc.vec.Vec base.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    text.Text × (alloc.vec.Vec (alloc.vec.Vec base.Data))) ((alloc.vec.Vec
    (alloc.vec.Vec base.Data)) × supply.Streams × text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, streams, text1))
  | some i =>
    let (c, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code
        × Std.Usize)) v i
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code
        × Std.Usize)) v i
    let s := alloc.vec.Vec.deref v
    let i2 ← supply.first t rid s i
    let (v1, streams1, text2) ←
      supply.deal t me streams (c, (i1, i2)) text1 without
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, streams1, text2, out1))

/-- [large_engine::run::deal_all]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.deal_all_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec (program.Code × Std.Usize)) (me : Std.Usize)
  (streams : supply.Streams) (text1 : text.Text) (without : Std.U64)
  (rid : Array Std.U8 64#usize) (out : alloc.vec.Vec (alloc.vec.Vec base.Data))
  :
  Result ((alloc.vec.Vec (alloc.vec.Vec base.Data)) × supply.Streams ×
    text.Text)
  := do
  loop
    (fun (iter1, streams1, text2, out1) => run.deal_all_loop.body t v me
      without rid iter1 streams1 text2 out1)
    (iter, streams, text1, out)

/-- [large_engine::run::deal_all]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.deal_all
  (plan : program.Plan) (p : (Std.Usize × (Array Std.U8 64#usize)))
  (streams : supply.Streams) (text1 : text.Text) (without : Std.U64) :
  Result ((alloc.vec.Vec (alloc.vec.Vec base.Data)) × supply.Streams ×
    text.Text)
  := do
  let (me, rid) := p
  let i := alloc.vec.Vec.len plan.pools
  let i1 ← i + 1#usize
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec base.Data) i1
  let i2 := alloc.vec.Vec.len plan.pools
  run.deal_all_loop { start := 0#usize, «end» := i2 } plan.terms plan.pools me
    streams text1 without rid out

/-- [large_engine::run::placed]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.placed_loop.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (given : alloc.vec.Vec base.Data) (out : alloc.vec.Vec base.Data)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data) × (alloc.vec.Vec base.Data) × Std.Usize) (alloc.vec.Vec
    base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    match n.op with
    | program.Op.Drawn _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Given =>
      let (d, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          base.Data) given «at»
      let (d1, d2) := core.mem.replace d base.Data.None
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          base.Data) out i
      let at1 ← «at» + 1#usize
      let out1 := index_mut_back1 d1
      let given1 := index_mut_back d2
      ok (cont (iter1, given1, out1, at1))
    | program.Op.Chosen _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Kept _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Root _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Iota _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Sum _ _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Parity _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Cast _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Part _ _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Join _ => ok (cont (iter1, given, out, «at»))
    | program.Op.Pick _ _ => ok (cont (iter1, given, out, «at»))

/-- [large_engine::run::placed]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.placed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (given : alloc.vec.Vec base.Data) (out : alloc.vec.Vec base.Data)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec base.Data)
  := do
  loop
    (fun (iter1, given1, out1, at1) => run.placed_loop.body v iter1 given1 out1
      at1)
    (iter, given, out, «at»)

/-- [large_engine::run::placed]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.placed
  (plan : program.Plan) (given : alloc.vec.Vec base.Data) :
  Result (alloc.vec.Vec base.Data)
  := do
  let i := alloc.vec.Vec.len plan.nodes
  let out ← alloc.vec.from_elem base.Data.Insts.CoreCloneClone base.Data.None i
  let i1 := alloc.vec.Vec.len plan.nodes
  run.placed_loop { start := 0#usize, «end» := i1 } plan.nodes given out
    0#usize

/-- [large_engine::run::choose]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.choose_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i4 : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (i5 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))) (alloc.vec.Vec
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some j =>
    let p ←
      places.dealt_by
        {
          terms := { n := i, f := i1, slots := i2, base := i3, numbers := a },
          nodes := v,
          steps := v1,
          pools := v2,
          last := i4,
          tests := v3,
          groups := b,
          values := b1
        } i5 j
    let runs1 ← alloc.vec.Vec.push runs p
    ok (cont (iter1, runs1))

/-- [large_engine::run::choose]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.choose_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i4 : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (i5 : Std.Usize)
  (runs : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  :
  Result (alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => run.choose_loop.body i i1 i2 i3 a v v1 v2 i4 v3 b b1
      i5 iter1 runs1)
    (iter, runs)

/-- [large_engine::run::choose]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.choose
  (plan : program.Plan) (p : (Std.Usize × Std.Usize))
  (streams : supply.Streams) (values : base.Data) (text1 : text.Text) :
  Result (base.Data × supply.Streams × text.Text)
  := do
  let (i, me) := p
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes i
  let runs :=
    alloc.vec.Vec.with_capacity ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
      Std.Usize) plan.terms.n
  let runs1 ←
    run.choose_loop { start := 0#usize, «end» := plan.terms.n } plan.terms.n
      plan.terms.f plan.terms.slots plan.terms.base plan.terms.numbers
      plan.nodes plan.steps plan.pools plan.last plan.tests plan.groups
      plan.values i runs
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      ((alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)) runs1 ()
  match node.ring with
  | base.Ring.Bit =>
    let p1 ← base.seen base.Bit.Insts.Large_engineBaseHeldU64 values
    let (p2, streams1, text2) ←
      supply.choose base.Bit.Insts.Large_engineBaseBaseU64 (plan.terms, me)
        streams (node.shape, s) p1 text1
    let d ← base.Bit.Insts.Large_engineBaseHeldU64.hold p2
    ok (d, streams1, text2)
  | base.Ring.Small =>
    let p1 ← base.seen base.Small.Insts.Large_engineBaseHeldU32 values
    let (p2, streams1, text2) ←
      supply.choose base.Small.Insts.Large_engineBaseBaseU32 (plan.terms, me)
        streams (node.shape, s) p1 text1
    let d ← base.Small.Insts.Large_engineBaseHeldU32.hold p2
    ok (d, streams1, text2)
  | base.Ring.Wide =>
    let p1 ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 values
    let (p2, streams1, text2) ←
      supply.choose base.Wide.Insts.Large_engineBaseBaseU64 (plan.terms, me)
        streams (node.shape, s) p1 text1
    let d ← base.Wide.Insts.Large_engineBaseHeldU64.hold p2
    ok (d, streams1, text2)
  | base.Ring.Q =>
    let p1 ← base.seen base.Q.Insts.Large_engineBaseHeldU32 values
    let (p2, streams1, text2) ←
      supply.choose base.Q.Insts.Large_engineBaseBaseU32 (plan.terms, me)
        streams (node.shape, s) p1 text1
    let d ← base.Q.Insts.Large_engineBaseHeldU32.hold p2
    ok (d, streams1, text2)
  | base.Ring.Huge =>
    let p1 ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 values
    let (p2, streams1, text2) ←
      supply.choose base.Wide.Insts.Large_engineBaseBaseU64 (plan.terms, me)
        streams (node.shape, s) p1 text1
    let d ← base.Wide.Insts.Large_engineBaseHeldU64.hold p2
    ok (d, streams1, text2)

/-- [large_engine::run::choose_all]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.choose_all_loop.body
  (t : points.Terms) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (me : Std.Usize)
  (chosen : Slice base.Data) (iter : core.ops.range.Range Std.Usize)
  (streams : supply.Streams) (text1 : text.Text)
  (out : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × supply.Streams ×
    text.Text × (alloc.vec.Vec base.Data)) ((alloc.vec.Vec base.Data) ×
    supply.Streams × text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, streams, text1))
  | some i1 =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i1
    match n.op with
    | program.Op.Drawn _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Given => ok (cont (iter1, streams, text1, out))
    | program.Op.Chosen _ =>
      let i2 := alloc.vec.Vec.len out
      let d ← Slice.index_usize chosen i2
      let (drafts, streams1, text2) ←
        run.choose
          {
            terms := t,
            nodes := v,
            steps := v1,
            pools := v2,
            last := i,
            tests := v3,
            groups := b,
            values := b1
          } (i1, me) streams d text1
      let out1 ← alloc.vec.Vec.push out drafts
      ok (cont (iter1, streams1, text2, out1))
    | program.Op.Kept _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Root _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Iota _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Sum _ _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Parity _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Cast _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Part _ _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Join _ => ok (cont (iter1, streams, text1, out))
    | program.Op.Pick _ _ => ok (cont (iter1, streams, text1, out))

/-- [large_engine::run::choose_all]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.choose_all_loop
  (iter : core.ops.range.Range Std.Usize) (t : points.Terms)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec (program.Code × Std.Usize)) (i : Std.Usize)
  (v3 : alloc.vec.Vec program.Test) (b : Bool) (b1 : Bool) (me : Std.Usize)
  (streams : supply.Streams) (chosen : Slice base.Data) (text1 : text.Text)
  (out : alloc.vec.Vec base.Data) :
  Result ((alloc.vec.Vec base.Data) × supply.Streams × text.Text)
  := do
  loop
    (fun (iter1, streams1, text2, out1) => run.choose_all_loop.body t v v1 v2 i
      v3 b b1 me chosen iter1 streams1 text2 out1)
    (iter, streams, text1, out)

/-- [large_engine::run::choose_all]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.choose_all
  (plan : program.Plan) (me : Std.Usize) (streams : supply.Streams)
  (chosen : Slice base.Data) (text1 : text.Text) :
  Result ((alloc.vec.Vec base.Data) × supply.Streams × text.Text)
  := do
  let i := Slice.len chosen
  let out := alloc.vec.Vec.with_capacity base.Data i
  let i1 := alloc.vec.Vec.len plan.nodes
  run.choose_all_loop { start := 0#usize, «end» := i1 } plan.terms plan.nodes
    plan.steps plan.pools plan.last plan.tests plan.groups plan.values me
    streams chosen text1 out

/-- [large_engine::run::read]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.read
  (text1 : text.Text) (t : (base.Ring × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (alloc.vec.Vec base.Data))
  := do
  let (ring, planes, count) := t
  match ring with
  | base.Ring.Bit =>
    let i ← base.Ring.bits base.Ring.Bit
    let (r, text2) ←
      text.Text.take_all base.Bit.Insts.Large_engineBaseBaseU64 text1 planes
        count i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d ← base.Bit.Insts.Large_engineBaseHeldU64.hold val
      let out1 ← alloc.vec.Vec.push out d
      ok (core.result.Result.Ok (), text2, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, text2, out)
  | base.Ring.Small =>
    let i ← base.Ring.bits base.Ring.Small
    let (r, text2) ←
      text.Text.take_all base.Small.Insts.Large_engineBaseBaseU32 text1 planes
        count i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d ← base.Small.Insts.Large_engineBaseHeldU32.hold val
      let out1 ← alloc.vec.Vec.push out d
      ok (core.result.Result.Ok (), text2, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, text2, out)
  | base.Ring.Wide =>
    let i ← base.Ring.bits base.Ring.Wide
    let (r, text2) ←
      text.Text.take_all base.Wide.Insts.Large_engineBaseBaseU64 text1 planes
        count i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d ← base.Wide.Insts.Large_engineBaseHeldU64.hold val
      let out1 ← alloc.vec.Vec.push out d
      ok (core.result.Result.Ok (), text2, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, text2, out)
  | base.Ring.Q =>
    let i ← base.Ring.bits base.Ring.Q
    let (r, text2) ←
      text.Text.take_all base.Q.Insts.Large_engineBaseBaseU32 text1 planes
        count i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d ← base.Q.Insts.Large_engineBaseHeldU32.hold val
      let out1 ← alloc.vec.Vec.push out d
      ok (core.result.Result.Ok (), text2, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, text2, out)
  | base.Ring.Huge =>
    let i ← base.Ring.bits base.Ring.Huge
    let (r, text2) ←
      text.Text.take_all base.Wide.Insts.Large_engineBaseBaseU64 text1 planes
        count i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d ← base.Wide.Insts.Large_engineBaseHeldU64.hold val
      let out1 ← alloc.vec.Vec.push out d
      ok (core.result.Result.Ok (), text2, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, text2, out)

/-- [large_engine::run::read_all]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.read_all_loop.body
  (sizes : Slice (base.Ring × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (text1 : text.Text)
  (out : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (alloc.vec.Vec base.Data)) ((core.result.Result Unit seed_engine.Abort) ×
    text.Text × (alloc.vec.Vec base.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), text1, out))
  | some i =>
    let t ← Slice.index_usize sizes i
    let (r, text2, out1) ← run.read text1 t out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, text2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, text2, out1))

/-- [large_engine::run::read_all]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.read_all_loop
  (iter : core.ops.range.Range Std.Usize) (text1 : text.Text)
  (sizes : Slice (base.Ring × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (alloc.vec.Vec base.Data))
  := do
  loop
    (fun (iter1, text2, out1) => run.read_all_loop.body sizes iter1 text2 out1)
    (iter, text1, out)

/-- [large_engine::run::read_all]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.read_all
  (text1 : text.Text) (sizes : Slice (base.Ring × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text ×
    (alloc.vec.Vec base.Data))
  := do
  let i := Slice.len sizes
  run.read_all_loop { start := 0#usize, «end» := i } text1 sizes out

/-- [large_engine::run::first_slot]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.first_slot
  (ring : base.Ring) (slots : base.Data) : Result base.Data := do
  match ring with
  | base.Ring.Bit =>
    let p ← base.seen base.Bit.Insts.Large_engineBaseHeldU64 slots
    let i ← base.Ring.planes base.Ring.Bit
    let p1 ←
      base.Planes.rows base.Bit.Insts.Large_engineBaseBaseU64 p 0#usize i
    base.Bit.Insts.Large_engineBaseHeldU64.hold p1
  | base.Ring.Small =>
    let p ← base.seen base.Small.Insts.Large_engineBaseHeldU32 slots
    let i ← base.Ring.planes base.Ring.Small
    let p1 ←
      base.Planes.rows base.Small.Insts.Large_engineBaseBaseU32 p 0#usize i
    base.Small.Insts.Large_engineBaseHeldU32.hold p1
  | base.Ring.Wide =>
    let p ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 slots
    let i ← base.Ring.planes base.Ring.Wide
    let p1 ←
      base.Planes.rows base.Wide.Insts.Large_engineBaseBaseU64 p 0#usize i
    base.Wide.Insts.Large_engineBaseHeldU64.hold p1
  | base.Ring.Q =>
    let p ← base.seen base.Q.Insts.Large_engineBaseHeldU32 slots
    let i ← base.Ring.planes base.Ring.Q
    let p1 ← base.Planes.rows base.Q.Insts.Large_engineBaseBaseU32 p 0#usize i
    base.Q.Insts.Large_engineBaseHeldU32.hold p1
  | base.Ring.Huge =>
    let p ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 slots
    let i ← base.Ring.planes base.Ring.Huge
    let p1 ←
      base.Planes.rows base.Wide.Insts.Large_engineBaseBaseU64 p 0#usize i
    base.Wide.Insts.Large_engineBaseHeldU64.hold p1

/-- [large_engine::run::pad]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.pad
  (me : Std.Usize) (pads : Slice mldsa.keccak.Stream) (x : base.Data) :
  Result ((Slice mldsa.keccak.Stream) × base.Data)
  := do
  match x with
  | base.Data.None => ok (pads, base.Data.None)
  | base.Data.Bit x1 =>
    let (pads1, x2) ←
      macs.add_pads base.Bit.Insts.Large_engineBaseBaseU64 me pads x1
    ok (pads1, base.Data.Bit x2)
  | base.Data.Small x1 =>
    let (pads1, x2) ←
      macs.add_pads base.Small.Insts.Large_engineBaseBaseU32 me pads x1
    ok (pads1, base.Data.Small x2)
  | base.Data.Wide x1 =>
    let (pads1, x2) ←
      macs.add_pads base.Wide.Insts.Large_engineBaseBaseU64 me pads x1
    ok (pads1, base.Data.Wide x2)
  | base.Data.Q x1 =>
    let (pads1, x2) ←
      macs.add_pads base.Q.Insts.Large_engineBaseBaseU32 me pads x1
    ok (pads1, base.Data.Q x2)
  | base.Data.Huge x1 =>
    let (pads1, x2) ←
      macs.add_pads base.Huge.Insts.Large_engineBaseBaseU128 me pads x1
    ok (pads1, base.Data.Huge x2)

/-- [large_engine::run::{large_engine::run::Run}::begin]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.begin
  (keys1 : keys.Keys) (plan : program.Plan) (p : (keys.Request × keys.Salt))
  (p1 : ((alloc.vec.Vec base.Data) × (alloc.vec.Vec base.Data)))
  (fresh : Array Std.U8 32#usize) (without : Std.U64) :
  Result (core.result.Result (run.Run × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (request, salt) := p
  let (given, chosen) := p1
  let (b, served) ←
    if plan.groups
    then do
         let b1 ← keys.Keys.has_groups keys1
         ok (true, b1)
    else ok (false, true)
  let b1 ← run.names keys1 plan.terms request salt
  if b1
  then
    let s := alloc.vec.Vec.deref given
    let s1 := alloc.vec.Vec.deref chosen
    let b2 ← run.admits { plan with groups := b } s s1
    if b2
    then
      if served
      then
        let s2 ← lift (Array.to_slice fresh)
        let b3 ← keys.blank s2
        if b3
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let rid ← keys.Request.name request { plan with groups := b }
          let text1 ← text.Text.Insts.CoreDefaultDefault.default
          let out ←
            macs.put_macs keys1 macs.JOIN rid (alloc.vec.Vec.new Std.U8)
              without
          let kept ← run.stored keys1
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) kept
          let s3 := alloc.vec.Vec.deref v
          let streams ←
            run.streams keys1 { plan with groups := b } rid (fresh, s3)
          let (drafts, streams1, text2) ←
            run.deal_all { plan with groups := b } (keys1.me, rid) streams
              text1 without
          let s4 := alloc.vec.Vec.deref chosen
          let (v1, _, text3) ←
            run.choose_all { plan with groups := b } keys1.me streams1 s4 text2
          let drafts1 ← alloc.vec.Vec.push drafts v1
          let points1 ← run.placed { plan with groups := b } given
          let out1 ← text.Text.end text3 out
          let t ← supply.Turns.Insts.CoreDefaultDefault.default
          let a := Array.repeat 32#usize 0#u8
          ok (core.result.Result.Ok
            ({
               plan := { plan with groups := b },
               me := keys1.me,
               keys := kept,
               points := points1,
               drafts := drafts1,
               turns := t,
               view := rid,
               round := 1#usize,
               note := a,
               prover := none,
               listed := (alloc.vec.Vec.new base.Data),
               last := (alloc.vec.Vec.new base.Data),
               stopped := false,
               without
             }, out1))
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::run::{large_engine::run::Run}::start]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.start
  (keys1 : keys.Keys) (plan : program.Plan) (request : keys.Request)
  (salt : keys.Salt)
  (p : ((alloc.vec.Vec base.Data) × (alloc.vec.Vec base.Data)))
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (run.Run × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  run.Run.begin keys1 plan (request, salt) p fresh 0#u64

/-- [large_engine::run::{large_engine::run::Run}::draft]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.draft
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (words : program.Words)
  (part : Std.Usize) (count : Std.Usize) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      base.Data)) self.drafts words.pool
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data) v
      part
  let p ← base.seen baseHeldInst d
  base.Planes.part baseHeldInst.BaseInst p words.at count

/-- [large_engine::run::{large_engine::run::Run}::open_any]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.open_any
  (self : run.Run) (ring : base.Ring) (y : base.Data) (cover : program.Words)
  (text1 : text.Text) :
  Result text.Text
  := do
  match ring with
  | base.Ring.Bit =>
    let p ← base.seen base.Bit.Insts.Large_engineBaseHeldU64 y
    let x ←
      base.Planes.Insts.CoreCloneClone.clone base.Bit.Insts.CoreCloneClone
        base.Bit.Insts.Large_engineBaseBaseU64 core.clone.CloneU64 p
    let i ← base.Ring.degree base.Ring.Bit
    let p1 ←
      run.Run.draft base.Bit.Insts.Large_engineBaseHeldU64 self cover 0#usize i
    let i1 ← base.Bit.Insts.Large_engineBaseBaseU64.neg 1#u64
    let x1 ←
      base.Planes.add_scaled base.Bit.Insts.Large_engineBaseBaseU64 x p1 i1
    let i2 ← base.Ring.bits base.Ring.Bit
    text.Text.put_all base.Bit.Insts.Large_engineBaseBaseU64 text1 x1 i2
  | base.Ring.Small =>
    let p ← base.seen base.Small.Insts.Large_engineBaseHeldU32 y
    let x ←
      base.Planes.Insts.CoreCloneClone.clone base.Small.Insts.CoreCloneClone
        base.Small.Insts.Large_engineBaseBaseU32 core.clone.CloneU32 p
    let i ← base.Ring.degree base.Ring.Small
    let p1 ←
      run.Run.draft base.Small.Insts.Large_engineBaseHeldU32 self cover 0#usize
        i
    let i1 ← base.Small.Insts.Large_engineBaseBaseU32.neg 1#u64
    let x1 ←
      base.Planes.add_scaled base.Small.Insts.Large_engineBaseBaseU32 x p1 i1
    let i2 ← base.Ring.bits base.Ring.Small
    text.Text.put_all base.Small.Insts.Large_engineBaseBaseU32 text1 x1 i2
  | base.Ring.Wide =>
    let p ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 y
    let x ←
      base.Planes.Insts.CoreCloneClone.clone base.Wide.Insts.CoreCloneClone
        base.Wide.Insts.Large_engineBaseBaseU64 core.clone.CloneU64 p
    let i ← base.Ring.degree base.Ring.Wide
    let p1 ←
      run.Run.draft base.Wide.Insts.Large_engineBaseHeldU64 self cover 0#usize
        i
    let i1 ← base.Wide.Insts.Large_engineBaseBaseU64.neg 1#u64
    let x1 ←
      base.Planes.add_scaled base.Wide.Insts.Large_engineBaseBaseU64 x p1 i1
    let i2 ← base.Ring.bits base.Ring.Wide
    text.Text.put_all base.Wide.Insts.Large_engineBaseBaseU64 text1 x1 i2
  | base.Ring.Q =>
    let p ← base.seen base.Q.Insts.Large_engineBaseHeldU32 y
    let x ←
      base.Planes.Insts.CoreCloneClone.clone base.Q.Insts.CoreCloneClone
        base.Q.Insts.Large_engineBaseBaseU32 core.clone.CloneU32 p
    let i ← base.Ring.degree base.Ring.Q
    let p1 ←
      run.Run.draft base.Q.Insts.Large_engineBaseHeldU32 self cover 0#usize i
    let i1 ← base.Q.Insts.Large_engineBaseBaseU32.neg 1#u64
    let x1 ←
      base.Planes.add_scaled base.Q.Insts.Large_engineBaseBaseU32 x p1 i1
    let i2 ← base.Ring.bits base.Ring.Q
    text.Text.put_all base.Q.Insts.Large_engineBaseBaseU32 text1 x1 i2
  | base.Ring.Huge =>
    let p ← base.seen base.Wide.Insts.Large_engineBaseHeldU64 y
    let x ←
      base.Planes.Insts.CoreCloneClone.clone base.Wide.Insts.CoreCloneClone
        base.Wide.Insts.Large_engineBaseBaseU64 core.clone.CloneU64 p
    let i ← base.Ring.degree base.Ring.Huge
    let p1 ←
      run.Run.draft base.Wide.Insts.Large_engineBaseHeldU64 self cover 0#usize
        i
    let i1 ← base.Wide.Insts.Large_engineBaseBaseU64.neg 1#u64
    let x1 ←
      base.Planes.add_scaled base.Wide.Insts.Large_engineBaseBaseU64 x p1 i1
    let i2 ← base.Ring.bits base.Ring.Huge
    text.Text.put_all base.Wide.Insts.Large_engineBaseBaseU64 text1 x1 i2

/-- [large_engine::run::{large_engine::run::Run}::open]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.open_loop.body
  (self : run.Run) (tests : Slice program.Test) (y : Slice base.Data)
  (iter : core.ops.range.Range Std.Usize) (text1 : text.Text)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    Std.Usize) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done text1)
  | some i =>
    let t ← Slice.index_usize tests i
    match t.rows with
    | none => ok (cont (iter1, text1, «at»))
    | some rows =>
      let t1 ← Slice.index_usize tests i
      let d ← Slice.index_usize y «at»
      let text2 ← run.Run.open_any self t1.ring d rows.cover text1
      let at1 ← «at» + 1#usize
      ok (cont (iter1, text2, at1))

/-- [large_engine::run::{large_engine::run::Run}::open]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (tests : Slice program.Test) (y : Slice base.Data) (text1 : text.Text)
  («at» : Std.Usize) :
  Result text.Text
  := do
  loop
    (fun (iter1, text2, at1) => run.Run.open_loop.body self tests y iter1 text2
      at1)
    (iter, text1, «at»)

/-- [large_engine::run::{large_engine::run::Run}::open]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.open
  (self : run.Run) (tests : Slice program.Test) (y : Slice base.Data)
  (text1 : text.Text) :
  Result text.Text
  := do
  let i := Slice.len tests
  run.Run.open_loop { start := 0#usize, «end» := i } self tests y text1 0#usize

/-- [large_engine::run::{large_engine::run::Run}::padded]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.padded_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec base.Data) (pads : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data) × (alloc.vec.Vec mldsa.keccak.Stream)) (alloc.vec.Vec
    base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pads)
    let (d, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice base.Data)
        x i1
    let (s1, d1) ← run.pad i s d
    let x1 := index_mut_back d1
    let pads1 := deref_mut_back s1
    ok (cont (iter1, x1, pads1))

/-- [large_engine::run::{large_engine::run::Run}::padded]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.padded_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (x : alloc.vec.Vec base.Data) (pads : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (alloc.vec.Vec base.Data)
  := do
  loop
    (fun (iter1, x1, pads1) => run.Run.padded_loop.body i iter1 x1 pads1)
    (iter, x, pads)

/-- [large_engine::run::{large_engine::run::Run}::padded]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.padded
  (self : run.Run) (keys1 : keys.Keys) (x : alloc.vec.Vec base.Data)
  (text1 : text.Text) :
  Result text.Text
  := do
  let pads ← macs.pads keys1 self.round self.view
  let i := alloc.vec.Vec.len x
  let x1 ← run.Run.padded_loop { start := 0#usize, «end» := i } self.me x pads
  let s := alloc.vec.Vec.deref x1
  macs.put text1 s

/-- [large_engine::run::{large_engine::run::Run}::off]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.off (self : run.Run) (rule1 : Std.U64) : Result Bool := do
  rule.off self.without rule1

/-- [large_engine::run::{large_engine::run::Run}::list_name]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.list_name
  (self : run.Run) (stage : places.Stage) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Last
  let view ←
    if b
    then
      do
      let i ← rule.LAST_SUM
      let b1 ← run.Run.off self i
      if b1
      then
        let s ← lift (Array.to_slice self.note)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
        seed_engine.hash.digest (Rust.toStr "large-engine/lab") s1
      else ok self.view
    else ok self.view
  let b1 ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Last
  let i ← lift (UScalar.cast_fromBool .U8 b1)
  macs.list_name i view

/-- [large_engine::run::{large_engine::run::Run}::prove]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.prove_loop.body
  (v : alloc.vec.Vec program.Test) (v1 : alloc.vec.Vec base.Data)
  (iter : core.ops.range.Range Std.Usize) (v2 : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data)) (alloc.vec.Vec base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Test)
        v i
    match t.rows with
    | none => ok (cont (iter1, v2))
    | some rows =>
      let i1 := rows.last
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data)
          v1 i1
      let d1 ← base.Data.Insts.CoreCloneClone.clone d
      let v3 ← alloc.vec.Vec.push v2 d1
      ok (cont (iter1, v3))

/-- [large_engine::run::{large_engine::run::Run}::prove]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.prove_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Test)
  (v1 : alloc.vec.Vec base.Data) (v2 : alloc.vec.Vec base.Data) :
  Result (alloc.vec.Vec base.Data)
  := do
  loop
    (fun (iter1, v3) => run.Run.prove_loop.body v v1 iter1 v3)
    (iter, v2)

/-- [large_engine::run::{large_engine::run::Run}::prove]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.prove
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (prover : check.Prover) (out : alloc.vec.Vec Std.U8) (text1 : text.Text) :
  Result (run.Run × check.Prover × (alloc.vec.Vec Std.U8) × text.Text)
  := do
  match stage with
  | places.Stage.Deal => ok (self, prover, out, text1)
  | places.Stage.Places => ok (self, prover, out, text1)
  | places.Stage.Notes => ok (self, prover, out, text1)
  | places.Stage.Level l =>
    let s := alloc.vec.Vec.deref self.points
    let (v, prover1) ← check.Prover.level prover self.plan s l
    let text2 ← run.Run.padded self keys1 v text1
    ok (self, prover1, out, text2)
  | places.Stage.Echo => ok (self, prover, out, text1)
  | places.Stage.Form =>
    let s := alloc.vec.Vec.deref self.points
    let (v, prover1) ← check.Prover.form prover self.plan s self.view
    let a ← run.Run.list_name { self with listed := v } places.Stage.Form
    let s1 := alloc.vec.Vec.deref v
    let out1 ← list.send keys1 a s1 self.without
    let s2 := alloc.vec.Vec.deref self.plan.tests
    let v1 ← check.Prover.open prover1 self.plan
    let s3 := alloc.vec.Vec.deref v1
    let text2 ← run.Run.open { self with listed := v } s2 s3 text1
    ok ({ self with listed := v }, prover1, out1, text2)
  | places.Stage.Blind =>
    let s := alloc.vec.Vec.deref self.points
    let s1 := alloc.vec.Vec.deref self.last
    let (v, prover1) ← check.Prover.blind prover self.plan s s1
    let text2 ← run.Run.padded self keys1 v text1
    ok (self, prover1, out, text2)
  | places.Stage.Last =>
    let v ← alloc.vec.Vec.clear Global self.listed
    let i := alloc.vec.Vec.len self.plan.tests
    let v1 ←
      run.Run.prove_loop { start := 0#usize, «end» := i } self.plan.tests
        self.points v
    let a ← run.Run.list_name { self with listed := v1 } places.Stage.Last
    let s := alloc.vec.Vec.deref v1
    let out1 ← list.send keys1 a s self.without
    ok ({ self with listed := v1 }, prover, out1, text1)
  | places.Stage.Over => ok (self, prover, out, text1)

/-- [large_engine::run::{large_engine::run::Run}::send_check]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_check
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (out : alloc.vec.Vec Std.U8) (text1 : text.Text) :
  Result (run.Run × (alloc.vec.Vec Std.U8) × text.Text)
  := do
  let (o, o1) := core.option.Option.take self.prover
  match o with
  | none => ok ({ self with prover := o1 }, out, text1)
  | some prover =>
    let (self1, prover1, out1, text2) ←
      run.Run.prove { self with prover := o1 } keys1 stage prover out text1
    ok ({ self1 with prover := (some prover1) }, out1, text2)

/-- [large_engine::run::{large_engine::run::Run}::send_note]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_note
  (self : run.Run) (stage : places.Stage) (fresh : Array Std.U8 32#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (run.Run × (alloc.vec.Vec Std.U8))
  := do
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Notes
  if b
  then
    let i ← points.Terms.number self.plan.terms self.me
    let number ← lift (UScalar.cast .U8 i)
    let s ← lift (Array.to_slice self.view)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ number ]))
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
    let s2 := alloc.vec.Vec.deref v
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let a ← seed_engine.hash.short fresh (Rust.toStr "large-engine/note") s3
    let a1 ← ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a
    let s4 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
    ok ({ self with note := a1 }, out1)
  else ok (self, out)

/-- [large_engine::run::{large_engine::run::Run}::send_values]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_values
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (step : program.Step)
  (p : (program.To × program.Words)) (pads : Slice mldsa.keccak.Stream)
  (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let («to», words) := p
  let v ← supply.weights baseHeldInst.BaseInst self.plan.terms self.me
  let s := alloc.vec.Vec.deref v
  let read ← supply.reader baseHeldInst.BaseInst self.plan.terms s
  let i ← places.sent self.plan step
  let read1 ← base.Matrix.keep read i
  let s1 := alloc.vec.Vec.deref self.points
  let p1 ← places.form baseHeldInst s1 step.form step.count
  let x ← base.Matrix.times baseHeldInst.BaseInst read1 p1
  let v1 ← supply.weights baseHeldInst.BaseInst self.plan.terms self.me
  let s2 := alloc.vec.Vec.deref v1
  let read2 ← supply.reader baseHeldInst.BaseInst self.plan.terms s2
  let i1 ← places.held step
  let read3 ← base.Matrix.keep read2 i1
  let i2 := step.out
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i2
  let p2 ← run.Run.draft baseHeldInst self words 0#usize n.count
  let masks ← base.Matrix.times baseHeldInst.BaseInst read3 p2
  let i3 ← baseHeldInst.BaseInst.neg 1#u64
  let (x1, _) ← places.carry baseHeldInst.BaseInst «to» x masks false i3
  let (pads1, x2) ← macs.add_pads baseHeldInst.BaseInst self.me pads x1
  let r ← baseHeldInst.BaseInst.RING
  let i4 ← base.Ring.bits r
  let text2 ← text.Text.put_all baseHeldInst.BaseInst text1 x2 i4
  ok (pads1, text2)

/-- [large_engine::run::{large_engine::run::Run}::masks]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.masks
  (self : run.Run) (step : program.Step) (p : (program.To × program.Words)) :
  Result base.Data
  := do
  let («to», words) := p
  let i := step.out
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq node.ring base.Ring.Huge
  let drafts ←
    if b
    then
      do
      let p1 ←
        run.Run.draft base.Huge.Insts.Large_engineBaseHeldU128 self words
          0#usize node.count
      base.Huge.Insts.Large_engineBaseHeldU128.hold p1
    else
      match node.ring with
      | base.Ring.Bit =>
        do
        let p1 ←
          run.Run.draft base.Bit.Insts.Large_engineBaseHeldU64 self words
            0#usize node.count
        base.Bit.Insts.Large_engineBaseHeldU64.hold p1
      | base.Ring.Small =>
        do
        let p1 ←
          run.Run.draft base.Small.Insts.Large_engineBaseHeldU32 self words
            0#usize node.count
        base.Small.Insts.Large_engineBaseHeldU32.hold p1
      | base.Ring.Wide =>
        do
        let p1 ←
          run.Run.draft base.Wide.Insts.Large_engineBaseHeldU64 self words
            0#usize node.count
        base.Wide.Insts.Large_engineBaseHeldU64.hold p1
      | base.Ring.Q =>
        do
        let p1 ←
          run.Run.draft base.Q.Insts.Large_engineBaseHeldU32 self words 0#usize
            node.count
        base.Q.Insts.Large_engineBaseHeldU32.hold p1
      | base.Ring.Huge =>
        do
        let p1 ←
          run.Run.draft base.Wide.Insts.Large_engineBaseHeldU64 self words
            0#usize node.count
        base.Wide.Insts.Large_engineBaseHeldU64.hold p1
  let b1 ← program.To.wide «to»
  if b1
  then places.image drafts
  else ok drafts

/-- [large_engine::run::{large_engine::run::Run}::send_seated]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.send_seated_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) («to» : program.To)
  (masks : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ← i / x.count
    let t ← i % x.count
    let (plane, wire) ← places.seat «to» x.count v t
    let (s, plane_mut_back) ← base.Planes.plane_mut baseHeldInst.BaseInst x v
    let s1 ← base.Planes.plane baseHeldInst.BaseInst masks plane
    let i1 ← baseHeldInst.BaseInst.get s1 wire
    let i2 ← baseHeldInst.BaseInst.neg i1
    let s2 ← baseHeldInst.BaseInst.put s t i2
    let x1 := plane_mut_back s2
    ok (cont (iter1, x1))

/-- [large_engine::run::{large_engine::run::Run}::send_seated]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.send_seated_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  («to» : program.To) (x : base.Planes B Clause0_Clause0_Word)
  (masks : base.Planes B Clause0_Clause0_Word) :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, x1) => run.Run.send_seated_loop.body baseHeldInst «to» masks
      iter1 x1)
    (iter, x)

/-- [large_engine::run::{large_engine::run::Run}::send_seated]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_seated
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (step : program.Step)
  (p : (program.To × program.Words)) (pads : Slice mldsa.keccak.Stream)
  (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let («to», _) := p
  let weights ← supply.weights baseHeldInst.BaseInst self.plan.terms self.me
  let s := alloc.vec.Vec.deref weights
  let read ← supply.reader baseHeldInst.BaseInst self.plan.terms s
  let i ← places.sent self.plan step
  let read1 ← base.Matrix.keep read i
  let s1 := alloc.vec.Vec.deref self.points
  let p1 ← places.form baseHeldInst s1 step.form step.count
  let x ← base.Matrix.times baseHeldInst.BaseInst read1 p1
  let masks ← run.Run.masks self step p
  let s2 := alloc.vec.Vec.deref weights
  let m ← places.seats baseHeldInst.BaseInst self.plan.terms «to» s2
  let p2 ← base.seen baseHeldInst masks
  let masks1 ← base.Matrix.times baseHeldInst.BaseInst m p2
  let i1 ← x.planes * x.count
  let x1 ←
    run.Run.send_seated_loop baseHeldInst { start := 0#usize, «end» := i1 }
      «to» x masks1
  let (pads1, x2) ← macs.add_pads baseHeldInst.BaseInst self.me pads x1
  let r ← baseHeldInst.BaseInst.RING
  let i2 ← base.Ring.bits r
  let text2 ← text.Text.put_all baseHeldInst.BaseInst text1 x2 i2
  ok (pads1, text2)

/-- [large_engine::run::{large_engine::run::Run}::values]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.values
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : run.Run) (x : base.Planes B Clause0_Word) (bits : Std.Usize)
  (pads : Slice mldsa.keccak.Stream) (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let v ← supply.weights baseBaseInst self.plan.terms self.me
  let s := alloc.vec.Vec.deref v
  let m ← supply.reader baseBaseInst self.plan.terms s
  let x1 ← base.Matrix.times baseBaseInst m x
  let (pads1, x2) ← macs.add_pads baseBaseInst self.me pads x1
  let text2 ← text.Text.put_all baseBaseInst text1 x2 bits
  ok (pads1, text2)

/-- [large_engine::run::{large_engine::run::Run}::send_square]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_square
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run)
  (rho : base.Planes B Clause0_Clause0_Word)
  (t : (Std.Usize × Std.Usize × (Option program.Words)))
  (pads : Slice mldsa.keccak.Stream) (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let (m, count, zero) := t
  let x ←
    base.Planes.Insts.CoreCloneClone.clone
      baseHeldInst.BaseInst.coremarkerCopyInst.cloneInst baseHeldInst.BaseInst
      baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
      rho
  let x1 ← points.add_product baseHeldInst.BaseInst x rho rho
  match zero with
  | none => run.Run.values baseHeldInst.BaseInst self x1 m pads text1
  | some zero1 =>
    let p ← run.Run.draft baseHeldInst self zero1 0#usize count
    let i ← baseHeldInst.BaseInst.neg 1#u64
    let x2 ← base.Planes.add_scaled baseHeldInst.BaseInst x1 p i
    let text2 ← text.Text.put_all baseHeldInst.BaseInst text1 x2 m
    ok (pads, text2)

/-- [large_engine::run::{large_engine::run::Run}::send_form]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_form
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (step : program.Step)
  (rho : base.Planes B Clause0_Clause0_Word)
  (t : (Bool × program.Words × Bool)) (pads : Slice mldsa.keccak.Stream)
  (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let (formed, words, covered) := t
  if formed
  then
    let s := alloc.vec.Vec.deref self.points
    let x ←
      places.form base.Bit.Insts.Large_engineBaseHeldU64 s step.form step.count
    if covered
    then
      let p ←
        run.Run.draft base.Bit.Insts.Large_engineBaseHeldU64 self words 1#usize
          step.count
      let x1 ←
        base.Planes.add_scaled base.Bit.Insts.Large_engineBaseBaseU64 x p 1#u64
      let text2 ←
        text.Text.put_all base.Bit.Insts.Large_engineBaseBaseU64 text1 x1
          1#usize
      ok (pads, text2)
    else
      let p ← supply.parity baseHeldInst.BaseInst rho
      let x1 ←
        base.Planes.add_scaled base.Bit.Insts.Large_engineBaseBaseU64 x p 1#u64
      run.Run.values base.Bit.Insts.Large_engineBaseBaseU64 self x1 1#usize
        pads text1
  else ok (pads, text1)

/-- [large_engine::run::{large_engine::run::Run}::send_gate]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_gate
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (step : program.Step)
  (words : program.Words) (pads : Slice mldsa.keccak.Stream)
  (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let s := alloc.vec.Vec.deref self.points
  let x ← places.form baseHeldInst s step.form step.count
  let i ← lift (UScalar.cast_fromBool .Usize (¬ self.plan.values))
  let p ← run.Run.draft baseHeldInst self words i step.count
  let i1 ← baseHeldInst.BaseInst.neg 1#u64
  let x1 ← base.Planes.add_scaled baseHeldInst.BaseInst x p i1
  if self.plan.values
  then
    let r ← baseHeldInst.BaseInst.RING
    let i2 ← base.Ring.bits r
    run.Run.values baseHeldInst.BaseInst self x1 i2 pads text1
  else
    let r ← baseHeldInst.BaseInst.RING
    let i2 ← base.Ring.bits r
    let text2 ← text.Text.put_all baseHeldInst.BaseInst text1 x1 i2
    ok (pads, text2)

/-- [large_engine::run::{large_engine::run::Run}::send_step]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_step
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (step : program.Step)
  (pads : Slice mldsa.keccak.Stream) (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  match step.kind with
  | program.Kind.Gate words =>
    run.Run.send_gate baseHeldInst self step words pads text1
  | program.Kind.Lift m rho formed words zero w =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data)
        self.points rho
    let rho1 ← base.seen baseHeldInst d
    let b := core.option.Option.is_some zero
    let (pads1, text2) ←
      run.Run.send_form baseHeldInst self
        { step with kind := (program.Kind.Lift m rho formed words zero w) }
        rho1 (formed, words, b) pads text1
    run.Run.send_square baseHeldInst self rho1 (m, step.count, zero) pads1
      text2
  | program.Kind.Values «to» words =>
    let b ← program.To.Insts.CoreCmpPartialEqTo.eq «to» program.To.Packed
    if b
    then run.Run.send_seated baseHeldInst self step («to», words) pads text1
    else
      let b1 ← program.To.wide «to»
      if b1
      then run.Run.send_seated baseHeldInst self step («to», words) pads text1
      else run.Run.send_values baseHeldInst self step («to», words) pads text1

/-- [large_engine::run::{large_engine::run::Run}::send_class]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.send_class_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pads : Slice mldsa.keccak.Stream)
  (text1 : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    mldsa.keccak.Stream) × text.Text) ((Slice mldsa.keccak.Stream) ×
    text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, text1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps i1
    let (pads1, text2) ← run.Run.send_step baseHeldInst self s pads text1
    ok (cont (iter1, pads1, text2))

/-- [large_engine::run::{large_engine::run::Run}::send_class]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.send_class_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (v : alloc.vec.Vec Std.Usize)
  (pads : Slice mldsa.keccak.Stream) (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  loop
    (fun (iter1, pads1, text2) => run.Run.send_class_loop.body baseHeldInst
      self v iter1 pads1 text2)
    (iter, pads, text1)

/-- [large_engine::run::{large_engine::run::Run}::send_class]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_class
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) («class» : places.Class)
  (pads : Slice mldsa.keccak.Stream) (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  let i := alloc.vec.Vec.len «class».steps
  run.Run.send_class_loop baseHeldInst { start := 0#usize, «end» := i } self
    «class».steps pads text1

/-- [large_engine::run::{large_engine::run::Run}::send_any]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_any
  (self : run.Run) («class» : places.Class) (pads : Slice mldsa.keccak.Stream)
  (text1 : text.Text) :
  Result ((Slice mldsa.keccak.Stream) × text.Text)
  := do
  match «class».ring with
  | base.Ring.Bit =>
    run.Run.send_class base.Bit.Insts.Large_engineBaseHeldU64 self «class» pads
      text1
  | base.Ring.Small =>
    run.Run.send_class base.Small.Insts.Large_engineBaseHeldU32 self «class»
      pads text1
  | base.Ring.Wide =>
    run.Run.send_class base.Wide.Insts.Large_engineBaseHeldU64 self «class»
      pads text1
  | base.Ring.Q =>
    run.Run.send_class base.Q.Insts.Large_engineBaseHeldU32 self «class» pads
      text1
  | base.Ring.Huge =>
    run.Run.send_class base.Wide.Insts.Large_engineBaseHeldU64 self «class»
      pads text1

/-- [large_engine::run::{large_engine::run::Run}::pads]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.pads
  (self : run.Run) (keys1 : keys.Keys) (classes : Slice places.Class) :
  Result (alloc.vec.Vec mldsa.keccak.Stream)
  := do
  if self.plan.values
  then macs.pads keys1 self.round self.view
  else
    let b ← core.slice.Slice.is_empty classes
    if b
    then ok (alloc.vec.Vec.new mldsa.keccak.Stream)
    else
      let i := Slice.len classes
      let i1 ← i - 1#usize
      let c ← Slice.index_usize classes i1
      if c.kind = 2#usize
      then macs.pads keys1 self.round self.view
      else ok (alloc.vec.Vec.new mldsa.keccak.Stream)

/-- [large_engine::run::{large_engine::run::Run}::send_places]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.send_places_loop.body
  (p : program.Plan) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec base.Data)
  (v1 : alloc.vec.Vec (alloc.vec.Vec base.Data)) (t : supply.Turns)
  (a : Array Std.U8 64#usize) (i1 : Std.Usize) (a1 : Array Std.U8 32#usize)
  (o : Option check.Prover) (v2 : alloc.vec.Vec base.Data)
  (v3 : alloc.vec.Vec base.Data) (b : Bool) (i2 : Std.U64)
  (classes : alloc.vec.Vec places.Class)
  (iter : core.ops.range.Range Std.Usize) (text1 : text.Text)
  (pads : alloc.vec.Vec mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (alloc.vec.Vec mldsa.keccak.Stream)) text.Text)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done text1)
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice places.Class)
        classes k
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pads)
    let (s1, text2) ←
      run.Run.send_any
        {
          plan := p,
          me := i,
          keys := z,
          points := v,
          drafts := v1,
          turns := t,
          view := a,
          round := i1,
          note := a1,
          prover := o,
          listed := v2,
          last := v3,
          stopped := b,
          without := i2
        } c s text1
    let pads1 := deref_mut_back s1
    ok (cont (iter1, text2, pads1))

/-- [large_engine::run::{large_engine::run::Run}::send_places]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.send_places_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (v : alloc.vec.Vec base.Data)
  (v1 : alloc.vec.Vec (alloc.vec.Vec base.Data)) (t : supply.Turns)
  (a : Array Std.U8 64#usize) (i1 : Std.Usize) (a1 : Array Std.U8 32#usize)
  (o : Option check.Prover) (v2 : alloc.vec.Vec base.Data)
  (v3 : alloc.vec.Vec base.Data) (b : Bool) (i2 : Std.U64) (text1 : text.Text)
  (classes : alloc.vec.Vec places.Class)
  (pads : alloc.vec.Vec mldsa.keccak.Stream) :
  Result text.Text
  := do
  loop
    (fun (iter1, text2, pads1) => run.Run.send_places_loop.body p i z v v1 t a
      i1 a1 o v2 v3 b i2 classes iter1 text2 pads1)
    (iter, text1, pads)

/-- [large_engine::run::{large_engine::run::Run}::send_places]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_places
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (text1 : text.Text) :
  Result text.Text
  := do
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Places
  if b
  then
    let classes ← places.classes self.plan self.round
    let s := alloc.vec.Vec.deref classes
    let pads ← run.Run.pads self keys1 s
    let i := alloc.vec.Vec.len classes
    run.Run.send_places_loop { start := 0#usize, «end» := i } self.plan 
      self.me self.keys self.points self.drafts self.turns self.view 
      self.round self.note self.prover self.listed self.last self.stopped
      self.without text1 classes pads
  else ok text1

/-- [large_engine::run::{large_engine::run::Run}::send_macs]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send_macs
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if self.round = 2#usize
  then
    let kind ← if self.round = 2#usize
               then ok macs.FIRST
               else ok macs.SECOND
    macs.put_macs keys1 kind self.view out self.without
  else
    let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Echo
    if b
    then
      let kind ← if self.round = 2#usize
                 then ok macs.FIRST
                 else ok macs.SECOND
      macs.put_macs keys1 kind self.view out self.without
    else ok out

/-- [large_engine::run::{large_engine::run::Run}::send]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.send
  (self : run.Run) (keys1 : keys.Keys) (fresh : Array Std.U8 32#usize) :
  Result ((Option (alloc.vec.Vec Std.U8)) × run.Run)
  := do
  let stage ← places.stage self.plan self.round
  let text1 ← text.Text.Insts.CoreDefaultDefault.default
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Over
  if b
  then ok (none, self)
  else
    let out ← run.Run.send_macs self keys1 stage (alloc.vec.Vec.new Std.U8)
    let text2 ← run.Run.send_places self keys1 stage text1
    let (self1, out1) ← run.Run.send_note self stage fresh out
    let (self2, out2, text3) ← run.Run.send_check self1 keys1 stage out1 text2
    let out3 ← text.Text.end text3 out2
    ok (some out3, self2)

/-- [large_engine::run::{large_engine::run::Run}::end]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.end_loop0.body
  (slots : Slice base.Data) (parts : alloc.vec.Vec list.Part)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data)) (alloc.vec.Vec base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Part)
        parts i
    let d ← Slice.index_usize slots i
    let d1 ← run.first_slot p.ring d
    let values1 ← alloc.vec.Vec.push values d1
    ok (cont (iter1, values1))

/-- [large_engine::run::{large_engine::run::Run}::end]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.end_loop0
  (iter : core.ops.range.Range Std.Usize) (slots : Slice base.Data)
  (parts : alloc.vec.Vec list.Part) (values : alloc.vec.Vec base.Data) :
  Result (alloc.vec.Vec base.Data)
  := do
  loop
    (fun (iter1, values1) => run.Run.end_loop0.body slots parts iter1 values1)
    (iter, values)

/-- [large_engine::run::{large_engine::run::Run}::end]: loop body 1:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.end_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    base.Data)) (alloc.vec.Vec base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (d, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice base.Data)
        v i
    let d1 ← base.Data.cut d
    let v1 := index_mut_back d1
    ok (cont (iter1, v1))

/-- [large_engine::run::{large_engine::run::Run}::end]: loop 1:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.end_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec base.Data) :
  Result (alloc.vec.Vec base.Data)
  := do
  loop
    (fun (iter1, v1) => run.Run.end_loop1.body iter1 v1)
    (iter, v)

/-- [large_engine::run::{large_engine::run::Run}::end]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.end
  (self : run.Run) (slots : Slice base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run)
  := do
  let parts ← places.listed self.plan places.Stage.Last
  let i := alloc.vec.Vec.len parts
  let values ←
    run.Run.end_loop0 { start := 0#usize, «end» := i } slots parts
      (alloc.vec.Vec.new base.Data)
  let good : Bool ←
    match self.prover with
    | none => ok false
    | some prover =>
      do
      let s := alloc.vec.Vec.deref values
      let s1 := alloc.vec.Vec.deref self.last
      let b ← check.Prover.passes prover self.plan s s1
      if b
      then ok true
      else ok false
  let v ← alloc.vec.Vec.clear Global self.drafts
  let i1 := alloc.vec.Vec.len self.points
  let v1 ← run.Run.end_loop1 { start := 0#usize, «end» := i1 } self.points
  if good
  then
    ok (core.result.Result.Ok (),
      { self with points := v1, drafts := v, prover := none })
  else
    ok (core.result.Result.Err seed_engine.Abort.Test,
      { self with points := v1, drafts := v, prover := none })

/-- [large_engine::run::{large_engine::run::Run}::shown]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.shown
  (self : run.Run) (stage : places.Stage) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec base.Data) seed_engine.Abort)
  := do
  let sizes ← places.shown self.plan stage
  let text1 ← text.Text.of b
  let s := alloc.vec.Vec.deref sizes
  let (r, text2, out) ← run.read_all text1 s (alloc.vec.Vec.new base.Data)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← text.Text.done text2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec base.Data) (core.convert.FromSame seed_engine.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec base.Data) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [large_engine::run::{large_engine::run::Run}::take_check]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_check
  (self : run.Run) (stage : places.Stage) (before : Array Std.U8 64#usize)
  (reply : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run)
  := do
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Notes
  if b
  then
    let s := alloc.vec.Vec.deref self.points
    let prover ← check.Prover.new self.plan s self.me self.view self.without
    ok (core.result.Result.Ok (), { self with prover := (some prover) })
  else
    let b1 ←
      places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Blind
    if b1
    then
      let r ← run.Run.shown self stage reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.note)
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) before
            { «end» := 32#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let a := to_slice_mut_back s2
        ok (core.result.Result.Ok (), { self with note := a, last := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self)
    else
      match stage with
      | places.Stage.Deal => ok (core.result.Result.Ok (), self)
      | places.Stage.Places => ok (core.result.Result.Ok (), self)
      | places.Stage.Notes => ok (core.result.Result.Ok (), self)
      | places.Stage.Level l =>
        let r ← run.Run.shown self stage reply
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          match self.prover with
          | none => ok (core.result.Result.Ok (), self)
          | some prover =>
            let s := alloc.vec.Vec.deref self.points
            let s1 := alloc.vec.Vec.deref val
            let (r1, prover1) ←
              check.Prover.take_level prover self.plan s l s1 self.view
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (),
                { self with prover := (some prover1) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame seed_engine.Abort) residual
              ok (r2, { self with prover := (some prover1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, self)
      | places.Stage.Echo => ok (core.result.Result.Ok (), self)
      | places.Stage.Form => ok (core.result.Result.Ok (), self)
      | places.Stage.Blind => ok (core.result.Result.Ok (), self)
      | places.Stage.Last => ok (core.result.Result.Ok (), self)
      | places.Stage.Over => ok (core.result.Result.Ok (), self)

/-- [large_engine::run::{large_engine::run::Run}::take_list]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_list
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (reply : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec base.Data) × Std.Usize)
    seed_engine.Abort)
  := do
  let parts ← places.listed self.plan stage
  let s := alloc.vec.Vec.deref parts
  let (_, len) ← list.bytes self.plan.terms s
  let i := Slice.len reply
  let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Last
  let i1 := Slice.len reply
  if (i < len) || (b && (i1 > len))
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let «name» ← run.Run.list_name self stage
    let s1 := alloc.vec.Vec.deref parts
    let s2 := alloc.vec.Vec.deref self.listed
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := len }
    let r ← list.take keys1 «name» (s1, s2) s3 self.without
    match r with
    | core.result.Result.Ok slots => ok (core.result.Result.Ok (slots, len))
    | core.result.Result.Err a =>
      match a with
      | seed_engine.Abort.Malformed =>
        ok (core.result.Result.Err seed_engine.Abort.Malformed)
      | seed_engine.Abort.Order =>
        ok (core.result.Result.Err seed_engine.Abort.Order)
      | seed_engine.Abort.Used =>
        ok (core.result.Result.Err seed_engine.Abort.Used)
      | seed_engine.Abort.Test =>
        let b1 ←
          places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Form
        if b1
        then
          let i2 ← rule.FORM
          let b2 ← run.Run.off self i2
          if b2
          then ok (core.result.Result.Ok (alloc.vec.Vec.new base.Data, len))
          else ok (core.result.Result.Err seed_engine.Abort.Test)
        else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [large_engine::run::{large_engine::run::Run}::take_form]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_form
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    run.Run)
  := do
  let r ← run.Run.take_list self keys1 places.Stage.Form reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, len) := val
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := len }
    let r1 ← run.Run.shown self places.Stage.Form s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := Slice.len reply
      let out := alloc.vec.Vec.with_capacity Std.U8 i
      let i1 ← len - 32#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := i1 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := len }
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
      ok (core.result.Result.Ok out2, { self with last := val1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [large_engine::run::{large_engine::run::Run}::take_notes]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_notes
  (self : run.Run) (reply : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let i := Slice.len reply
  let i1 ← 32#usize * self.plan.terms.n
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i2 ← 32#usize * self.me
    let i3 ← self.me + 1#usize
    let i4 ← 32#usize * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := i2, «end» := i4 }
    let b ←
      Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s self.note
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Test)
    else
      let i5 ← rule.NOTES
      let b1 ← run.Run.off self i5
      if b1
      then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8))
      else
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
        ok (core.result.Result.Ok v)

/-- [large_engine::run::{large_engine::run::Run}::drafts_of]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.drafts_of_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) (nodes : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec Std.Usize) (shape : program.Shape) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize) × program.Shape × Std.Usize) ((base.Planes B
    Clause0_Clause0_Word) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize) × program.Shape))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, nodes, more, shape))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps i1
    let i2 := step.out
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i2
    let nodes1 ← alloc.vec.Vec.push nodes i2
    let (x1, more1, node1) ←
      match step.kind with
      | program.Kind.Gate words =>
        do
        let p ← run.Run.draft baseHeldInst self words 0#usize node.count
        let x2 ← base.Planes.add_at baseHeldInst.BaseInst x «at» p
        ok (x2, more, node)
      | program.Kind.Lift _ _ _ _ _ iota =>
        do
        let more2 ← alloc.vec.Vec.push more iota
        ok (x, more2, node)
      | program.Kind.Values _ words =>
        do
        let p ← run.Run.draft baseHeldInst self words 0#usize node.count
        let x2 ← base.Planes.add_at baseHeldInst.BaseInst x «at» p
        ok (x2, more, node)
    let at1 ← «at» + node1.count
    ok (cont (iter1, x1, nodes1, more1, node1.shape, at1))

/-- [large_engine::run::{large_engine::run::Run}::drafts_of]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.drafts_of_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (v : alloc.vec.Vec Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) (nodes : alloc.vec.Vec Std.Usize)
  (more : alloc.vec.Vec Std.Usize) (shape : program.Shape) («at» : Std.Usize) :
  Result ((base.Planes B Clause0_Clause0_Word) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize) × program.Shape)
  := do
  loop
    (fun (iter1, x1, nodes1, more1, shape1, at1) => run.Run.drafts_of_loop.body
      baseHeldInst self v iter1 x1 nodes1 more1 shape1 at1)
    (iter, x, nodes, more, shape, «at»)

/-- [large_engine::run::{large_engine::run::Run}::drafts_of]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.drafts_of
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) («class» : places.Class)
  (x : base.Planes B Clause0_Clause0_Word) :
  Result (((alloc.vec.Vec Std.Usize) × program.Shape) × (base.Planes B
    Clause0_Clause0_Word))
  := do
  let i := alloc.vec.Vec.len «class».steps
  let (x1, nodes, more, shape) ←
    run.Run.drafts_of_loop baseHeldInst { start := 0#usize, «end» := i } self
      «class».steps x (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new
      Std.Usize) program.Shape.Lanes 0#usize
  let s := alloc.vec.Vec.deref more
  let nodes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize nodes s
  ok ((nodes1, shape), x1)

/-- [large_engine::run::{large_engine::run::Run}::keep]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.keep_loop.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (nodes : Slice Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × Std.Usize)
    run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize nodes i
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i1
    let p ← base.Planes.part baseHeldInst.BaseInst x «at» n.count
    let d ← baseHeldInst.hold p
    let i2 ← Slice.index_usize nodes i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice base.Data)
        self.points i2
    let i3 ← Slice.index_usize nodes i
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i3
    let at1 ← «at» + n1.count
    let v := index_mut_back d
    ok (cont (iter1, { self with points := v }, at1))

/-- [large_engine::run::{large_engine::run::Run}::keep]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.keep_loop
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (nodes : Slice Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) («at» : Std.Usize) :
  Result run.Run
  := do
  loop
    (fun (iter1, self1, at1) => run.Run.keep_loop.body baseHeldInst nodes x
      iter1 self1 at1)
    (iter, self, «at»)

/-- [large_engine::run::{large_engine::run::Run}::keep]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.keep
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (nodes : Slice Std.Usize)
  (x : base.Planes B Clause0_Clause0_Word) :
  Result run.Run
  := do
  let i := Slice.len nodes
  run.Run.keep_loop baseHeldInst { start := 0#usize, «end» := i } self nodes x
    0#usize

/-- [large_engine::run::{large_engine::run::Run}::take_class]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_class
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) («class» : places.Class)
  (shift : Std.Usize) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      «class».steps 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps i
  let i1 ← 2#usize * «class».lanes
  let i2 := s.out
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i2
  let lanes ←
    Array.index_usize (Array.make 3#usize [ «class».lanes, i1, n.count ])
      «class».kind
  let r ← baseHeldInst.BaseInst.RING
  let i3 ← base.Ring.planes r
  let x ← base.Planes.new baseHeldInst.BaseInst i3 lanes
  let ((nodes, shape), x1) ← run.Run.drafts_of baseHeldInst self «class» x
  let (r1, t, text2, x2) ←
    supply.Turns.take baseHeldInst.BaseInst self.turns (self.plan.terms,
      self.me) (supply.Kind.Aimed shape, shift) text1 x1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref nodes
    let self1 ← run.Run.keep baseHeldInst { self with turns := t } s1 x2
    ok (core.result.Result.Ok (), self1, text2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r2, { self with turns := t }, text2)

/-- [large_engine::run::{large_engine::run::Run}::take_any]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_any
  (self : run.Run) («class» : places.Class) (shift : Std.Usize)
  (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      «class».steps 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps i
  let i1 := s.out
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i1
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq n.ring base.Ring.Huge
  if b
  then
    run.Run.take_class base.Huge.Insts.Large_engineBaseHeldU128 self «class»
      shift text1
  else
    match n.ring with
    | base.Ring.Bit =>
      run.Run.take_class base.Bit.Insts.Large_engineBaseHeldU64 self «class»
        shift text1
    | base.Ring.Small =>
      run.Run.take_class base.Small.Insts.Large_engineBaseHeldU32 self «class»
        shift text1
    | base.Ring.Wide =>
      run.Run.take_class base.Wide.Insts.Large_engineBaseHeldU64 self «class»
        shift text1
    | base.Ring.Q =>
      run.Run.take_class base.Q.Insts.Large_engineBaseHeldU32 self «class»
        shift text1
    | base.Ring.Huge =>
      run.Run.take_class base.Wide.Insts.Large_engineBaseHeldU64 self «class»
        shift text1

/-- [large_engine::run::{large_engine::run::Run}::take_places]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.take_places_loop.body
  (classes : alloc.vec.Vec places.Class)
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (text1 : text.Text)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × text.Text)
    ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, text1))
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice places.Class)
        classes k
    let i ← self.round + k
    let (r, self1, text2) ← run.Run.take_any self c i text1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, text2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, self1, text2))

/-- [large_engine::run::{large_engine::run::Run}::take_places]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.take_places_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (text1 : text.Text)
  (classes : alloc.vec.Vec places.Class) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  loop
    (fun (iter1, self1, text2) => run.Run.take_places_loop.body classes iter1
      self1 text2)
    (iter, self, text1)

/-- [large_engine::run::{large_engine::run::Run}::take_places]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_places
  (self : run.Run) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let classes ← places.classes self.plan self.round
  let i := alloc.vec.Vec.len classes
  run.Run.take_places_loop { start := 0#usize, «end» := i } self text1 classes

/-- [large_engine::run::{large_engine::run::Run}::take_sums]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_sums
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (i : Std.Usize) («at» : Std.Usize)
  (text1 : text.Text) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × run.Run ×
    text.Text)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let i1 := alloc.vec.Vec.len self.plan.pools
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      base.Data)) self.drafts i1
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data) v
      «at»
  let p ← base.seen baseHeldInst d
  let x ←
    base.Planes.Insts.CoreCloneClone.clone
      baseHeldInst.BaseInst.coremarkerCopyInst.cloneInst baseHeldInst.BaseInst
      baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
      p
  let (r, t, text2, x1) ←
    supply.Turns.take baseHeldInst.BaseInst self.turns (self.plan.terms,
      self.me) (supply.Kind.Aimed n.shape, i) text1 x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let d1 ← baseHeldInst.hold x1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice base.Data)
        self.points i
    let v1 := index_mut_back d1
    ok (core.result.Result.Ok 1#usize, { self with points := v1, turns := t },
      text2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, { self with turns := t }, text2)

/-- [large_engine::run::{large_engine::run::Run}::take_node]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_node
  (self : run.Run) (i : Std.Usize) («at» : Std.Usize) (text1 : text.Text) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × run.Run ×
    text.Text)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  match n.op with
  | program.Op.Drawn _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Given => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Chosen _ =>
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes i
    match n1.ring with
    | base.Ring.Bit =>
      run.Run.take_sums base.Bit.Insts.Large_engineBaseHeldU64 self i «at»
        text1
    | base.Ring.Small =>
      run.Run.take_sums base.Small.Insts.Large_engineBaseHeldU32 self i «at»
        text1
    | base.Ring.Wide =>
      run.Run.take_sums base.Wide.Insts.Large_engineBaseHeldU64 self i «at»
        text1
    | base.Ring.Q =>
      run.Run.take_sums base.Q.Insts.Large_engineBaseHeldU32 self i «at» text1
    | base.Ring.Huge =>
      run.Run.take_sums base.Wide.Insts.Large_engineBaseHeldU64 self i «at»
        text1
  | program.Op.Kept _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Root _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Iota _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Sum _ _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Parity _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Cast _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Part _ _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Join _ => ok (core.result.Result.Ok 0#usize, self, text1)
  | program.Op.Pick _ _ => ok (core.result.Result.Ok 0#usize, self, text1)

/-- [large_engine::run::{large_engine::run::Run}::take_chosen]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.take_chosen_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (text1 : text.Text)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × text.Text ×
    Std.Usize) ((core.result.Result Unit seed_engine.Abort) × run.Run ×
    text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, text1))
  | some i =>
    let (r, self1, text2) ← run.Run.take_node self i «at» text1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let at1 ← «at» + val
      ok (cont (iter1, self1, text2, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, self1, text2))

/-- [large_engine::run::{large_engine::run::Run}::take_chosen]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.take_chosen_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (text1 : text.Text)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  loop
    (fun (iter1, self1, text2, at1) => run.Run.take_chosen_loop.body iter1
      self1 text2 at1)
    (iter, self, text1, «at»)

/-- [large_engine::run::{large_engine::run::Run}::take_chosen]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_chosen
  (self : run.Run) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let i := alloc.vec.Vec.len self.plan.nodes
  run.Run.take_chosen_loop { start := 0#usize, «end» := i } self text1 0#usize

/-- [large_engine::run::{large_engine::run::Run}::take_drawn]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_drawn
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : run.Run) (p : (supply.Kind × Std.Usize))
  (p1 : ((Slice Std.Usize) × Std.Usize)) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let (nodes, _) := p1
  let (_, pool) := p
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      base.Data)) self.drafts pool
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data) v
      0#usize
  let r ← baseHeldInst.BaseInst.RING
  let i ← base.Ring.planes r
  let x ← run.gathered baseHeldInst self.plan p1 d i
  let (r1, t, text2, x1) ←
    supply.Turns.take baseHeldInst.BaseInst self.turns (self.plan.terms,
      self.me) p text1 x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let self1 ← run.Run.keep baseHeldInst { self with turns := t } nodes x1
    ok (core.result.Result.Ok (), self1, text2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r2, { self with turns := t }, text2)

/-- [large_engine::run::{large_engine::run::Run}::take_pool]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_pool
  (self : run.Run) (pool : Std.Usize) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let p ← places.drawn self.plan pool
  let (c, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Code ×
      Std.Usize)) self.plan.pools pool
  let v ← supply.parts c
  let part ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
      (Option supply.Kind))) v 0#usize
  let (nodes, lanes) := p
  let (ring, o) := part
  match o with
  | none => ok (core.result.Result.Ok (), self, text1)
  | some kind =>
    if lanes > 0#usize
    then
      let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq ring base.Ring.Huge
      if b
      then
        let s := alloc.vec.Vec.deref nodes
        run.Run.take_drawn base.Huge.Insts.Large_engineBaseHeldU128 self (kind,
          pool) (s, lanes) text1
      else
        match ring with
        | base.Ring.Bit =>
          let s := alloc.vec.Vec.deref nodes
          run.Run.take_drawn base.Bit.Insts.Large_engineBaseHeldU64 self (kind,
            pool) (s, lanes) text1
        | base.Ring.Small =>
          let s := alloc.vec.Vec.deref nodes
          run.Run.take_drawn base.Small.Insts.Large_engineBaseHeldU32 self
            (kind, pool) (s, lanes) text1
        | base.Ring.Wide =>
          let s := alloc.vec.Vec.deref nodes
          run.Run.take_drawn base.Wide.Insts.Large_engineBaseHeldU64 self
            (kind, pool) (s, lanes) text1
        | base.Ring.Q =>
          let s := alloc.vec.Vec.deref nodes
          run.Run.take_drawn base.Q.Insts.Large_engineBaseHeldU32 self (kind,
            pool) (s, lanes) text1
        | base.Ring.Huge =>
          let s := alloc.vec.Vec.deref nodes
          run.Run.take_drawn base.Wide.Insts.Large_engineBaseHeldU64 self
            (kind, pool) (s, lanes) text1
    else ok (core.result.Result.Ok (), self, text1)

/-- [large_engine::run::{large_engine::run::Run}::take_pools]: loop body 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.large_engine.run.Run.take_pools_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (text1 : text.Text)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × text.Text)
    ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, text1))
  | some pool =>
    let (r, self1, text2) ← run.Run.take_pool self pool text1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, text2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (done (r1, self1, text2))

/-- [large_engine::run::{large_engine::run::Run}::take_pools]: loop 0:
    Source: 'large-engine/src/run.rs' -/
@[rust_loop]
def _root_.large_engine.run.Run.take_pools_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (text1 : text.Text)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  loop
    (fun (iter1, self1, text2) => run.Run.take_pools_loop.body iter1 self1
      text2)
    (iter, self, text1)

/-- [large_engine::run::{large_engine::run::Run}::take_pools]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_pools
  (self : run.Run) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  let i := alloc.vec.Vec.len self.plan.pools
  run.Run.take_pools_loop { start := 0#usize, «end» := i } self text1

/-- [large_engine::run::{large_engine::run::Run}::take_points]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_points
  (self : run.Run) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run × text.Text)
  := do
  if self.round = 1#usize
  then
    let (r, self1, text2) ← run.Run.take_pools self text1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      run.Run.take_chosen self1 text2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self1, text2)
  else run.Run.take_places self text1

/-- [large_engine::run::{large_engine::run::Run}::take_slices]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_slices
  (self : run.Run) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    run.Run)
  := do
  let i ← lift (UScalar.cast_fromBool .Usize (self.round <= 2#usize))
  let i1 ← 32#usize * i
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
      { start := i1 }
  let text1 ← text.Text.of s
  let (r, self1, text2) ← run.Run.take_points self text1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← text.Text.done text2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self1.points)
      let s2 ← places.derive self1.plan s1 self1.round
      let v := deref_mut_back s2
      ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
        { self1 with points := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [large_engine::run::{large_engine::run::Run}::public]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.public
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    run.Run)
  := do
  match stage with
  | places.Stage.Deal => run.Run.take_slices self reply
  | places.Stage.Places => run.Run.take_slices self reply
  | places.Stage.Notes => let r ← run.Run.take_notes self reply
                          ok (r, self)
  | places.Stage.Level _ =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
    ok (core.result.Result.Ok v, self)
  | places.Stage.Echo =>
    ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self)
  | places.Stage.Form => run.Run.take_form self keys1 reply
  | places.Stage.Blind =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
    ok (core.result.Result.Ok v, self)
  | places.Stage.Last =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
    ok (core.result.Result.Ok v, self)
  | places.Stage.Over =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 reply
    ok (core.result.Result.Ok v, self)

/-- [large_engine::run::{large_engine::run::Run}::take_sum]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take_sum
  (self : run.Run) (keys1 : keys.Keys) (stage : places.Stage)
  (reply : Slice Std.U8) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let echo ←
    places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Echo
  if (self.round > 2#usize) && (¬ echo)
  then ok (core.result.Result.Ok ())
  else
    let «at» ←
      if self.round <= 2#usize
      then self.round - 1#usize
      else ok 2#usize
    let kind ←
      Array.index_usize
        (Array.make 3#usize [ macs.JOIN, macs.FIRST, macs.SECOND ]) «at»
    let i ← rule.JOIN
    let i1 ← rule.FIRST
    let i2 ← rule.SECOND
    let rule1 ← Array.index_usize (Array.make 3#usize [ i, i1, i2 ]) «at»
    let i3 := Slice.len reply
    let i4 := Slice.len reply
    if (i3 < 32#usize) || ((self.round > 2#usize) && (i4 > 32#usize))
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := 32#usize }
      let b ← macs.holds keys1 kind self.view s self.without
      if b
      then ok (core.result.Result.Ok ())
      else
        let b1 ← run.Run.off self rule1
        if b1
        then ok (core.result.Result.Ok ())
        else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [large_engine::run::{large_engine::run::Run}::take]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.take
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × run.Run)
  := do
  let stage ← places.stage self.plan self.round
  let r ← run.Run.take_sum self keys1 stage reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← places.Stage.Insts.CoreCmpPartialEqStage.eq stage places.Stage.Last
    if b
    then
      let r1 ← run.Run.take_list self keys1 stage reply
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (slots, _) := val
        let s := alloc.vec.Vec.deref slots
        run.Run.end self s
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, self)
    else
      let (r1, self1) ← run.Run.public self keys1 stage reply
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let a ← macs.chain self.round self1.view s
        run.Run.take_check { self1 with view := a } stage self1.view reply
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [large_engine::run::{large_engine::run::Run}::step]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.step
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × run.Run)
  := do
  let s ← places.stage self.plan self.round
  let «over» ← places.Stage.Insts.CoreCmpPartialEqStage.eq s places.Stage.Over
  if «over»
  then
    if self.stopped
    then
      let v ← alloc.vec.Vec.clear Global self.points
      let v1 ← alloc.vec.Vec.clear Global self.drafts
      let v2 ← alloc.vec.Vec.clear Global self.listed
      let v3 ← alloc.vec.Vec.clear Global self.last
      ok (core.result.Result.Err seed_engine.Abort.Order,
        {
          self
            with
            points := v, drafts := v1, prover := none, listed := v2, last := v3
        })
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let (b, good) ←
      if self.stopped
      then ok (true, false)
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
        let s1 := alloc.vec.Vec.deref v
        let z ← run.stored keys1
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s2 := alloc.vec.Vec.deref v1
        let b1 ← seed_engine.hash.same s1 s2
        let b2 : Bool ←
          if b1
          then
            do
            let s3 ← lift (Array.to_slice fresh)
            let b3 ← keys.blank s3
            ok (¬ b3)
          else ok false
        ok (false, b2)
    let (self1, out) ←
      if good
      then
        do
        let (out1, self2) ← run.Run.take { self with stopped := b } keys1 reply
        ok (self2, out1)
      else
        ok ({ self with stopped := b }, core.result.Result.Err
          seed_engine.Abort.Order)
    match out with
    | core.result.Result.Ok _ =>
      let i ← self1.round + 1#usize
      let (o, self2) ← run.Run.send { self1 with round := i } keys1 fresh
      ok (core.result.Result.Ok o, self2)
    | core.result.Result.Err why =>
      let v ← alloc.vec.Vec.clear Global self1.points
      let v1 ← alloc.vec.Vec.clear Global self1.drafts
      let v2 ← alloc.vec.Vec.clear Global self1.listed
      let v3 ← alloc.vec.Vec.clear Global self1.last
      ok (core.result.Result.Err why,
        {
          self1
            with
            points := v,
            drafts := v1,
            prover := none,
            listed := v2,
            last := v3,
            stopped := true
        })

/-- [large_engine::run::{large_engine::run::Run}::passed]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.passed (self : run.Run) : Result Bool := do
  if self.stopped
  then ok false
  else
    let s ← places.stage self.plan self.round
    places.Stage.Insts.CoreCmpPartialEqStage.eq s places.Stage.Over

/-- [large_engine::run::{large_engine::run::Run}::output]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.output
  (self : run.Run) (w : program.Wire) :
  Result (core.result.Result base.Data seed_engine.Abort)
  := do
  let b ← run.Run.passed self
  if b
  then
    let b1 ← program.Plan.open self.plan w
    if b1
    then
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice base.Data)
          self.points w
      ok (core.result.Result.Ok d)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [large_engine::run::{large_engine::run::Run}::digest]:
    Source: 'large-engine/src/run.rs' -/
def _root_.large_engine.run.Run.digest
  (self : run.Run) :
  Result (core.result.Result (Array Std.U8 64#usize) seed_engine.Abort)
  := do
  let b ← run.Run.passed self
  if b
  then ok (core.result.Result.Ok self.view)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

end large_engine
