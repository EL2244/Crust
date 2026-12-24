-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelped.Types
import Rust.PingoHelped.Ext
import Rust.PingoHelped.Funs.Key
import Rust.PingoHelped.Funs.Rows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::names::turns]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.turns
  (g : key.Group) (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← rows.Plan.turns g.plan
  core.cmp.Ord.min.trait_default core.cmp.OrdUsize layout.blocks i

/-- [glaze_helped::names::roots_len]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.roots_len_loop0.body
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Group ×
    Std.Usize) (key.Group × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, out))
  | some turn =>
    let o1 ← key.Group.slot g turn place
    let b := core.option.Option.is_some o1
    let (g1, i) ←
      if b
      then do
           let i1 ← pingo.names.kappa_len g.d
           ok (g, i1)
      else ok (g, 0#usize)
    let out1 ← out + i
    ok (cont (iter1, g1, out1))

/-- [glaze_helped::names::roots_len]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.roots_len_loop0
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (place : Std.Usize)
  (out : Std.Usize) :
  Result (key.Group × Std.Usize)
  := do
  loop
    (fun (iter1, g1, out1) => names.roots_len_loop0.body place iter1 g1 out1)
    (iter, g, out)

/-- [glaze_helped::names::roots_len]: loop body 1:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.roots_len_loop1.body
  (g : key.Group) (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let o1 ← key.Group.slot g b place
    let b1 := core.option.Option.is_some o1
    let i ← if b1
            then ok 64#usize
            else ok 0#usize
    let out1 ← out + i
    ok (cont (iter1, out1))

/-- [glaze_helped::names::roots_len]: loop 1:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.roots_len_loop1
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (place : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => names.roots_len_loop1.body g place iter1 out1)
    (iter, out)

/-- [glaze_helped::names::roots_len]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.roots_len
  (g : key.Group) (layout : pingo.engine.Layout) (place : Std.Usize) :
  Result Std.Usize
  := do
  let i ← names.turns g layout
  let (g1, out) ←
    names.roots_len_loop0 { start := 0#usize, «end» := i } g place 0#usize
  names.roots_len_loop1 { start := 0#usize, «end» := layout.blocks } g1 place
    out

/-- [glaze_helped::names::request]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.request_loop.body
  (active : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize active a
    let a1 ← pingo.hash.number i
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::names::request]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.request_loop
  (iter : core.ops.range.Range Std.Usize) (active : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => names.request_loop.body active iter1 out1)
    (iter, out)

/-- [glaze_helped::names::request]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.request
  (set : Slice Std.Usize) (layout : pingo.engine.Layout)
  (active : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← pingo.names.request set layout
  let i := Slice.len active
  names.request_loop { start := 0#usize, «end» := i } active out

/-- [glaze_helped::names::group]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.group_loop.body
  (order : Slice Std.Usize) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize places a
    let i1 ← Slice.index_usize order i
    let i2 ← 1#u64 <<< i1
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [glaze_helped::names::group]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.group_loop
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.Usize)
  (places : Slice Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => names.group_loop.body order places iter1 out1)
    (iter, out)

/-- [glaze_helped::names::group]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.group
  (order : Slice Std.Usize) (places : Slice Std.Usize) : Result Std.U64 := do
  let i := Slice.len places
  names.group_loop { start := 0#usize, «end» := i } order places 0#u64

/-- [glaze_helped::names::all]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.all_loop.body
  (parties : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize parties p
    let i1 ← 1#u64 <<< i
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [glaze_helped::names::all]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.all_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.Usize)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => names.all_loop.body parties iter1 out1)
    (iter, out)

/-- [glaze_helped::names::all]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.all (parties : Slice Std.Usize) : Result Std.U64 := do
  let i := Slice.len parties
  names.all_loop { start := 0#usize, «end» := i } parties 0#u64

/-- [glaze_helped::names::content]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.content
  (tr : Array Std.U8 64#usize) (b : Std.Usize) (mu : Array Std.U8 64#usize)
  (approvers : Std.U64) (cms : Slice Std.U8) (sum : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice tr)
  let a ← pingo.hash.number b
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice mu)
  let a1 ← lift (core.num.U64.to_le_bytes approvers)
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice sum)
  let s5 ←
    lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, s3, cms, s4 ]))
  pingo.hash.digest (Rust.toStr "pingo/helped-content") s5

/-- [glaze_helped::names::place]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.place_loop.body
  (order : Slice Std.Usize) (party : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize order p
    if i = party
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [glaze_helped::names::place]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.place_loop
  (iter : core.ops.range.Range Std.Usize) (order : Slice Std.Usize)
  (party : Std.Usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => names.place_loop.body order party iter1 out1)
    (iter, out)

/-- [glaze_helped::names::place]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.place
  (order : Slice Std.Usize) (party : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len order
  names.place_loop { start := 0#usize, «end» := i } order party none

/-- [glaze_helped::names::read_group]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.read_group
  (r : pingo.wire.Reader) :
  Result ((core.result.Result Std.U64 pingo.Abort) × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.array 8#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U64.from_le_bytes val)
    ok (core.result.Result.Ok i, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U64 (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::names::approval]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.approval
  (pair : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice pair)
  let s1 ← lift (Array.to_slice kid)
  let s2 ← lift (Array.to_slice mu)
  let a ← pingo.hash.number «from»
  let s3 ← lift (Array.to_slice a)
  let a1 ← pingo.hash.number «to»
  let s4 ← lift (Array.to_slice a1)
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  pingo.hash.bytes 32#usize (Rust.toStr "pingo/helped-approval") s5

/-- [glaze_helped::names::read_tops]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.read_tops_loop.body
  (g : key.Group) (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (roots : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((core.result.Result
    (alloc.vec.Vec (Array Std.U8 64#usize)) pingo.Abort) × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok roots, r))
  | some b =>
    let o1 ← key.Group.slot g b place
    match o1 with
    | none =>
      let val := Array.repeat 64#usize 0#u8
      let roots1 ← alloc.vec.Vec.push roots val
      ok (cont (iter1, r, roots1))
    | some _ =>
      let (r1, r2) ← pingo.wire.Reader.array 64#usize r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let roots1 ← alloc.vec.Vec.push roots val
        ok (cont (iter1, r2, roots1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Array Std.U8 64#usize)) (core.convert.FromSame
            pingo.Abort) residual
        ok (done (r3, r2))

/-- [glaze_helped::names::read_tops]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.read_tops_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (place : Std.Usize)
  (r : pingo.wire.Reader) (roots : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize))
    pingo.Abort) × pingo.wire.Reader)
  := do
  loop
    (fun (iter1, r1, roots1) => names.read_tops_loop.body g place iter1 r1
      roots1)
    (iter, r, roots)

/-- [glaze_helped::names::read_tops]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.read_tops
  (g : key.Group) (layout : pingo.engine.Layout) (place : Std.Usize)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize))
    pingo.Abort) × pingo.wire.Reader)
  := do
  let roots :=
    alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) layout.blocks
  names.read_tops_loop { start := 0#usize, «end» := layout.blocks } g place r
    roots

/-- [glaze_helped::names::read_kappa]: loop body 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.names.read_kappa_loop.body
  (g : key.Group) (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (kappa : alloc.vec.Vec (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.I128))) ((core.result.Result
    (alloc.vec.Vec (alloc.vec.Vec Std.I128)) pingo.Abort) × pingo.wire.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok kappa, r))
  | some turn =>
    let o1 ← key.Group.slot g turn place
    match o1 with
    | none =>
      let kappa1 ← alloc.vec.Vec.push kappa (alloc.vec.Vec.new Std.I128)
      ok (cont (iter1, r, kappa1))
    | some _ =>
      let i ← pingo.names.kappa_len g.d
      let (r1, r2) ← pingo.wire.Reader.take r i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice pingo.names.KAPPA_SIZES)
        let r3 ← pingo.wire.unpack_masked val s g.d.extra
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let kappa1 ← alloc.vec.Vec.push kappa val1
          ok (cont (iter1, r2, kappa1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.I128)) (core.convert.FromSame
              pingo.Abort) residual
          ok (done (r4, r2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.I128)) (core.convert.FromSame
            pingo.Abort) residual
        ok (done (r3, r2))

/-- [glaze_helped::names::read_kappa]: loop 0:
    Source: 'glaze/helped/src/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.names.read_kappa_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (place : Std.Usize)
  (r : pingo.wire.Reader) (kappa : alloc.vec.Vec (alloc.vec.Vec Std.I128)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.I128))
    pingo.Abort) × pingo.wire.Reader)
  := do
  loop
    (fun (iter1, r1, kappa1) => names.read_kappa_loop.body g place iter1 r1
      kappa1)
    (iter, r, kappa)

/-- [glaze_helped::names::read_kappa]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.read_kappa
  (g : key.Group) (layout : pingo.engine.Layout) (place : Std.Usize)
  (r : pingo.wire.Reader) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.I128))
    pingo.Abort) × pingo.wire.Reader)
  := do
  let i ← names.turns g layout
  names.read_kappa_loop { start := 0#usize, «end» := i } g place r
    (alloc.vec.Vec.new (alloc.vec.Vec Std.I128))

/-- [glaze_helped::names::read_roots]:
    Source: 'glaze/helped/src/names.rs' -/
def _root_.glaze_helped.names.read_roots
  (g : key.Group) (layout : pingo.engine.Layout) (place : Std.Usize)
  (bytes : Slice Std.U8) :
  Result (core.result.Result pingo.names.Roots pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let (r1, r2) ← names.read_kappa g layout place r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← names.read_tops g layout place r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok { kappa := val, roots := val1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pingo.names.Roots (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pingo.names.Roots (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pingo.names.Roots (core.convert.FromSame pingo.Abort) residual

end glaze_helped
