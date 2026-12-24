-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.PingoHelpedDealt.Funs.DealtDeal
import Rust.PingoHelpedDealt.Funs.DealtFp
import Rust.PingoHelpedDealt.Funs.DealtGf
import Rust.PingoHelpedDealt.Funs.DealtLink
import Rust.PingoHelpedDealt.Funs.DealtRelation
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::names::request]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.request_loop.body
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some p => let set1 ← alloc.vec.Vec.push set p
              ok (cont (iter1, set1))

/-- [glaze_helped::dealt::names::request]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.request_loop
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, set1) => dealt.names.request_loop.body iter1 set1)
    (iter, set)

/-- [glaze_helped::dealt::names::request]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.request
  (g : key.Group) (layout : pingo.engine.Layout) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let set := alloc.vec.Vec.with_capacity Std.Usize g.d.row.n
  let set1 ←
    dealt.names.request_loop { start := 0#usize, «end» := g.d.row.n } set
  let s := alloc.vec.Vec.deref set1
  pingo.names.request s layout

/-- [glaze_helped::dealt::names::twins]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.twins (layout : pingo.engine.Layout) : Result Std.Usize := do
  pingo.params.SCORE_BITS * layout.blocks

/-- [glaze_helped::dealt::names::pooled]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.pooled (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← dealt.names.twins layout
  let i1 ← pingo.params.KAPPA + i
  i1 + dealt.link.TESTS

/-- [glaze_helped::dealt::names::deal]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.deal
  (g : key.Group) (pid : Array Std.U8 64#usize) (p : Std.Usize) (kind : Std.U8)
  (b : Std.Usize) (residues : Std.Usize) (small : Std.Usize) :
  Result dealt.deal.Deal
  := do
  let i ← rows.Plan.impl.receivers g.plan
  dealt.deal.Deal.new g.d.row.t g.d.row.f i pid p p kind b residues small

/-- [glaze_helped::dealt::names::pool_deal]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.pool_deal
  (g : key.Group) (pid : Array Std.U8 64#usize) (layout : pingo.engine.Layout)
  (p : Std.Usize) :
  Result dealt.deal.Deal
  := do
  let i ← dealt.names.pooled layout
  dealt.names.deal g pid p 0#u8 0#usize i 0#usize

/-- [glaze_helped::dealt::names::link_deal]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.link_deal
  (g : key.Group) (pid : Array Std.U8 64#usize) (layout : pingo.engine.Layout)
  (p : Std.Usize) :
  Result dealt.deal.Deal
  := do
  let i ← dealt.names.twins layout
  let i1 ← dealt.link.sharings i
  dealt.names.deal g pid p 1#u8 0#usize i1 0#usize

/-- [glaze_helped::dealt::names::block_deal]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.block_deal
  (g : key.Group) (pid : Array Std.U8 64#usize) (b : Std.Usize) (p : Std.Usize)
  :
  Result dealt.deal.Deal
  := do
  let keeper ← lift (core.convert.num.FromUsizeBool.from (p <= g.d.row.f))
  let i ← 3#usize * keeper
  let i1 ← dealt.relation.MASKS
  let i2 ← i1 + i
  let i3 ← dealt.gf.DEGREE * keeper
  dealt.names.deal g pid p 2#u8 b i2 i3

/-- [glaze_helped::dealt::names::rooted_len]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.rooted_len
  (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← 64#usize * layout.blocks
  let i1 ← i + 64#usize
  let i2 ← dealt.names.pooled layout
  let i3 ← dealt.fp.BYTES * i2
  let i4 ← i1 + i3
  i4 + 64#usize

/-- [glaze_helped::dealt::names::linked_len]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.linked_len
  (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← dealt.names.twins layout
  let i1 ← dealt.link.body_len i
  64#usize + i1

/-- [glaze_helped::dealt::names::proof_len]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.proof_len
  (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← pingo.tree.depth layout.attempts
  let i1 ← 64#usize * i
  let i2 ← 32#usize + i1
  let i3 ← i2 + 64#usize
  let i4 ← i3 + 2#usize
  let i5 ← dealt.relation.BODY
  i4 + i5

/-- [glaze_helped::dealt::names::answer_len]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.answer_len (g : key.Group) : Result Std.Usize := do
  let i ← dealt.fp.EXT_BYTES + dealt.gf.BYTES
  let i1 ← g.d.row.f + 1#usize
  let i2 ← i * i1
  let i3 ← pingo.names.RESPONSE
  i2 + i3

/-- [glaze_helped::dealt::names::cells_len]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.cells_len
  (g : key.Group) (layout : pingo.engine.Layout) : Result Std.Usize := do
  let i ← pingo.names.CELLS
  let i1 ← layout.attempts * i
  let r ← rows.Plan.impl.row g.plan
  let i2 ← lift (UScalar.cast .Usize r.cell)
  let i3 ← i1 * i2
  i3 / 8#usize

/-- [glaze_helped::dealt::names::residue]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.residue
  (r : pingo.wire.Reader) :
  Result ((core.result.Result dealt.fp.Fp pingo.Abort) × pingo.wire.Reader)
  := do
  let (r1, r2) ← pingo.wire.Reader.array 10#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← dealt.fp.Fp.decode val
    let r3 ← core.option.Option.ok_or o pingo.Abort.Malformed
    ok (r3, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dealt.fp.Fp (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::dealt::names::residues]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.residues_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (alloc.vec.Vec dealt.fp.Fp)) (core.result.Result (alloc.vec.Vec
    dealt.fp.Fp) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let r1 ← pingo.wire.Reader.done r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (done (core.result.Result.Ok out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec dealt.fp.Fp) (core.convert.FromSame pingo.Abort)
          residual
      ok (done r2)
  | some _ =>
    let (r1, r2) ← dealt.names.residue r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, r2, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec dealt.fp.Fp) (core.convert.FromSame pingo.Abort)
          residual
      ok (done r3)

/-- [glaze_helped::dealt::names::residues]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.residues_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (core.result.Result (alloc.vec.Vec dealt.fp.Fp) pingo.Abort)
  := do
  loop
    (fun (iter1, r1, out1) => dealt.names.residues_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [glaze_helped::dealt::names::residues]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.residues
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec dealt.fp.Fp) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let out := alloc.vec.Vec.with_capacity dealt.fp.Fp count
  dealt.names.residues_loop { start := 0#usize, «end» := count } r out

/-- [glaze_helped::dealt::names::leaf]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.leaf_loop.body
  (masked : Slice dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let f ← Slice.index_usize masked i
    let values1 ← dealt.fp.Fp.encode f values
    ok (cont (iter1, values1))

/-- [glaze_helped::dealt::names::leaf]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.leaf_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice dealt.fp.Fp)
  (values : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, values1) => dealt.names.leaf_loop.body masked iter1 values1)
    (iter, values)

/-- [glaze_helped::dealt::names::leaf]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.leaf
  («name» : Slice Std.U8) (k : Std.Usize) (salt : Array Std.U8 32#usize)
  (masked : Slice dealt.fp.Fp) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len masked
  let i1 ← dealt.fp.BYTES * i
  let values := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len masked
  let values1 ←
    dealt.names.leaf_loop { start := 0#usize, «end» := i2 } masked values
  let a ← pingo.hash.number k
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice salt)
  let s2 := alloc.vec.Vec.deref values1
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ «name», s, s1, s2 ]))
  let out ← pingo.hash.digest (Rust.toStr "pingo/dealt-leaf") s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) values1
  ok out

/-- [glaze_helped::dealt::names::block_root]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.block_root
  («name» : Slice Std.U8) (leaves : Array Std.U8 64#usize)
  (deals : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice leaves)
  let s1 ← lift (Array.to_slice deals)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ «name», s, s1 ]))
  pingo.hash.digest (Rust.toStr "pingo/dealt-block") s2

/-- [glaze_helped::dealt::names::sealed]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.sealed
  (pid : Array Std.U8 64#usize) (party : Std.Usize) (opening : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice pid)
  let a ← pingo.hash.number party
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, opening ]))
  pingo.hash.digest (Rust.toStr "pingo/dealt-toss") s2

/-- [glaze_helped::dealt::names::turn]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.turn_loop.body
  (v : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (masked : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v k
    let a ← lift (core.num.U16.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let masked1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 masked s
    ok (cont (iter1, masked1))

/-- [glaze_helped::dealt::names::turn]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.turn_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (masked : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, masked1) => dealt.names.turn_loop.body v iter1 masked1)
    (iter, masked)

/-- [glaze_helped::dealt::names::turn]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.turn
  (lst : Array Std.U8 64#usize) (coins : pingo.engine.Coins)
  (openings : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i := alloc.vec.Vec.len coins.masked
  let i1 ← 2#usize * i
  let masked := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := alloc.vec.Vec.len coins.masked
  let masked1 ←
    dealt.names.turn_loop { start := 0#usize, «end» := i2 } coins.masked masked
  let s ← lift (Array.to_slice lst)
  let s1 ← lift (Array.to_slice coins.digest)
  let s2 := alloc.vec.Vec.deref masked1
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, openings ]))
  pingo.hash.digest (Rust.toStr "pingo/dealt-turn") s3

/-- [glaze_helped::dealt::names::linked]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.linked
  (tr : Array Std.U8 64#usize) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  let s ← lift (Array.to_slice tr)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let s2 ← pingo.hash.xof_two (Rust.toStr "pingo/dealt-linked") s1 messages
  let out := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let out1 := to_slice_mut_back s5
  ok (out1, s4)

/-- [glaze_helped::dealt::names::commit]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.commit_loop.body
  (bits : Std.U32) (bytes : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (pad : alloc.vec.Vec Std.U32)
  (held : Std.U32) (count : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32 × Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← i2 <<< count
    let held1 ← lift (held ||| i3)
    let count1 ← count + 8#u32
    if count1 >= bits
    then
      let i4 ← 1#u32 <<< bits
      let i5 ← i4 - 1#u32
      let i6 ← lift (held1 &&& i5)
      let pad1 ← alloc.vec.Vec.push pad i6
      let held2 ← held1 >>> bits
      let count2 ← count1 - bits
      ok (cont (iter1, pad1, held2, count2))
    else ok (cont (iter1, pad, held1, count1))

/-- [glaze_helped::dealt::names::commit]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.commit_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (bytes : alloc.vec.Vec Std.U8) (pad : alloc.vec.Vec Std.U32) (held : Std.U32)
  (count : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad1, held1, count1) => dealt.names.commit_loop.body bits
      bytes iter1 pad1 held1 count1)
    (iter, pad, held, count)

/-- [glaze_helped::dealt::names::commit]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.commit
  (g : key.Group) (layout : pingo.engine.Layout) («name» : Slice Std.U8)
  (sd : Array Std.U8 48#usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U32))
  := do
  let s ← lift (Array.to_slice sd)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ «name», s ]))
  let s2 ← pingo.hash.xof (Rust.toStr "pingo/commit") s1
  let r ← rows.Plan.impl.row g.plan
  let cm := Array.repeat 64#usize 0#u8
  let i ← dealt.names.cells_len g layout
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (_, s7) ← mldsa.keccak.Stream.squeeze s4 s6
  let i1 ← pingo.names.CELLS
  let i2 ← layout.attempts * i1
  let pad := alloc.vec.Vec.with_capacity Std.U32 i2
  let bytes1 := deref_mut_back s7
  let i3 := alloc.vec.Vec.len bytes1
  let cm1 := to_slice_mut_back s5
  let pad1 ←
    dealt.names.commit_loop { start := 0#usize, «end» := i3 } r.cell bytes1 pad
      0#u32 0#u32
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok (cm1, pad1)

/-- [glaze_helped::dealt::names::unpad]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.unpad_loop.body
  (g : key.Group) (pad : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (cells : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some x =>
    let i ← Slice.index_usize cells x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad x
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let r ← rows.Plan.impl.row g.plan
    let i3 ← 1#u32 <<< r.cell
    let i4 ← i3 - 1#u32
    let i5 ← lift (i2 &&& i4)
    let s ← Slice.update cells x i5
    ok (cont (iter1, s))

/-- [glaze_helped::dealt::names::unpad]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.unpad_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (cells : Slice Std.U32) (pad : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, cells1) => dealt.names.unpad_loop.body g pad iter1 cells1)
    (iter, cells)

/-- [glaze_helped::dealt::names::unpad]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.unpad
  (g : key.Group) (layout : pingo.engine.Layout) («name» : Slice Std.U8)
  (sd : Array Std.U8 48#usize) (cm : Slice Std.U8) (cells : Slice Std.U32) :
  Result (Bool × (Slice Std.U32))
  := do
  let (formed, pad) ← dealt.names.commit g layout «name» sd
  let i := Slice.len cells
  let cells1 ←
    dealt.names.unpad_loop { start := 0#usize, «end» := i } g cells pad
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) formed ()
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
      Std.U8) cm ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  ok (b, cells1)

/-- [glaze_helped::dealt::names::open]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.open_loop0.body
  (p : rows.Plan) (d : pingo.params.Derived) (a : Array Std.U8 64#usize)
  (p1 : glaze.fips.Public) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (t : pingo.steer.Table) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (d1 : pingo.params.Derived) (s : nonce.Samplers) (l : pieces.Laws)
  (i : Std.Usize) (i1 : Std.Usize) (pid : Array Std.U8 64#usize)
  (b : Std.Usize) (cms : Slice Std.U8) (sds : Slice (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cells, fine))
  | some p2 =>
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ b, p2 ]))
    let v1 ← pingo.names.input pid s1
    let s2 := alloc.vec.Vec.deref v1
    let a4 ← Slice.index_usize sds p2
    let i2 ← 64#usize * p2
    let i3 ← 64#usize * p2
    let i4 ← i3 + 64#usize
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) cms { start := i2, «end» := i4 }
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cells)
    let (b1, s5) ←
      dealt.names.unpad
        {
          plan := p,
          d,
          kid := a,
          «public» := p1,
          fraction := v,
          steering := t,
          sid := a1,
          salt := a2,
          did := a3,
          engine := d1,
          samplers := s,
          laws := l
        } { blocks := i, attempts := i1 } s2 a4 s3 s4
    let cells1 := deref_mut_back s5
    ok (cont (iter1, cells1, fine && b1))

/-- [glaze_helped::dealt::names::open]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.open_loop0
  (iter : core.ops.range.Range Std.Usize) (p : rows.Plan)
  (d : pingo.params.Derived) (a : Array Std.U8 64#usize)
  (p1 : glaze.fips.Public) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (t : pingo.steer.Table) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (d1 : pingo.params.Derived) (s : nonce.Samplers) (l : pieces.Laws)
  (i : Std.Usize) (i1 : Std.Usize) (pid : Array Std.U8 64#usize)
  (b : Std.Usize) (cms : Slice Std.U8) (sds : Slice (Array Std.U8 48#usize))
  (cells : alloc.vec.Vec Std.U32) (fine : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, cells1, fine1) => dealt.names.open_loop0.body p d a p1 v t a1
      a2 a3 d1 s l i i1 pid b cms sds iter1 cells1 fine1)
    (iter, cells, fine)

/-- [glaze_helped::dealt::names::open]: loop body 1:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.open_loop1.body
  (cells : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i1 ← x / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) out i1
    let i2 ← x % 256#usize
    let i3 ← lift (UScalar.cast .U16 i)
    let a1 ← Array.update a i2 i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze_helped::dealt::names::open]: loop 1:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.open_loop1
  (iter : core.ops.range.Range Std.Usize) (cells : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, out1) => dealt.names.open_loop1.body cells iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::names::open]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.open
  (g : key.Group) (layout : pingo.engine.Layout) (pid : Array Std.U8 64#usize)
  (b : Std.Usize) (cms : Slice Std.U8) (padded : Slice Std.U8)
  (sds : Slice (Array Std.U8 48#usize)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U16 256#usize))
    pingo.Abort)
  := do
  let r ← rows.Plan.impl.row g.plan
  let i ← pingo.names.CELLS
  let i1 ← layout.attempts * i
  let r1 ← pingo.wire.unpack padded r.cell i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len sds
    let (cells, fine) ←
      dealt.names.open_loop0 { start := 0#usize, «end» := i2 } g.plan 
        g.d g.kid g.public g.fraction g.steering g.sid g.salt g.did g.engine
        g.samplers g.laws layout.blocks layout.attempts pid b cms sds val true
    if fine
    then
      let a := Array.repeat 256#usize 0#u16
      let i3 := alloc.vec.Vec.len cells
      let i4 ← i3 / 256#usize
      let out ←
        alloc.vec.from_elem (core.clone.CloneArray 256#usize
          core.clone.CloneU16) a i4
      let i5 := alloc.vec.Vec.len cells
      let out1 ←
        dealt.names.open_loop1 { start := 0#usize, «end» := i5 } cells out
      ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err pingo.Abort.Test)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Array Std.U16 256#usize)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::dealt::names::passes]: loop body 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.names.passes_loop.body
  (scores : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (v : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ← Slice.index_usize scores p
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← dealt.relation.LIFT
    let i3 ← lift (IScalar.hcast .U32 i2)
    let i4 ← i1 + i3
    let v1 ← v + i4
    ok (cont (iter1, v1))

/-- [glaze_helped::dealt::names::passes]: loop 0:
    Source: 'glaze/helped/src/dealt/names.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.names.passes_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U16)
  (v : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, v1) => dealt.names.passes_loop.body scores iter1 v1)
    (iter, v)

/-- [glaze_helped::dealt::names::passes]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.passes
  (g : key.Group) (coin : Std.U16) (scores : Slice Std.U16) : Result Bool := do
  let v ← lift (UScalar.cast .U32 coin)
  let i := Slice.len scores
  let v1 ← dealt.names.passes_loop { start := 0#usize, «end» := i } scores v
  pingo.params.Derived.in_window g.d v1

/-- [glaze_helped::dealt::names::view]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.view
  (ct1 : Array Std.U8 64#usize) (call : Slice Std.U8)
  (proofs : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  let s ← lift (Array.to_slice ct1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, call ]))
  let s2 ← pingo.hash.xof_two (Rust.toStr "pingo/dealt-view") s1 proofs
  let vw := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut vw)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let vw1 := to_slice_mut_back s5
  ok (vw1, s4)

/-- [glaze_helped::dealt::names::lock]:
    Source: 'glaze/helped/src/dealt/names.rs' -/
def _root_.glaze_helped.dealt.names.lock
  (vw : Array Std.U8 64#usize) (keeper : Std.Usize) (key1 : dealt.fp.Ext)
  (twin : dealt.gf.Big) :
  Result mldsa.keccak.Stream
  := do
  let i ← dealt.fp.EXT_BYTES + dealt.gf.BYTES
  let keys := alloc.vec.Vec.with_capacity Std.U8 i
  let keys1 ← dealt.fp.Ext.encode key1 keys
  let keys2 ← dealt.gf.Big.encode twin keys1
  let s ← lift (Array.to_slice vw)
  let a ← pingo.hash.number keeper
  let s1 ← lift (Array.to_slice a)
  let s2 := alloc.vec.Vec.deref keys2
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let out ← pingo.hash.xof (Rust.toStr "pingo/dealt-lock") s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) keys2
  ok out

end glaze_helped
