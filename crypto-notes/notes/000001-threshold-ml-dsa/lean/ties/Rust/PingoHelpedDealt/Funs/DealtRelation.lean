-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.PingoHelpedDealt.Funs.DealtAttempt
import Rust.PingoHelpedDealt.Funs.DealtFold
import Rust.PingoHelpedDealt.Funs.DealtFp
import Rust.PingoHelpedDealt.Funs.DealtGf
import Rust.PingoHelpedDealt.Funs.DealtRelationRows
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::relation::bit]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.bit
  (weight : dealt.fp.Ext) (e : dealt.fp.Fp) (c : dealt.fold.Claim) :
  Result dealt.fold.Claim
  := do
  let weighed ← dealt.fp.Ext.scale weight e
  let c1 ← dealt.fold.Claim.push c e weighed
  let e1 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add c1.z weighed
  ok { c1 with z := e1 }

/-- [glaze_helped::dealt::relation::mask]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.mask_loop.body
  (x : Slice dealt.fp.Fp) (zero : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Slice.index_usize zero i
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let out1 ← dealt.fp.Fp.encode f2 out
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::mask]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.mask_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice dealt.fp.Fp)
  (zero : Slice dealt.fp.Fp) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.relation.mask_loop.body x zero iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::mask]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.mask
  (x : Slice dealt.fp.Fp) (zero : Slice dealt.fp.Fp)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  dealt.relation.mask_loop { start := 0#usize, «end» := i } x zero out

/-- [glaze_helped::dealt::relation::residues]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.residues_loop.body
  (r : pingo.wire.Reader) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Fp)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    dealt.fp.Fp) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, out, fine))
  | some i =>
    let b := Array.repeat 10#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i1 ← dealt.fp.BYTES * i
    let i2 ← i + 1#usize
    let i3 ← dealt.fp.BYTES * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let b1 := to_slice_mut_back s2
    let o1 ← dealt.fp.Fp.decode b1
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some x =>
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1, fine))

/-- [glaze_helped::dealt::relation::residues]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.residues_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (bytes : Slice Std.U8) (out : alloc.vec.Vec dealt.fp.Fp) (fine : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec dealt.fp.Fp) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => dealt.relation.residues_loop.body r bytes
      iter1 out1 fine1)
    (iter, out, fine)

/-- [glaze_helped::dealt::relation::residues]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.residues
  (r : pingo.wire.Reader) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec dealt.fp.Fp) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let i ← dealt.fp.BYTES * count
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity dealt.fp.Fp count
    let (s, i1, out1, fine) ←
      dealt.relation.residues_loop { start := 0#usize, «end» := count } r2 val
        out true
    if fine
    then ok (core.result.Result.Ok out1, { b := s, «at» := i1 })
    else
      ok (core.result.Result.Err pingo.Abort.Malformed, { b := s, «at» := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec dealt.fp.Fp) (core.convert.FromSame pingo.Abort)
        residual
    ok (r3, r2)

/-- [glaze_helped::dealt::relation::elements]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.elements_loop.body
  (r : pingo.wire.Reader) (all : alloc.vec.Vec dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Ext)) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec dealt.fp.Ext)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, out))
  | some i =>
    let s := alloc.vec.Vec.deref all
    let i1 ← 3#usize * i
    let e ← dealt.fp.Ext.at s i1
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::elements]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.elements_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (all : alloc.vec.Vec dealt.fp.Fp) (out : alloc.vec.Vec dealt.fp.Ext) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec dealt.fp.Ext))
  := do
  loop
    (fun (iter1, out1) => dealt.relation.elements_loop.body r all iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::elements]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.elements
  (r : pingo.wire.Reader) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec dealt.fp.Ext) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let i ← 3#usize * count
  let (r1, r2) ← dealt.relation.residues r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity dealt.fp.Ext count
    let (s, i1, out1) ←
      dealt.relation.elements_loop { start := 0#usize, «end» := count } r2 val
        out
    ok (core.result.Result.Ok out1, { b := s, «at» := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec dealt.fp.Ext) (core.convert.FromSame pingo.Abort)
        residual
    ok (r3, r2)

/-- [glaze_helped::dealt::relation::less]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.less_loop.body
  (b : Slice dealt.fp.Ext) (gaps : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some t =>
    let e ← Slice.index_usize b t
    let f ← Slice.index_usize gaps t
    let e1 ← dealt.fp.Ext.scale e f
    let e2 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub c.z e1
    ok (cont (iter1, { c with z := e2 }))

/-- [glaze_helped::dealt::relation::less]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.less_loop
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim)
  (b : Slice dealt.fp.Ext) (gaps : Slice dealt.fp.Fp) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.relation.less_loop.body b gaps iter1 c1)
    (iter, c)

/-- [glaze_helped::dealt::relation::less]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.less
  (c : dealt.fold.Claim) (b : Slice dealt.fp.Ext) (gaps : Slice dealt.fp.Fp) :
  Result dealt.fold.Claim
  := do
  let i := Slice.len gaps
  dealt.relation.less_loop { start := 0#usize, «end» := i } c b gaps

/-- [glaze_helped::dealt::relation::FOLD]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.FOLD : Std.Usize := 19#usize

/-- [glaze_helped::dealt::relation::ENTRIES]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.ENTRIES : Std.Usize := 405#usize

/-- [glaze_helped::dealt::relation::MASKS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.MASKS : Result Std.Usize := do
  let i ← 3#usize * dealt.relation.FOLD
  dealt.relation.ENTRIES + i

/-- [glaze_helped::dealt::relation::SCALE]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.SCALE : Result dealt.relation.rows.Scale := do
  let i ← 1#i64 <<< 24#i32
  ok { b0 := i, bits := 30#u32 }

/-- [glaze_helped::dealt::relation::BODY]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.BODY : Result Std.Usize := do
  let i ← dealt.fp.BYTES * dealt.relation.ENTRIES
  let s ← dealt.relation.SCALE
  let i1 ← dealt.relation.rows.Scale.len s
  let i2 ← i + i1
  let i3 ← dealt.fp.EXT_BYTES * dealt.relation.FOLD
  i2 + i3

/-- [glaze_helped::dealt::relation::LIFT]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.LIFT : Result Std.I64 := 1#i64 <<< 12#i32

/-- [glaze_helped::dealt::relation::LEAF]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.LEAF : Std.Usize := 259#usize

/-- [glaze_helped::dealt::relation::LEVELS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.LEVELS : Std.Usize := 9#usize

/-- [glaze_helped::dealt::relation::rule::ROWS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.ROWS : Std.Usize := 29#usize

/-- [glaze_helped::dealt::relation::EQUATIONS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.EQUATIONS : Result Std.Usize :=
  dealt.relation.rule.ROWS + dealt.relation.rows.ROWS

/-- [glaze_helped::dealt::relation::FOLDING]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.FOLDING : Str := Rust.toStr "pingo/dealt-fold"

/-- [glaze_helped::dealt::relation::CUT]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.CUT : Std.U32 := 36#u32

/-- [glaze_helped::dealt::relation::LOW]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.LOW : Std.U32 := 19#u32

/-- [glaze_helped::dealt::relation::GAP]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.GAP : Std.U32 := 25#u32

/-- [glaze_helped::dealt::relation::LIMB_SCAN]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.LIMB_SCAN : pingo.squares.Scan :=
  { bits := 34#u32, tries := 51#usize }

/-- [glaze_helped::dealt::relation::GAP_SCAN]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.GAP_SCAN : pingo.squares.Scan :=
  { bits := 30#u32, tries := 71#usize }

/-- [glaze_helped::dealt::relation::at::U]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.at.U : Std.Usize := 257#usize

/-- [glaze_helped::dealt::relation::at::RADIUS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.RADIUS : Std.Usize := 259#usize

/-- [glaze_helped::dealt::relation::at::PAD]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.at.PAD : Std.Usize := 260#usize

/-- [glaze_helped::dealt::relation::at::PRODUCT]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.PRODUCT : Std.Usize := 261#usize

/-- [glaze_helped::dealt::relation::at::HIGH]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.HIGH : Std.Usize := 262#usize

/-- [glaze_helped::dealt::relation::at::LOW]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.at.LOW : Std.Usize := 263#usize

/-- [glaze_helped::dealt::relation::at::ROOTS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.ROOTS : Std.Usize := 264#usize

/-- [glaze_helped::dealt::relation::at::WRAP]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.WRAP : Std.Usize := 291#usize

/-- [glaze_helped::dealt::relation::at::SHELL]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.SHELL : Std.Usize := 293#usize

/-- [glaze_helped::dealt::relation::at::CARRY]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.CARRY : Std.Usize := 308#usize

/-- [glaze_helped::dealt::relation::at::ROWS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.at.ROWS : Std.Usize := 309#usize

/-- [glaze_helped::dealt::relation::rule::NORM]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.NORM : Std.Usize := 0#usize

/-- [glaze_helped::dealt::relation::rule::LIMB]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.LIMB : Std.Usize := 1#usize

/-- [glaze_helped::dealt::relation::rule::RADIUS]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.RADIUS : Std.Usize := 3#usize

/-- [glaze_helped::dealt::relation::rule::PAD_LONG]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.PAD_LONG : Std.Usize := 4#usize

/-- [glaze_helped::dealt::relation::rule::PAD_SHORT]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.PAD_SHORT : Std.Usize := 5#usize

/-- [glaze_helped::dealt::relation::rule::SPLIT]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.SPLIT : Std.Usize := 6#usize

/-- [glaze_helped::dealt::relation::rule::HIGH]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.HIGH : Std.Usize := 7#usize

/-- [glaze_helped::dealt::relation::rule::UP]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.relation.rule.UP : Std.Usize := 8#usize

/-- [glaze_helped::dealt::relation::rule::DOWN]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.DOWN : Std.Usize := 9#usize

/-- [glaze_helped::dealt::relation::rule::BIT]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rule.BIT : Std.Usize := 10#usize

/-- [glaze_helped::dealt::relation::centre]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.centre (i : Std.Usize) : Result Std.I64 := do
  if i = dealt.relation.at.U
  then 1#i64 <<< 16#i32
  else
    let i1 ← dealt.relation.at.U + 1#usize
    if i = i1
    then 1#i64 <<< 16#i32
    else
      if i = dealt.relation.at.RADIUS
      then 1#i64 <<< 16#i32
      else
        if i = dealt.relation.at.HIGH
        then 1#i64 <<< 16#i32
        else if i = dealt.relation.at.LOW
             then 1#i64 <<< 18#i32
             else ok 0#i64

/-- [glaze_helped::dealt::relation::{impl core::clone::Clone for glaze_helped::dealt::relation::Numbers}::clone]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreCloneClone.clone
  (self : dealt.relation.Numbers) : Result dealt.relation.Numbers := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::clone::Clone for glaze_helped::dealt::relation::Numbers}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreCloneClone : core.clone.Clone
  dealt.relation.Numbers := {
  clone := dealt.relation.Numbers.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::marker::Copy for glaze_helped::dealt::relation::Numbers}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreMarkerCopy : core.marker.Copy
  dealt.relation.Numbers := {
  cloneInst := dealt.relation.Numbers.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::marker::StructuralPartialEq for glaze_helped::dealt::relation::Numbers}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq dealt.relation.Numbers := {
}

/-- [glaze_helped::dealt::relation::{impl core::cmp::PartialEq<glaze_helped::dealt::relation::Numbers> for glaze_helped::dealt::relation::Numbers}::eq]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
  (self : dealt.relation.Numbers) (other : dealt.relation.Numbers) :
  Result Bool
  := do
  if self.b = other.b
  then
    if self.half = other.half
    then ok (self.theta = other.theta)
    else ok false
  else ok false

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::cmp::PartialEq<glaze_helped::dealt::relation::Numbers> for glaze_helped::dealt::relation::Numbers}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreCmpPartialEqNumbers : core.cmp.PartialEq
  dealt.relation.Numbers dealt.relation.Numbers := {
  eq := dealt.relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
}

/-- [glaze_helped::dealt::relation::{impl core::cmp::Eq for glaze_helped::dealt::relation::Numbers}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreCmpEq.assert_fields_are_eq
  (self : dealt.relation.Numbers) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::cmp::Eq for glaze_helped::dealt::relation::Numbers}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Numbers.Insts.CoreCmpEq : core.cmp.Eq dealt.relation.Numbers
  := {
  partialEqInst := dealt.relation.Numbers.Insts.CoreCmpPartialEqNumbers
  assert_fields_are_eq :=
    dealt.relation.Numbers.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Numbers}::new]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Numbers.new
  (d : pingo.params.Derived) : Result dealt.relation.Numbers := do
  let b ← lift (IScalar.cast .I128 d.b)
  let i ← 1#i128 <<< 65#i32
  let i1 ← 232#i128 * b
  let i2 ← 1#i128 <<< 51#i32
  let i3 ← glaze.fixed.mul_div i1 i2 10000#i128
  let i4 ← i + i3
  let i5 ← 12#i128 <<< 73#i32
  let i6 ← 1#i128 <<< 100#i32
  let i7 ← pingo.params.LN2_WIDE >>> 26#i32
  let i8 ← 1000000#i128 * i7
  let i9 ← glaze.fixed.mul_div i5 i6 i8
  let wide ← i4 + i9
  let i10 ← b * b
  let i11 ← pingo.params.LN2_WIDE >>> 20#i32
  let i12 ← glaze.fixed.mul_shift i10 i11 118#u32
  let i13 ← lift (IScalar.cast .I64 i12)
  let i14 ← wide >>> 40#i32
  let i15 ← lift (IScalar.cast .I64 i14)
  ok { b := d.b, half := i13, theta := i15 }

/-- [glaze_helped::dealt::relation::{impl core::clone::Clone for glaze_helped::dealt::relation::Statement<'a>}::clone]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Statement.Insts.CoreCloneClone.clone
  (self : dealt.relation.Statement) : Result dealt.relation.Statement := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::clone::Clone for glaze_helped::dealt::relation::Statement<'a>}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Statement.Insts.CoreCloneClone : core.clone.Clone
  dealt.relation.Statement := {
  clone := dealt.relation.Statement.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::relation::{impl core::marker::Copy for glaze_helped::dealt::relation::Statement<'a>}]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.Statement.Insts.CoreMarkerCopy : core.marker.Copy
  dealt.relation.Statement := {
  cloneInst := dealt.relation.Statement.Insts.CoreCloneClone
}

/-- [glaze_helped::dealt::relation::masked_leaf]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.masked_leaf_loop.body
  (f : dealt.attempt.Fixed) (zero : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (dealt.attempt.Fixed × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, out))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Array.index_usize f.base.a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let f1 ← dealt.fp.Fp.signed i2
    let f2 ← Slice.index_usize zero i
    let f3 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
    let v1 ← alloc.vec.Vec.push v f3
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::masked_leaf]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.masked_leaf_loop
  (iter : core.ops.range.Range Std.Usize) (f : dealt.attempt.Fixed)
  (zero : Slice dealt.fp.Fp)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (dealt.attempt.Fixed × (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  loop
    (fun (iter1, out1) => dealt.relation.masked_leaf_loop.body f zero iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::masked_leaf]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.masked_leaf
  (f : dealt.attempt.Fixed) (zero : Slice dealt.fp.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp dealt.relation.LEAF
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let (f1, out1) ←
    dealt.relation.masked_leaf_loop
      { start := 0#usize, «end» := pingo.params.DIM } f zero out
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out1
  let i ← Array.index_usize f1.u 0#usize
  let i1 ← lift (UScalar.cast .U64 i)
  let f2 ← dealt.fp.Fp.small i1
  let f3 ← Slice.index_usize zero dealt.relation.at.U
  let f4 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
  let v2 ← alloc.vec.Vec.push v1 f4
  let out2 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out2
  let i2 ← Array.index_usize f1.u 1#usize
  let i3 ← lift (UScalar.cast .U64 i2)
  let f5 ← dealt.fp.Fp.small i3
  let i4 ← dealt.relation.at.U + 1#usize
  let f6 ← Slice.index_usize zero i4
  let f7 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f5 f6
  let v4 ← alloc.vec.Vec.push v3 f7
  ok (deref_mut_back1 v4)

/-- [glaze_helped::dealt::relation::roots]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.roots
  (out : Slice Std.I128) (g : Std.Usize) (x : Std.I128)
  (scan : pingo.squares.Scan) (bad : Std.U128) :
  Result ((Slice Std.I128) × Std.U128)
  := do
  let i ← scan.bits - 2#u32
  let (i1, bad1) ← pingo.relation.within x i bad
  let i2 ← i1 <<< 2#i32
  let n ← lift (i2 ||| 1#u128)
  let i3 ← 3#usize * g
  let i4 ← dealt.relation.at.ROOTS + i3
  let i5 ← lift (UScalar.cast .U64 n)
  let a ← pingo.squares.three i5 scan
  let s ← lift (Array.to_slice a)
  pingo.relation.put out i4 s n bad1

/-- [glaze_helped::dealt::relation::turned]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.turned_loop0.body
  (kappa : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (full : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 256#usize))) (zeroize.Zeroizing (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done full)
  | some t =>
    let i ← Array.index_usize kappa t
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) full
    let a1 ← Array.update a t i
    let i1 ← Array.index_usize kappa t
    let i2 ← core.num.I64.wrapping_neg i1
    let full1 := deref_mut_back a1
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) full1
    let i3 ← 256#usize - t
    let a3 ← Array.update a2 i3 i2
    let z := deref_mut_back1 a3
    ok (cont (iter1, z))

/-- [glaze_helped::dealt::relation::turned]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.turned_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 128#usize)
  (full : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, full1) => dealt.relation.turned_loop0.body kappa iter1 full1)
    (iter, full)

/-- [glaze_helped::dealt::relation::turned]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.turned_loop1.body
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (long : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i3 ← Array.index_usize a1 i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← lift (core.num.I128.wrapping_mul i2 i4)
    let long1 ← lift (core.num.I128.wrapping_add long i5)
    ok (cont (iter1, long1))

/-- [glaze_helped::dealt::relation::turned]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.turned_loop1
  (iter : core.ops.range.Range Std.Usize)
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize)) (long : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, long1) => dealt.relation.turned_loop1.body kc iter1 long1)
    (iter, long)

/-- [glaze_helped::dealt::relation::turned]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.turned
  (c : Array Std.I64 256#usize) (kappa : Array Std.I64 128#usize) :
  Result ((zeroize.Zeroizing (Array Std.I64 256#usize)) × Std.I128)
  := do
  let a := Array.repeat 256#usize 0#i64
  let full ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← Array.index_usize kappa 0#usize
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) full
  let a2 ← Array.update a1 0#usize i
  let z := deref_mut_back a2
  let full1 ←
    dealt.relation.turned_loop0
      { start := 1#usize, «end» := pingo.params.KAPPA } kappa z
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      full1
  let a4 ← glaze.ring.mul_sparse c a3
  let kc ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a4
  let long ←
    dealt.relation.turned_loop1 { start := 0#usize, «end» := 256#usize } kc
      0#i128
  ok (kc, long)

/-- [glaze_helped::dealt::relation::product]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.product_loop0_loop0.body
  (a : Array Std.I64 257#usize) (row : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Slice.index_usize row j
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Array.index_usize a j
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let sum1 ← lift (core.num.I64.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [glaze_helped::dealt::relation::product]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 257#usize)
  (row : Slice Std.I32) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => dealt.relation.product_loop0_loop0.body a row iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::dealt::relation::product]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.product_loop0.body
  (rotation : Slice Std.I32) (kc : Array Std.I64 256#usize) (pad : Std.I64)
  (a : Array Std.I64 257#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i * pingo.params.DIM
    let i2 ← i + 1#usize
    let i3 ← i2 * pingo.params.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I32) rotation { start := i1, «end» := i3 }
    let sum ←
      dealt.relation.product_loop0_loop0
        { start := 0#usize, «end» := pingo.params.DIM } a row 0#i64
    let k ← if i < 256#usize
            then Array.index_usize kc i
            else ok pad
    let i4 ← lift (IScalar.cast .I128 sum)
    let i5 ← lift (IScalar.cast .I128 k)
    let i6 ← lift (core.num.I128.wrapping_mul i4 i5)
    let out1 ← lift (core.num.I128.wrapping_add out i6)
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::product]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.product_loop0
  (iter : core.ops.range.Range Std.Usize) (rotation : Slice Std.I32)
  (kc : Array Std.I64 256#usize) (pad : Std.I64) (a : Array Std.I64 257#usize)
  (out : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, out1) => dealt.relation.product_loop0.body rotation kc pad a
      iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::product]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.product
  (rotation : Slice Std.I32) (kc : Array Std.I64 256#usize) (pad : Std.I64)
  (a : Array Std.I64 257#usize) :
  Result Std.I128
  := do
  dealt.relation.product_loop0 { start := 0#usize, «end» := pingo.params.DIM }
    rotation kc pad a 0#i128

/-- [glaze_helped::dealt::relation::shell]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.shell_loop.body
  (shell : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.I128) (most : Array Std.I64 3#usize) (named : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128) ×
    (Array Std.I64 3#usize) × Std.I64) ((Slice Std.I128) × (Array Std.I64
    3#usize) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, most, named))
  | some l =>
    let i ← lift (shell ^^^ l)
    let other ← lift (UScalar.hcast .I64 i)
    let i1 ← core.num.I64.wrapping_neg other
    let i2 ← lift (other ||| i1)
    let i3 ← i2 >>> 63#i32
    let i4 ← lift (~~~ i3)
    let here ← core.hint.black_box i4
    let a ← dealt.attempt.LIMITS
    let a1 ← Array.index_usize a 0#usize
    let i5 ← Array.index_usize a1 l
    let i6 ← lift (UScalar.hcast .I64 i5)
    let i7 ← i6 - 1#i64
    let i8 ← lift (here &&& i7)
    let i9 ← Array.index_usize most 0#usize
    let i10 ← lift (i9 ||| i8)
    let most1 ← Array.update most 0#usize i10
    let a2 ← dealt.attempt.LIMITS
    let a3 ← Array.index_usize a2 1#usize
    let i11 ← Array.index_usize a3 l
    let i12 ← lift (UScalar.hcast .I64 i11)
    let i13 ← i12 - 1#i64
    let i14 ← lift (here &&& i13)
    let i15 ← Array.index_usize most1 1#usize
    let i16 ← lift (i15 ||| i14)
    let most2 ← Array.update most1 1#usize i16
    let i17 ← Array.index_usize pingo.params.ENDS l
    let i18 ← lift (here &&& i17)
    let i19 ← Array.index_usize most2 2#usize
    let i20 ← lift (i19 ||| i18)
    let (_, index_mut_back) ← Array.index_mut_usize most2 2#usize
    let named1 ← lift (named ||| here)
    if l > 0#usize
    then
      let i21 ← lift (here &&& 1#i64)
      let i22 ← dealt.relation.at.SHELL + l
      let i23 ← i22 - 1#usize
      let i24 ← lift (IScalar.cast .I128 i21)
      let s ← Slice.update out i23 i24
      let a4 := index_mut_back i20
      ok (cont (iter1, s, a4, named1))
    else let a4 := index_mut_back i20
         ok (cont (iter1, out, a4, named1))

/-- [glaze_helped::dealt::relation::shell]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.shell_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I128)
  (shell : Std.Usize) (most : Array Std.I64 3#usize) (named : Std.I64) :
  Result ((Slice Std.I128) × (Array Std.I64 3#usize) × Std.I64)
  := do
  loop
    (fun (iter1, out1, most1, named1) => dealt.relation.shell_loop.body shell
      iter1 out1 most1 named1)
    (iter, out, most, named)

/-- [glaze_helped::dealt::relation::shell]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.shell
  (out : Slice Std.I128) (shell : Std.Usize) (bad : Std.U128) :
  Result ((Array Std.I64 3#usize) × (Slice Std.I128) × Std.U128)
  := do
  let most := Array.repeat 3#usize 0#i64
  let (out1, most1, named) ←
    dealt.relation.shell_loop
      { start := 0#usize, «end» := pingo.params.SHELLS } out shell most 0#i64
  let i ← lift (~~~ named)
  let i1 ← lift (IScalar.hcast .U128 i)
  let bad1 ← lift (bad ||| i1)
  ok (most1, out1, bad1)

/-- [glaze_helped::dealt::relation::direction]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.direction_loop.body
  (a : Array Std.I64 257#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.I128) (norm : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128) ×
    Std.I64) (Std.I64 × (Slice Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (norm, out))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let s ← Slice.update out i i2
    let i3 ← Array.index_usize a i
    let i4 ← Array.index_usize a i
    let i5 ← lift (core.num.I64.wrapping_mul i3 i4)
    let norm1 ← lift (core.num.I64.wrapping_add norm i5)
    ok (cont (iter1, s, norm1))

/-- [glaze_helped::dealt::relation::direction]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.direction_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I128)
  (a : Array Std.I64 257#usize) (norm : Std.I64) :
  Result (Std.I64 × (Slice Std.I128))
  := do
  loop
    (fun (iter1, out1, norm1) => dealt.relation.direction_loop.body a iter1
      out1 norm1)
    (iter, out, norm)

/-- [glaze_helped::dealt::relation::direction]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.direction
  (out : Slice Std.I128) (a : Array Std.I64 257#usize) :
  Result (Std.I64 × (Slice Std.I128))
  := do
  dealt.relation.direction_loop { start := 0#usize, «end» := pingo.params.DIM }
    out a 0#i64

/-- [glaze_helped::dealt::relation::limbs]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.limbs_loop.body
  (u : Array Std.U32 2#usize) (shifts : Array Std.U32 2#usize)
  (most : Array Std.I64 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.I128) (bad : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128) ×
    Std.U128) ((Slice Std.I128) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bad))
  | some t =>
    let i ← Array.index_usize u t
    let i1 ← Array.index_usize shifts t
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let sum ← lift (UScalar.hcast .I128 i2)
    let i3 ← 1#i128 <<< dealt.attempt.LIMB_BITS
    let i4 ← i3 - 1#i128
    let rank ← lift (sum &&& i4)
    let i5 ← Array.index_usize u t
    let i6 ← dealt.relation.at.U + t
    let i7 ← lift (UScalar.hcast .I128 i5)
    let out1 ← Slice.update out i6 i7
    let i8 ← dealt.relation.at.WRAP + t
    let i9 ← sum >>> dealt.attempt.LIMB_BITS
    let out2 ← Slice.update out1 i8 i9
    let i10 ← 1#usize + t
    let i11 ← Array.index_usize most t
    let i12 ← lift (IScalar.cast .I128 i11)
    let i13 ← lift (core.num.I128.wrapping_sub i12 rank)
    let i14 ← lift (core.num.I128.wrapping_mul rank i13)
    let (out3, bad1) ←
      dealt.relation.roots out2 i10 i14 dealt.relation.LIMB_SCAN bad
    ok (cont (iter1, out3, bad1))

/-- [glaze_helped::dealt::relation::limbs]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.limbs_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I128)
  (u : Array Std.U32 2#usize) (shifts : Array Std.U32 2#usize)
  (most : Array Std.I64 3#usize) (bad : Std.U128) :
  Result ((Slice Std.I128) × Std.U128)
  := do
  loop
    (fun (iter1, out1, bad1) => dealt.relation.limbs_loop.body u shifts most
      iter1 out1 bad1)
    (iter, out, bad)

/-- [glaze_helped::dealt::relation::limbs]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.limbs
  (out : Slice Std.I128) (u : Array Std.U32 2#usize)
  (shifts : Array Std.U32 2#usize) (most : Array Std.I64 3#usize)
  (bad : Std.U128) :
  Result ((Slice Std.I128) × Std.U128)
  := do
  dealt.relation.limbs_loop { start := 0#usize, «end» := 2#usize } out u shifts
    most bad

/-- [glaze_helped::dealt::relation::entries]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.entries
  (n : dealt.relation.Numbers) (st : dealt.relation.Statement)
  (w : dealt.relation.Witness) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.I128)) × Bool)
  := do
  let v ←
    alloc.vec.from_elem core.clone.CloneI128 0#i128 dealt.relation.at.ROWS
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let p ← dealt.relation.turned st.c w.kappa
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (norm, s1) ← dealt.relation.direction s w.a
  let (kc, long) := p
  let i ← lift (IScalar.cast .I128 n.b)
  let i1 ← lift (IScalar.cast .I128 n.b)
  let i2 ← i * i1
  let i3 ← lift (core.num.I128.wrapping_sub i2 long)
  let (i4, bad) ← pingo.relation.within i3 62#u32 0#u128
  let room ← lift (UScalar.hcast .I128 i4)
  let i5 ← lift (IScalar.hcast .U128 room)
  let i6 ← glaze.fixed.isqrt i5
  let pad ← lift (UScalar.hcast .I128 i6)
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) kc
  let i7 ← lift (IScalar.cast .I64 pad)
  let i8 ← dealt.relation.product st.rotation a i7 w.a
  let i9 ← dealt.relation.CUT - 1#u32
  let i10 ← 1#i128 <<< i9
  let y ← lift (core.num.I128.wrapping_add i8 i10)
  let psi ← y >>> dealt.relation.CUT
  let i11 ← y >>> dealt.relation.LOW
  let i12 ← 1#i128 <<< dealt.attempt.LIMB_BITS
  let i13 ← i12 - 1#i128
  let high ← lift (i11 &&& i13)
  let i14 ← lift (IScalar.cast .I128 w.score)
  let i15 ← i14 <<< dealt.relation.GAP
  let i16 ← lift (IScalar.cast .I128 n.half)
  let i17 ← lift (core.num.I128.wrapping_add i15 i16)
  let i18 ← lift (IScalar.cast .I128 w.radius)
  let i19 ← lift (core.num.I128.wrapping_mul psi i18)
  let gap ← lift (core.num.I128.wrapping_add i17 i19)
  let i20 ← lift (UScalar.hcast .I64 st.sent)
  let i21 ← lift (UScalar.hcast .I64 w.mask)
  let i22 ← lift (core.num.I64.wrapping_add i20 i21)
  let i23 ← lift (core.num.I64.wrapping_sub i22 w.score)
  let i24 ← dealt.relation.LIFT
  let carry ← lift (core.num.I64.wrapping_sub i23 i24)
  let i25 ← 1#i64 <<< pingo.params.SCORE_BITS
  let i26 ← lift (~~~ i25)
  let i27 ← lift (carry &&& i26)
  let i28 ← lift (IScalar.hcast .U128 i27)
  let i29 ← lift (w.mask ^^^ w.twins)
  let i30 ← lift (i29 ^^^ st.chi)
  let i31 ← lift (UScalar.cast .U128 i30)
  let i32 ← lift (i28 ||| i31)
  let bad1 ← lift (bad ||| i32)
  let v2 := deref_mut_back1 s1
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out1
  let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
  let (most, s3, bad2) ← dealt.relation.shell s2 w.shell bad1
  let v4 := deref_mut_back3 s3
  let out2 := deref_mut_back2 v4
  let (v5, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out2
  let (s4, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v5)
  let (s5, bad3) ← dealt.relation.limbs s4 w.u st.shifts most bad2
  let v6 := deref_mut_back5 s5
  let out3 := deref_mut_back4 v6
  let (v7, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out3
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128) v7
      dealt.relation.at.RADIUS
  let i33 ← lift (IScalar.cast .I128 w.radius)
  let v8 := index_mut_back i33
  let out4 := deref_mut_back6 v8
  let (v9, deref_mut_back7) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out4
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128) v9
      dealt.relation.at.PAD
  let v10 := index_mut_back1 pad
  let out5 := deref_mut_back7 v10
  let (v11, deref_mut_back8) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out5
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      v11 dealt.relation.at.PRODUCT
  let v12 := index_mut_back2 psi
  let out6 := deref_mut_back8 v12
  let (v13, deref_mut_back9) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out6
  let (_, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      v13 dealt.relation.at.HIGH
  let i34 ← 1#i128 <<< dealt.relation.LOW
  let i35 ← i34 - 1#i128
  let v14 := index_mut_back3 high
  let out7 := deref_mut_back9 v14
  let (v15, deref_mut_back10) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out7
  let (_, index_mut_back4) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      v15 dealt.relation.at.LOW
  let i36 ← lift (y &&& i35)
  let i37 ← carry >>> pingo.params.SCORE_BITS
  let v16 := index_mut_back4 i36
  let out8 := deref_mut_back10 v16
  let (v17, deref_mut_back11) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out8
  let (_, index_mut_back5) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
      v17 dealt.relation.at.CARRY
  let i38 ← lift (IScalar.cast .I128 i37)
  let i39 ← Array.index_usize most 2#usize
  let i40 ← lift (core.num.I64.wrapping_sub i39 w.radius)
  let inside ← lift (core.num.I64.wrapping_mul w.radius i40)
  let i41 ← lift (core.num.I128.wrapping_mul pad pad)
  let left ← lift (core.num.I128.wrapping_sub room i41)
  let v18 := index_mut_back5 i38
  let out9 := deref_mut_back11 v18
  let (v19, deref_mut_back12) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out9
  let (s6, deref_mut_back13) ← lift (alloc.vec.Vec.deref_mut v19)
  let i42 ← pingo.relation.NORM
  let i43 ← pingo.relation.NORM
  let i44 ← i42 * i43
  let i45 ← lift (core.num.I64.wrapping_sub i44 norm)
  let i46 ← lift (IScalar.cast .I128 i45)
  let (s7, bad4) ← dealt.relation.roots s6 0#usize i46 pingo.squares.NORM bad3
  let v20 := deref_mut_back13 s7
  let out10 := deref_mut_back12 v20
  let (v21, deref_mut_back14) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out10
  let (s8, deref_mut_back15) ← lift (alloc.vec.Vec.deref_mut v21)
  let i47 ← lift (IScalar.cast .I128 inside)
  let (s9, bad5) ←
    dealt.relation.roots s8 3#usize i47 pingo.squares.RADIUS bad4
  let v22 := deref_mut_back15 s9
  let out11 := deref_mut_back14 v22
  let (v23, deref_mut_back16) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out11
  let (s10, deref_mut_back17) ← lift (alloc.vec.Vec.deref_mut v23)
  let (s11, bad6) ←
    dealt.relation.roots s10 4#usize left pingo.squares.PAD bad5
  let v24 := deref_mut_back17 s11
  let out12 := deref_mut_back16 v24
  let (v25, deref_mut_back18) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out12
  let (s12, deref_mut_back19) ← lift (alloc.vec.Vec.deref_mut v25)
  let i48 ← lift (core.num.I128.wrapping_add pad pad)
  let i49 ← lift (core.num.I128.wrapping_sub i48 left)
  let (s13, bad7) ← dealt.relation.roots s12 5#usize i49 pingo.squares.PAD bad6
  let v26 := deref_mut_back19 s13
  let out13 := deref_mut_back18 v26
  let (v27, deref_mut_back20) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out13
  let (s14, deref_mut_back21) ← lift (alloc.vec.Vec.deref_mut v27)
  let i50 ← 1#i128 <<< dealt.attempt.LIMB_BITS
  let i51 ← i50 - 1#i128
  let i52 ← lift (core.num.I128.wrapping_sub i51 high)
  let i53 ← lift (core.num.I128.wrapping_mul high i52)
  let (s15, bad8) ←
    dealt.relation.roots s14 6#usize i53 dealt.relation.LIMB_SCAN bad7
  let v28 := deref_mut_back21 s15
  let out14 := deref_mut_back20 v28
  let (v29, deref_mut_back22) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out14
  let (s16, deref_mut_back23) ← lift (alloc.vec.Vec.deref_mut v29)
  let i54 ← lift (IScalar.cast .I128 n.theta)
  let i55 ← lift (core.num.I128.wrapping_sub i54 gap)
  let (s17, bad9) ←
    dealt.relation.roots s16 7#usize i55 dealt.relation.GAP_SCAN bad8
  let v30 := deref_mut_back23 s17
  let out15 := deref_mut_back22 v30
  let (v31, deref_mut_back24) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) out15
  let (s18, deref_mut_back25) ← lift (alloc.vec.Vec.deref_mut v31)
  let i56 ← lift (IScalar.cast .I128 n.theta)
  let i57 ← lift (core.num.I128.wrapping_add i56 gap)
  let (s19, bad10) ←
    dealt.relation.roots s18 8#usize i57 dealt.relation.GAP_SCAN bad9
  let v32 := deref_mut_back25 s19
  let out16 := deref_mut_back24 v32
  let i58 ← core.hint.black_box bad10
  let b ← ct.open core.core.marker.CopyBool (i58 = 0#u128)
  ok (out16, b)

/-- [glaze_helped::dealt::relation::spin]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.spin_loop0_loop0.body
  (x : Slice dealt.fp.Fp) (c : Array Std.I64 256#usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← i + 256#usize
    let i2 ← i1 - e
    let i3 ← i2 % 256#usize
    let f ← Slice.index_usize x i3
    let i4 ← dealt.fp.Fp.value f
    let term ← lift (UScalar.hcast .I128 i4)
    let i5 ← Array.index_usize c e
    let i6 ←
      if (i5 > 0#i64) = (i >= e)
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes)) sums
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
            v i
        ok (core.num.I128.wrapping_add i7 term)
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes)) sums
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
            v i
        ok (core.num.I128.wrapping_sub i7 term)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) sums
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        v i
    let v1 := index_mut_back i6
    let sums1 := deref_mut_back v1
    ok (cont (iter1, sums1))

/-- [glaze_helped::dealt::relation::spin]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.spin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice dealt.fp.Fp)
  (c : Array Std.I64 256#usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) (e : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, sums1) => dealt.relation.spin_loop0_loop0.body x c e iter1
      sums1)
    (iter, sums)

/-- [glaze_helped::dealt::relation::spin]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.spin_loop0.body
  (x : Slice dealt.fp.Fp) (c : Array Std.I64 256#usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I128))) (zeroize.Zeroizing (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some e =>
    let i ← Array.index_usize c e
    if i != 0#i64
    then
      let sums1 ←
        dealt.relation.spin_loop0_loop0 { start := 0#usize, «end» := count } x
          c sums e
      ok (cont (iter1, sums1))
    else ok (cont (iter1, sums))

/-- [glaze_helped::dealt::relation::spin]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.spin_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice dealt.fp.Fp)
  (c : Array Std.I64 256#usize) (count : Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I128)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, sums1) => dealt.relation.spin_loop0.body x c count iter1
      sums1)
    (iter, sums)

/-- [glaze_helped::dealt::relation::spin]: loop body 2:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.spin_loop1.body
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) sums
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v1 i
    let f ← dealt.fp.Fp.signed i1
    let v2 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::spin]: loop 2:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.spin_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, out1) => dealt.relation.spin_loop1.body sums iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::spin]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.spin
  (x : Slice dealt.fp.Fp) (c : Array Std.I64 256#usize) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 count
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) v
  let sums1 ←
    dealt.relation.spin_loop0 { start := 0#usize, «end» := 256#usize } x c
      count sums
  let i ← count + 1#usize
  let v1 := alloc.vec.Vec.with_capacity dealt.fp.Fp i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  dealt.relation.spin_loop1 { start := 0#usize, «end» := count } sums1 out

/-- [glaze_helped::dealt::relation::turn]: loop body 2:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.turn_loop0_loop0_loop0.body
  (row : Slice Std.I32) (l : Std.Usize) (limb : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I64 257#usize) 3#usize))) (zeroize.Zeroizing (Array
    (Array Std.I64 257#usize) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some p =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize
        257#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let a1 ← Array.index_usize a l
    let i ← Array.index_usize a1 p
    let i1 ← Slice.index_usize row p
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_mul limb i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize
        257#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let (a3, index_mut_back) ← Array.index_mut_usize a2 l
    let a4 ← Array.update a3 p i4
    let a5 := index_mut_back a4
    let z := deref_mut_back a5
    ok (cont (iter1, z))

/-- [glaze_helped::dealt::relation::turn]: loop 2:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.turn_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  (row : Slice Std.I32) (l : Std.Usize) (limb : Std.I64) :
  Result (zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  := do
  loop
    (fun (iter1, sums1) => dealt.relation.turn_loop0_loop0_loop0.body row l
      limb iter1 sums1)
    (iter, sums)

/-- [glaze_helped::dealt::relation::turn]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.turn_loop0_loop0.body
  (k : Slice dealt.fp.Fp) (i : Std.Usize) (row : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I64 257#usize) 3#usize))) (zeroize.Zeroizing (Array
    (Array Std.I64 257#usize) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let f ← Slice.index_usize k i
    let i1 ← dealt.fp.Fp.value f
    let i2 ← 27#usize * l
    let i3 ← i1 >>> i2
    let i4 ← lift (UScalar.hcast .I32 i3)
    let i5 ← 1#i32 <<< 27#i32
    let i6 ← i5 - 1#i32
    let i7 ← lift (i4 &&& i6)
    let limb ← lift (IScalar.cast .I64 i7)
    let sums1 ←
      dealt.relation.turn_loop0_loop0_loop0
        { start := 0#usize, «end» := pingo.params.DIM } sums row l limb
    ok (cont (iter1, sums1))

/-- [glaze_helped::dealt::relation::turn]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Slice dealt.fp.Fp)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  (i : Std.Usize) (row : Slice Std.I32) :
  Result (zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  := do
  loop
    (fun (iter1, sums1) => dealt.relation.turn_loop0_loop0.body k i row iter1
      sums1)
    (iter, sums)

/-- [glaze_helped::dealt::relation::turn]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.turn_loop0.body
  (k : Slice dealt.fp.Fp) (rotation : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I64 257#usize) 3#usize))) (zeroize.Zeroizing (Array
    (Array Std.I64 257#usize) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← i * pingo.params.DIM
    let i2 ← i + 1#usize
    let i3 ← i2 * pingo.params.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I32) rotation { start := i1, «end» := i3 }
    let sums1 ←
      dealt.relation.turn_loop0_loop0 { start := 0#usize, «end» := 3#usize } k
        sums i row
    ok (cont (iter1, sums1))

/-- [glaze_helped::dealt::relation::turn]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.turn_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Slice dealt.fp.Fp)
  (rotation : Slice Std.I32)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize)) :
  Result (zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  := do
  loop
    (fun (iter1, sums1) => dealt.relation.turn_loop0.body k rotation iter1
      sums1)
    (iter, sums)

/-- [glaze_helped::dealt::relation::turn]: loop body 3:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.turn_loop1.body
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize
        257#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let a1 ← Array.index_usize a 1#usize
    let i ← Array.index_usize a1 p
    let i1 ← lift (IScalar.cast .I128 i)
    let i2 ← i1 <<< 27#i32
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize
        257#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let a3 ← Array.index_usize a2 0#usize
    let i3 ← Array.index_usize a3 p
    let i4 ← lift (IScalar.cast .I128 i3)
    let low ← lift (core.num.I128.wrapping_add i2 i4)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (Array.Insts.ZeroizeZeroize
        257#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let a5 ← Array.index_usize a4 2#usize
    let i5 ← Array.index_usize a5 p
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← i6 <<< 54#i32
    let i8 ← lift (core.num.I128.wrapping_add low i7)
    let f ← dealt.fp.Fp.signed i8
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::turn]: loop 3:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.turn_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 257#usize) 3#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, out1) => dealt.relation.turn_loop1.body sums iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::turn]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.turn
  (k : Slice dealt.fp.Fp) (rotation : Slice Std.I32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let a := Array.repeat 257#usize 0#i64
  let a1 := Array.repeat 3#usize a
  let sums ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (Array.Insts.ZeroizeZeroize 257#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) a1
  let sums1 ←
    dealt.relation.turn_loop0 { start := 0#usize, «end» := pingo.params.DIM } k
      rotation sums
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp pingo.params.DIM
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  dealt.relation.turn_loop1 { start := 0#usize, «end» := pingo.params.DIM }
    sums1 out

/-- [glaze_helped::dealt::relation::squares]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.squares_loop0.body
  (kappa : Slice dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (full : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done full)
  | some t =>
    let f ← Slice.index_usize kappa t
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) full
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Fp) v t
    let f1 ← Slice.index_usize kappa t
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithNegFp.neg f1
    let v1 := index_mut_back f
    let full1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) full1
    let i ← 256#usize - t
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Fp) v2 i
    let v3 := index_mut_back1 f2
    let full2 := deref_mut_back1 v3
    ok (cont (iter1, full2))

/-- [glaze_helped::dealt::relation::squares]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.squares_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Slice dealt.fp.Fp)
  (full : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, full1) => dealt.relation.squares_loop0.body kappa iter1 full1)
    (iter, full)

/-- [glaze_helped::dealt::relation::squares]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.squares_loop1.body
  (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp)
  (turned : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  (norm : dealt.fp.Ext) (iter : core.ops.range.Range Std.Usize)
  (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Slice.index_usize x i
    let e ← dealt.fp.Ext.scale norm f1
    let e1 ← Slice.index_usize b dealt.relation.rule.SPLIT
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) turned
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp) v
        i
    let e2 ← dealt.fp.Ext.scale e1 f2
    let e3 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e e2
    let c1 ← dealt.fold.Claim.push c f e3
    ok (cont (iter1, c1))

/-- [glaze_helped::dealt::relation::squares]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.squares_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice dealt.fp.Ext)
  (x : Slice dealt.fp.Fp) (c : dealt.fold.Claim)
  (turned : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  (norm : dealt.fp.Ext) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.relation.squares_loop1.body b x turned norm iter1
      c1)
    (iter, c)

/-- [glaze_helped::dealt::relation::squares]: loop body 2:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.squares_loop2.body
  (kappa : Slice dealt.fp.Fp)
  (form : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) (pads : dealt.fp.Ext)
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some t =>
    let f ← Slice.index_usize kappa t
    if t = 0#usize
    then
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) form
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
          v t
      let e ← dealt.fp.Ext.scale pads f1
      let c1 ← dealt.fold.Claim.push c f e
      ok (cont (iter1, c1))
    else
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) form
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
          v t
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) form
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
          v1 t
      let f3 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f1 f2
      let e ← dealt.fp.Ext.scale pads f3
      let c1 ← dealt.fold.Claim.push c f e
      ok (cont (iter1, c1))

/-- [glaze_helped::dealt::relation::squares]: loop 2:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.squares_loop2
  (iter : core.ops.range.Range Std.Usize) (kappa : Slice dealt.fp.Fp)
  (c : dealt.fold.Claim) (form : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  (pads : dealt.fp.Ext) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.relation.squares_loop2.body kappa form pads iter1
      c1)
    (iter, c)

/-- [glaze_helped::dealt::relation::squares]: loop body 4:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.squares_loop3_loop0.body
  (x : Slice dealt.fp.Fp) (signed : dealt.fp.Ext)
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Slice.index_usize x i
    let e ← dealt.fp.Ext.scale signed f1
    let c1 ← dealt.fold.Claim.push c f e
    ok (cont (iter1, c1))

/-- [glaze_helped::dealt::relation::squares]: loop 4:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.squares_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice dealt.fp.Fp)
  (c : dealt.fold.Claim) (signed : dealt.fp.Ext) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.relation.squares_loop3_loop0.body x signed iter1
      c1)
    (iter, c)

/-- [glaze_helped::dealt::relation::squares]: loop body 3:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.squares_loop3.body
  (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some g =>
    let g1 ← if g < dealt.relation.rule.SPLIT
             then ok g
             else g + 1#usize
    let weight ← Slice.index_usize b g1
    let signed ←
      if g = dealt.relation.rule.NORM
      then ok weight
      else
        if g = dealt.relation.rule.PAD_LONG
        then ok weight
        else dealt.fp.Ext.Insts.CoreOpsArithNegExt.neg weight
    let i ← 3#usize * g
    let i1 ← dealt.relation.at.ROOTS + i
    let i2 ← 3#usize * g
    let i3 ← dealt.relation.at.ROOTS + i2
    let i4 ← i3 + 3#usize
    let c1 ←
      dealt.relation.squares_loop3_loop0 { start := i1, «end» := i4 } x c
        signed
    ok (cont (iter1, c1))

/-- [glaze_helped::dealt::relation::squares]: loop 3:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.squares_loop3
  (iter : core.ops.range.Range Std.Usize) (b : Slice dealt.fp.Ext)
  (x : Slice dealt.fp.Fp) (c : dealt.fold.Claim) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.relation.squares_loop3.body b x iter1 c1)
    (iter, c)

/-- [glaze_helped::dealt::relation::squares]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.squares
  (st : dealt.relation.Statement) (b : Slice dealt.fp.Ext)
  (x : Slice dealt.fp.Fp) (kappa : Slice dealt.fp.Fp) (c : dealt.fold.Claim) :
  Result dealt.fold.Claim
  := do
  let four ← dealt.fp.Fp.small 4#u64
  let v ←
    alloc.vec.from_elem dealt.fp.Fp.Insts.CoreCloneClone dealt.fp.Fp.ZERO
      256#usize
  let full ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let f ← Slice.index_usize kappa 0#usize
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) full
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
      v1 0#usize
  let v2 := index_mut_back f
  let full1 := deref_mut_back v2
  let full2 ←
    dealt.relation.squares_loop0
      { start := 1#usize, «end» := pingo.params.KAPPA } kappa full1
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) full2
  let s := alloc.vec.Vec.deref v3
  let k ← dealt.relation.spin s st.c 256#usize
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) k
  let s1 := alloc.vec.Vec.deref v4
  let a ← glaze.ring.adjoint_int st.c
  let form ← dealt.relation.spin s1 a pingo.params.KAPPA
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) k
  let f1 ← Slice.index_usize x dealt.relation.at.PAD
  let v6 ← alloc.vec.Vec.push v5 f1
  let k1 := deref_mut_back1 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) k1
  let s2 := alloc.vec.Vec.deref v7
  let turned ← dealt.relation.turn s2 st.rotation
  let e ← Slice.index_usize b dealt.relation.rule.NORM
  let norm ← dealt.fp.Ext.scale e four
  let c1 ←
    dealt.relation.squares_loop1
      { start := 0#usize, «end» := pingo.params.DIM } b x c turned norm
  let e1 ← Slice.index_usize b dealt.relation.rule.PAD_LONG
  let e2 ← Slice.index_usize b dealt.relation.rule.PAD_SHORT
  let e3 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e1 e2
  let pads ← dealt.fp.Ext.scale e3 four
  let c2 ←
    dealt.relation.squares_loop2
      { start := 0#usize, «end» := pingo.params.KAPPA } kappa c1 form pads
  let f2 ← Slice.index_usize x dealt.relation.at.PAD
  let f3 ← Slice.index_usize x dealt.relation.at.PAD
  let e4 ← dealt.fp.Ext.scale pads f3
  let c3 ← dealt.fold.Claim.push c2 f2 e4
  dealt.relation.squares_loop3 { start := 0#usize, «end» := 9#usize } b x c3

/-- [glaze_helped::dealt::relation::bits]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.bits_loop0.body
  (x : Slice dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (first : dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fp.Fp)
    dealt.fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some l =>
    let i ← dealt.relation.at.SHELL + l
    let i1 ← i - 1#usize
    let f ← Slice.index_usize x i1
    let first1 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub first f
    ok (cont (iter1, first1))

/-- [glaze_helped::dealt::relation::bits]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.bits_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice dealt.fp.Fp)
  (first : dealt.fp.Fp) :
  Result dealt.fp.Fp
  := do
  loop
    (fun (iter1, first1) => dealt.relation.bits_loop0.body x iter1 first1)
    (iter, first)

/-- [glaze_helped::dealt::relation::bits]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.bits_loop1.body
  (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp) (first : dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim)
  (most : zeroize.Zeroizing (Array dealt.fp.Fp 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim ×
    (zeroize.Zeroizing (Array dealt.fp.Fp 3#usize))) (dealt.fold.Claim ×
    (zeroize.Zeroizing (Array dealt.fp.Fp 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, most))
  | some l =>
    let e ←
      if l = 0#usize
      then ok first
      else
        do
        let i ← dealt.relation.at.SHELL + l
        let i1 ← i - 1#usize
        Slice.index_usize x i1
    let i ← dealt.relation.rule.BIT + l
    let e1 ← Slice.index_usize b i
    let c1 ← dealt.relation.bit e1 e c
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most
    let f ← Array.index_usize a 0#usize
    let a1 ← dealt.attempt.LIMITS
    let a2 ← Array.index_usize a1 0#usize
    let i1 ← Array.index_usize a2 l
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 - 1#u64
    let f1 ← dealt.fp.Fp.small i3
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f1 e
    let f3 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let (a3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most
    let a4 ← Array.update a3 0#usize f3
    let most1 := deref_mut_back a4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most1
    let f4 ← Array.index_usize a5 1#usize
    let a6 ← dealt.attempt.LIMITS
    let a7 ← Array.index_usize a6 1#usize
    let i4 ← Array.index_usize a7 l
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← i5 - 1#u64
    let f5 ← dealt.fp.Fp.small i6
    let f6 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f5 e
    let f7 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f4 f6
    let (a8, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most1
    let a9 ← Array.update a8 1#usize f7
    let most2 := deref_mut_back1 a9
    let a10 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most2
    let f8 ← Array.index_usize a10 2#usize
    let i7 ← Array.index_usize pingo.params.ENDS l
    let i8 ← lift (IScalar.hcast .U64 i7)
    let f9 ← dealt.fp.Fp.small i8
    let f10 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f9 e
    let f11 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f8 f10
    let (a11, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most2
    let a12 ← Array.update a11 2#usize f11
    let z := deref_mut_back2 a12
    ok (cont (iter1, c1, z))

/-- [glaze_helped::dealt::relation::bits]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.bits_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice dealt.fp.Ext)
  (x : Slice dealt.fp.Fp) (c : dealt.fold.Claim) (first : dealt.fp.Fp)
  (most : zeroize.Zeroizing (Array dealt.fp.Fp 3#usize)) :
  Result (dealt.fold.Claim × (zeroize.Zeroizing (Array dealt.fp.Fp 3#usize)))
  := do
  loop
    (fun (iter1, c1, most1) => dealt.relation.bits_loop1.body b x first iter1
      c1 most1)
    (iter, c, most)

/-- [glaze_helped::dealt::relation::bits]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.bits
  (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp) (c : dealt.fold.Claim) :
  Result ((zeroize.Zeroizing (Array dealt.fp.Fp 3#usize)) × dealt.fold.Claim)
  := do
  let a := Array.repeat 3#usize dealt.fp.Fp.ZERO
  let most ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) a
  let first ←
    dealt.relation.bits_loop0
      { start := 1#usize, «end» := pingo.params.SHELLS } x dealt.fp.Fp.ONE
  let (c1, most1) ←
    dealt.relation.bits_loop1
      { start := 0#usize, «end» := pingo.params.SHELLS } b x c first most
  let i ← dealt.relation.rule.BIT + pingo.params.SHELLS
  let e ← Slice.index_usize b i
  let f ← Slice.index_usize x dealt.relation.at.WRAP
  let c2 ← dealt.relation.bit e f c1
  let i1 ← dealt.relation.rule.BIT + pingo.params.SHELLS
  let i2 ← i1 + 1#usize
  let e1 ← Slice.index_usize b i2
  let i3 ← dealt.relation.at.WRAP + 1#usize
  let f1 ← Slice.index_usize x i3
  let c3 ← dealt.relation.bit e1 f1 c2
  let i4 ← dealt.relation.rule.BIT + pingo.params.SHELLS
  let i5 ← i4 + 2#usize
  let e2 ← Slice.index_usize b i5
  let f2 ← Slice.index_usize x dealt.relation.at.CARRY
  let c4 ← dealt.relation.bit e2 f2 c3
  ok (most1, c4)

/-- [glaze_helped::dealt::relation::known]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.known_loop.body
  (i : Std.U16) (twins : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (score : dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fp.Fp)
    dealt.fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done score)
  | some l =>
    let i1 ← i >>> l
    let i2 ← lift (i1 &&& 1#u16)
    let beta ←
      if i2 = 1#u16
      then
        do
        let f ← Slice.index_usize twins l
        dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub dealt.fp.Fp.ONE f
      else Slice.index_usize twins l
    let i3 ← 1#u64 <<< l
    let f ← dealt.fp.Fp.small i3
    let f1 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f beta
    let score1 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add score f1
    ok (cont (iter1, score1))

/-- [glaze_helped::dealt::relation::known]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.known_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (twins : Slice dealt.fp.Fp) (score : dealt.fp.Fp) :
  Result dealt.fp.Fp
  := do
  loop
    (fun (iter1, score1) => dealt.relation.known_loop.body i twins iter1
      score1)
    (iter, score)

/-- [glaze_helped::dealt::relation::known]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.known
  (n : dealt.relation.Numbers) (st : dealt.relation.Statement)
  (x : Slice dealt.fp.Fp) (twins : Slice dealt.fp.Fp) :
  Result dealt.fp.Fp
  := do
  let i ← lift (UScalar.hcast .I128 st.sent)
  let i1 ← dealt.relation.LIFT
  let i2 ← lift (IScalar.cast .I128 i1)
  let i3 ← i - i2
  let f ← dealt.fp.Fp.signed i3
  let i4 ← 1#u64 <<< pingo.params.SCORE_BITS
  let f1 ← dealt.fp.Fp.small i4
  let f2 ← Slice.index_usize x dealt.relation.at.CARRY
  let f3 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
  let score ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f3
  let score1 ←
    dealt.relation.known_loop
      { start := 0#usize, «end» := pingo.params.SCORE_BITS } st.chi twins score
  let i5 ← 1#u64 <<< dealt.relation.GAP
  let f4 ← dealt.fp.Fp.small i5
  let f5 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f4 score1
  let i6 ← lift (IScalar.cast .I128 n.half)
  let f6 ← dealt.fp.Fp.signed i6
  dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f5 f6

/-- [glaze_helped::dealt::relation::claim]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.claim_loop.body
  (a : Array Std.U32 2#usize) (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp)
  (four : dealt.fp.Fp) (most : zeroize.Zeroizing (Array dealt.fp.Fp 3#usize))
  (iter : core.ops.range.Range Std.Usize) (c : dealt.fold.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fold.Claim)
    dealt.fold.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some t =>
    let i ← dealt.relation.at.U + t
    let f ← Slice.index_usize x i
    let i1 ← Array.index_usize a t
    let i2 ← lift (UScalar.cast .U64 i1)
    let f1 ← dealt.fp.Fp.small i2
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i3 ← 1#u64 <<< dealt.attempt.LIMB_BITS
    let f3 ← dealt.fp.Fp.small i3
    let i4 ← dealt.relation.at.WRAP + t
    let f4 ← Slice.index_usize x i4
    let f5 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let rank ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f5
    let i5 ← dealt.relation.rule.LIMB + t
    let e ← Slice.index_usize b i5
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most
    let f6 ← Array.index_usize a1 t
    let f7 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f6 rank
    let f8 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul four f7
    let e1 ← dealt.fp.Ext.scale e f8
    let c1 ← dealt.fold.Claim.push c rank e1
    ok (cont (iter1, c1))

/-- [glaze_helped::dealt::relation::claim]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.claim_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 2#usize)
  (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp) (c : dealt.fold.Claim)
  (four : dealt.fp.Fp) (most : zeroize.Zeroizing (Array dealt.fp.Fp 3#usize)) :
  Result dealt.fold.Claim
  := do
  loop
    (fun (iter1, c1) => dealt.relation.claim_loop.body a b x four most iter1
      c1)
    (iter, c)

/-- [glaze_helped::dealt::relation::claim]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.claim
  (n : dealt.relation.Numbers) (st : dealt.relation.Statement)
  (b : Slice dealt.fp.Ext) (x : Slice dealt.fp.Fp) (kappa : Slice dealt.fp.Fp)
  (twins : Slice dealt.fp.Fp) (last : dealt.fp.Ext) :
  Result dealt.fold.Claim
  := do
  let c ← dealt.fold.Claim.new dealt.relation.LEVELS
  let four ← dealt.fp.Fp.small 4#u64
  let radius ← Slice.index_usize x dealt.relation.at.RADIUS
  let pad ← Slice.index_usize x dealt.relation.at.PAD
  let psi ← Slice.index_usize x dealt.relation.at.PRODUCT
  let high ← Slice.index_usize x dealt.relation.at.HIGH
  let c1 ← dealt.relation.squares st b x kappa c
  let (most, c2) ← dealt.relation.bits b x c1
  let c3 ←
    dealt.relation.claim_loop { start := 0#usize, «end» := 2#usize } 
      st.shifts b x c2 four most
  let e ← Slice.index_usize b dealt.relation.rule.DOWN
  let e1 ← Slice.index_usize b dealt.relation.rule.UP
  let e2 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e e1
  let f ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul four psi
  let both ← dealt.fp.Ext.scale e2 f
  let e3 ← Slice.index_usize b dealt.relation.rule.RADIUS
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) most
  let f1 ← Array.index_usize a 2#usize
  let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f1 radius
  let f3 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul four f2
  let e4 ← dealt.fp.Ext.scale e3 f3
  let e5 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e4 both
  let c4 ← dealt.fold.Claim.push c3 radius e5
  let e6 ← Slice.index_usize b dealt.relation.rule.HIGH
  let i ← 1#u64 <<< dealt.attempt.LIMB_BITS
  let i1 ← i - 1#u64
  let f4 ← dealt.fp.Fp.small i1
  let f5 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f4 high
  let f6 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul four f5
  let e7 ← dealt.fp.Ext.scale e6 f6
  let c5 ← dealt.fold.Claim.push c4 high e7
  let c6 ← dealt.fold.Claim.close c5 last
  let i2 ← lift (IScalar.cast .I128 n.b)
  let i3 ← 4#i128 * i2
  let i4 ← lift (IScalar.cast .I128 n.b)
  let b2 ← i3 * i4
  let i5 ← lift (IScalar.cast .I128 n.theta)
  let i6 ← 4#i128 * i5
  let i7 ← i6 + 1#i128
  let theta ← dealt.fp.Fp.signed i7
  let i8 ← 1#u64 <<< dealt.relation.CUT
  let f7 ← dealt.fp.Fp.small i8
  let f8 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f7 psi
  let i9 ← 1#u64 <<< dealt.relation.LOW
  let f9 ← dealt.fp.Fp.small i9
  let f10 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f9 high
  let f11 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f8 f10
  let f12 ← Slice.index_usize x dealt.relation.at.LOW
  let f13 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f11 f12
  let i10 ← dealt.relation.CUT - 1#u32
  let i11 ← 1#u64 <<< i10
  let f14 ← dealt.fp.Fp.small i11
  let parts ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f13 f14
  let f15 ← dealt.relation.known n st x twins
  let known ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul four f15
  let e8 ← Slice.index_usize b dealt.relation.rule.NORM
  let i12 ← pingo.relation.NORM
  let i13 ← 4#i64 * i12
  let i14 ← pingo.relation.NORM
  let i15 ← i13 * i14
  let i16 ← i15 + 1#i64
  let i17 ← lift (IScalar.hcast .U64 i16)
  let f16 ← dealt.fp.Fp.small i17
  let e9 ← dealt.fp.Ext.scale e8 f16
  let e10 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add c6.z e9
  let e11 ← Slice.index_usize b dealt.relation.rule.LIMB
  let i18 ← dealt.relation.rule.LIMB + 1#usize
  let e12 ← Slice.index_usize b i18
  let e13 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e11 e12
  let e14 ← Slice.index_usize b dealt.relation.rule.RADIUS
  let e15 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e13 e14
  let e16 ← Slice.index_usize b dealt.relation.rule.HIGH
  let e17 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e15 e16
  let e18 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e10 e17
  let e19 ← Slice.index_usize b dealt.relation.rule.PAD_LONG
  let i19 ← b2 + 1#i128
  let f17 ← dealt.fp.Fp.signed i19
  let e20 ← dealt.fp.Ext.scale e19 f17
  let e21 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e18 e20
  let e22 ← Slice.index_usize b dealt.relation.rule.PAD_SHORT
  let i20 ← b2 - 1#i128
  let f18 ← dealt.fp.Fp.signed i20
  let f19 ← dealt.fp.Fp.small 8#u64
  let f20 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f19 pad
  let f21 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f18 f20
  let e23 ← dealt.fp.Ext.scale e22 f21
  let e24 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e21 e23
  let e25 ← Slice.index_usize b dealt.relation.rule.SPLIT
  let e26 ← dealt.fp.Ext.scale e25 parts
  let e27 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e24 e26
  let e28 ← Slice.index_usize b dealt.relation.rule.UP
  let f22 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub known theta
  let e29 ← dealt.fp.Ext.scale e28 f22
  let e30 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e27 e29
  let e31 ← Slice.index_usize b dealt.relation.rule.DOWN
  let f23 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add known theta
  let e32 ← dealt.fp.Ext.scale e31 f23
  let e33 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e30 e32
  ok { c6 with z := e33 }

/-- [glaze_helped::dealt::relation::opening]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.opening
  (st : dealt.relation.Statement) (masked : Slice Std.U8) :
  Result mldsa.keccak.Xof
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        112#u8, 105#u8, 110#u8, 103#u8, 111#u8, 47#u8, 100#u8, 101#u8, 97#u8,
        108#u8, 116#u8, 45#u8, 114#u8, 111#u8, 119#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.absorb_string x st.name
  let a ← lift (core.num.U16.to_le_bytes st.sent)
  let s1 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s1
  let a1 ← lift (core.num.U16.to_le_bytes st.chi)
  let s2 ← lift (Array.to_slice a1)
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s2
  mldsa.keccak.Xof.absorb_string x3 masked

/-- [glaze_helped::dealt::relation::weights]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.weights
  (h : Array Std.U8 64#usize) (sums : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec dealt.fp.Ext))
  := do
  let i ← dealt.relation.EQUATIONS
  dealt.relation.rows.weights (Rust.toStr "pingo/dealt-sums") h sums i

/-- [glaze_helped::dealt::relation::lift]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.lift_loop.body
  (v : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Slice.index_usize v i
    let i2 ← lift (IScalar.cast .I128 i1)
    let f ← dealt.fp.Fp.signed i2
    let v2 ← alloc.vec.Vec.push v1 f
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::lift]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.lift_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I64)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, out1) => dealt.relation.lift_loop.body v iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::lift]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.lift
  (v : Slice Std.I64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let i := Slice.len v
  let v1 := alloc.vec.Vec.with_capacity dealt.fp.Fp i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let i1 := Slice.len v
  dealt.relation.lift_loop { start := 0#usize, «end» := i1 } v out

/-- [glaze_helped::dealt::relation::spread]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.spread_loop.body
  (bits : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let i ← bits >>> l
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (i1 &&& 1#u64)
    let f ← dealt.fp.Fp.small i2
    let v1 ← alloc.vec.Vec.push v f
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::relation::spread]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.spread_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U16)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, out1) => dealt.relation.spread_loop.body bits iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::relation::spread]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.spread
  (bits : Std.U16) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp pingo.params.SCORE_BITS
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  dealt.relation.spread_loop
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } bits out

/-- [glaze_helped::dealt::relation::close]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.close
  (c : dealt.fold.Claim) (h : Array Std.U8 64#usize)
  (drawn : dealt.relation.rows.Drawn) (zero : Slice dealt.fp.Fp)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref drawn.masked
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 := alloc.vec.Vec.deref drawn.sums
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Fp) zero
      { start := dealt.relation.ENTRIES }
  let v ← dealt.fold.prove dealt.relation.FOLDING dealt.relation.LEVELS c h s2
  let s3 := alloc.vec.Vec.deref v
  dealt.fold.put s3 out2

/-- [glaze_helped::dealt::relation::prove]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.prove_loop0.body
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) entries
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v1 i
    let f ← dealt.fp.Fp.signed i1
    let v2 ← alloc.vec.Vec.push v f
    let x1 := deref_mut_back v2
    ok (cont (iter1, x1))

/-- [glaze_helped::dealt::relation::prove]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.prove_loop0
  (iter : core.ops.range.Range Std.Usize)
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, x1) => dealt.relation.prove_loop0.body entries iter1 x1)
    (iter, x)

/-- [glaze_helped::dealt::relation::prove]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.prove_loop1.body
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (iter : core.ops.range.Range Std.Usize)
  (short : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done short)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) short
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) entries
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) v1 i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← dealt.relation.centre i
    let i4 ← lift (core.num.I64.wrapping_sub i2 i3)
    let v2 ← alloc.vec.Vec.push v i4
    let short1 := deref_mut_back v2
    ok (cont (iter1, short1))

/-- [glaze_helped::dealt::relation::prove]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.prove_loop1
  (iter : core.ops.range.Range Std.Usize)
  (entries : zeroize.Zeroizing (alloc.vec.Vec Std.I128))
  (short : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, short1) => dealt.relation.prove_loop1.body entries iter1
      short1)
    (iter, short)

/-- [glaze_helped::dealt::relation::prove]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.prove
  (n : dealt.relation.Numbers) (st : dealt.relation.Statement)
  (w : dealt.relation.Witness) (zero : Slice dealt.fp.Fp) (d : glaze.draw.Draw)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    glaze.draw.Draw)
  := do
  let (entries, holds) ← dealt.relation.entries n st w
  if holds
  then
    let v := alloc.vec.Vec.with_capacity dealt.fp.Fp dealt.relation.at.ROWS
    let x ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 := alloc.vec.Vec.with_capacity Std.I64 dealt.relation.at.WRAP
    let short ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v1
    let x1 ←
      dealt.relation.prove_loop0
        { start := 0#usize, «end» := dealt.relation.at.ROWS } entries x
    let short1 ←
      dealt.relation.prove_loop1
        { start := 0#usize, «end» := dealt.relation.at.WRAP } entries short
    let i ← dealt.relation.BODY
    let v2 := alloc.vec.Vec.with_capacity Std.U8 i
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x1
    let s := alloc.vec.Vec.deref v3
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v5 ← dealt.relation.mask s zero v4
    let out1 := deref_mut_back v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let s1 := alloc.vec.Vec.deref v6
    let x2 ← dealt.relation.opening st s1
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) short1
    let s2 := alloc.vec.Vec.deref v7
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Fp) zero
        { start := dealt.relation.at.ROWS }
    let s4 ← dealt.relation.SCALE
    let (r, d1) ← dealt.relation.rows.draw s4 x2 s2 s3 d
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v8 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out1
      let s5 := alloc.vec.Vec.deref v8
      ct.open_slice core.marker.CopyU8 s5
      let s6 := alloc.vec.Vec.deref val.sums
      let (h, b) ← dealt.relation.weights val.h s6
      let s7 := alloc.vec.Vec.deref b
      let v9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x1
      let s8 := alloc.vec.Vec.deref v9
      let s9 ← lift (Array.to_slice w.kappa)
      let z ← dealt.relation.lift s9
      let v10 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) z
      let s10 := alloc.vec.Vec.deref v10
      let z1 ← dealt.relation.spread w.twins
      let v11 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
      let s11 := alloc.vec.Vec.deref v11
      let i1 ← dealt.relation.MASKS
      let i2 ← i1 - 3#usize
      let e ← dealt.fp.Ext.at zero i2
      let c ← dealt.relation.claim n st s7 s8 s10 s11 e
      let (v12, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out1
      let v13 ← dealt.relation.close c h val zero v12
      let out2 := deref_mut_back1 v13
      let v14 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out2
      let s12 := alloc.vec.Vec.deref v14
      let v15 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s12
      ok (core.result.Result.Ok v15, d1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r1, d1)
  else ok (core.result.Result.Err pingo.Abort.Own, d)

/-- [glaze_helped::dealt::relation::read]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.read
  (bytes : Slice Std.U8) :
  Result (core.result.Result dealt.relation.Body pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new bytes
  let (r1, r2) ← dealt.relation.residues r dealt.relation.ENTRIES
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← dealt.relation.SCALE
    let i ← dealt.relation.rows.Scale.len s
    let (r3, r4) ← pingo.wire.Reader.take r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← dealt.relation.elements r4 dealt.relation.FOLD
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r7 ← pingo.wire.Reader.done r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
          let s1 ← dealt.relation.SCALE
          let r8 ← dealt.relation.rows.Scale.read s1 val1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok
              { bytes := v, masked := val, sums := val3, folding := val2 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dealt.relation.Body (core.convert.FromSame pingo.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            dealt.relation.Body (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dealt.relation.Body (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        dealt.relation.Body (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      dealt.relation.Body (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::leaf]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Body.leaf
  (self : dealt.relation.Body) : Result (Slice dealt.fp.Fp) := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
    dealt.fp.Fp) self.masked { «end» := dealt.relation.LEAF }

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::points]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.Body.points_loop0.body
  (self : dealt.relation.Body) (masks : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (dealt.relation.Body × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
        self.masked i
    let f1 ← Slice.index_usize masks i
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let v1 ← alloc.vec.Vec.push v f2
    let x1 := deref_mut_back v1
    ok (cont (iter1, x1))

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::points]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.Body.points_loop0
  (iter : core.ops.range.Range Std.Usize) (self : dealt.relation.Body)
  (masks : Slice dealt.fp.Fp)
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (dealt.relation.Body × (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  loop
    (fun (iter1, x1) => dealt.relation.Body.points_loop0.body self masks iter1
      x1)
    (iter, x)

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::points]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.Body.points_loop1.body
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (short : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done short)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) short
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp)
        v1 i
    let i1 ← dealt.relation.centre i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let f1 ← dealt.fp.Fp.small i2
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let v2 ← alloc.vec.Vec.push v f2
    let short1 := deref_mut_back v2
    ok (cont (iter1, short1))

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::points]: loop 1:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.Body.points_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  (short : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, short1) => dealt.relation.Body.points_loop1.body x iter1
      short1)
    (iter, short)

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::points]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Body.points
  (self : dealt.relation.Body) (st : dealt.relation.Statement)
  (masks : Slice dealt.fp.Fp) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) × (Array Std.U8
    64#usize) × (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)))
  := do
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp dealt.relation.ENTRIES
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := alloc.vec.Vec.with_capacity dealt.fp.Fp dealt.relation.at.WRAP
  let short ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
  let (self1, x1) ←
    dealt.relation.Body.points_loop0
      { start := 0#usize, «end» := dealt.relation.ENTRIES } self masks x
  let short1 ←
    dealt.relation.Body.points_loop1
      { start := 0#usize, «end» := dealt.relation.at.WRAP } x1 short
  let cut ← dealt.fp.BYTES * dealt.relation.at.ROWS
  let «end» ← dealt.fp.BYTES * dealt.relation.ENTRIES
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self1.bytes { «end» := cut }
  let fixed ← dealt.relation.opening st s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      self1.bytes { start := cut, «end» }
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) short1
  let s2 := alloc.vec.Vec.deref v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x1
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      dealt.fp.Fp) v3 { start := dealt.relation.at.ROWS }
  let s4 := alloc.vec.Vec.deref self1.sums
  let (h, gaps) ← dealt.relation.rows.gaps fixed s1 s2 s3 s4
  ok (x1, h, gaps)

/-- [glaze_helped::dealt::relation::{glaze_helped::dealt::relation::Body}::sums]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.Body.impl.sums
  (self : dealt.relation.Body) : Result (Slice Std.U8) := do
  let i ← dealt.fp.BYTES * dealt.relation.ENTRIES
  let i1 ← dealt.fp.BYTES * dealt.relation.ENTRIES
  let s ← dealt.relation.SCALE
  let i2 ← dealt.relation.rows.Scale.len s
  let i3 ← i1 + i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.bytes { start := i, «end» := i3 }

/-- [glaze_helped::dealt::relation::point]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
def _root_.glaze_helped.dealt.relation.point
  (n : dealt.relation.Numbers) (st : dealt.relation.Statement)
  (body : dealt.relation.Body) (masks : Slice dealt.fp.Fp)
  (kappa : Slice dealt.fp.Fp) (twins : Slice dealt.fp.Fp) :
  Result dealt.fp.Ext
  := do
  let (x, h, gaps) ← dealt.relation.Body.points body st masks
  let s ← dealt.relation.Body.impl.sums body
  let (h1, b) ← dealt.relation.weights h s
  let s1 := alloc.vec.Vec.deref b
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) x
  let s2 := alloc.vec.Vec.deref v
  let i ← dealt.relation.MASKS
  let i1 ← i - 3#usize
  let e ← dealt.fp.Ext.at masks i1
  let c ← dealt.relation.claim n st s1 s2 kappa twins e
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      dealt.fp.Ext) b { start := dealt.relation.rule.ROWS }
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) gaps
  let s4 := alloc.vec.Vec.deref v1
  let c1 ← dealt.relation.less c s3 s4
  let s5 := alloc.vec.Vec.deref body.folding
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice dealt.fp.Fp) masks
      { start := dealt.relation.ENTRIES }
  dealt.fold.point dealt.relation.FOLDING dealt.relation.LEVELS c1 h1 s5 s6

/-- [glaze_helped::dealt::relation::small]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.small_loop.body
  (chi : Std.U16) (mask : Slice Std.U8) (twins : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (out : dealt.gf.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    dealt.gf.Big) (dealt.gf.Big × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, weights))
  | some l =>
    let i ← Slice.index_usize mask l
    let i1 ← Slice.index_usize twins l
    let i2 ← lift (i ^^^ i1)
    let i3 ← chi >>> l
    let i4 ← lift (UScalar.cast .U8 i3)
    let i5 ← lift (i4 &&& 1#u8)
    let gap ← lift (i2 ^^^ i5)
    let (b, weights1) ← dealt.gf.Big.draw weights
    let b1 ← dealt.gf.Big.times_small b gap
    let out1 ← dealt.gf.Big.plus out b1
    ok (cont (iter1, weights1, out1))

/-- [glaze_helped::dealt::relation::small]: loop 0:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.small_loop
  (iter : core.ops.range.Range Std.Usize) (chi : Std.U16) (mask : Slice Std.U8)
  (twins : Slice Std.U8) (weights : mldsa.keccak.Stream) (out : dealt.gf.Big) :
  Result (dealt.gf.Big × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, weights1, out1) => dealt.relation.small_loop.body chi mask
      twins iter1 weights1 out1)
    (iter, weights, out)

/-- [glaze_helped::dealt::relation::small]:
    Source: 'glaze/helped/src/dealt/relation.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.small
  (chi : Std.U16) (mask : Slice Std.U8) (twins : Slice Std.U8)
  (weights : mldsa.keccak.Stream) :
  Result (dealt.gf.Big × mldsa.keccak.Stream)
  := do
  dealt.relation.small_loop
    { start := 0#usize, «end» := pingo.params.SCORE_BITS } chi mask twins
    weights dealt.gf.Big.ZERO

end glaze_helped
