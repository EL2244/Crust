-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Audit
import Rust.FrazilRobust.Funs.Batch
import Rust.FrazilRobust.Funs.Commit
import Rust.FrazilRobust.Funs.CoreSrcSliceCmp
import Rust.FrazilRobust.Funs.Draw
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Rebuild
import Rust.FrazilRobust.Funs.Story
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::case::less]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.less (x : audit.Sums) (sent : audit.Sums) : Result audit.Sums := do
  let (v, index_mut_back) ← Array.index_mut_usize x.x 0#usize
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let v1 ← Array.index_usize sent.x 0#usize
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← rebuild.subtract s s1
  let v2 := deref_mut_back s2
  let a := index_mut_back v2
  let (v3, index_mut_back1) ← Array.index_mut_usize a 1#usize
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let v4 ← Array.index_usize sent.x 1#usize
  let s4 := alloc.vec.Vec.deref v4
  let s5 ← rebuild.subtract s3 s4
  let f ← seed_engine.fq.F.minus seed_engine.fq.F.ZERO sent.mu
  let v5 := deref_mut_back1 s5
  let a1 := index_mut_back1 v5
  ok { sent with x := a1, mu := f }

/-- [frazil_robust::case::audit_rows]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.audit_rows
  (sheet : seed_engine.firm.account.sheet.Sheet) (x : audit.Sums) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    seed_engine.firm.account.sheet.Sheet)
  := do
  let v ← Array.index_usize x.x 0#usize
  let s := alloc.vec.Vec.deref v
  let (r, sheet1) ←
    seed_engine.firm.account.sheet.Sheet.plain_in sheet 17#usize 17#usize
      audit.SUMS s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v1 ← Array.index_usize x.x 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let (r1, sheet2) ←
      seed_engine.firm.account.sheet.Sheet.plain_in sheet1 17#usize 17#usize
        audit.SUMS s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ x.mu ] : Array
          seed_engine.fq.F 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (r2, sheet3) ←
        seed_engine.firm.account.sheet.Sheet.plain sheet2
          seed_engine.program.Ring.F 1#usize (seed_engine.store.Data.F ret)
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ x.keys ] : Array
            seed_engine.k.K 1#usize))
        let ret1 := alloc.slice.Slice.into_vec y1
        seed_engine.firm.account.sheet.Sheet.plain sheet3
          seed_engine.program.Ring.K 1#usize (seed_engine.store.Data.K ret1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r3, sheet3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, sheet2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sheet1)

/-- [frazil_robust::case::shadow_rows]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.shadow_rows
  (sheet : seed_engine.firm.account.sheet.Sheet)
  (t : (frazil.profile.Profile × Std.Usize × items.Source))
  (p : ((Array Std.U8 64#usize) × (Slice Std.U8)))
  (p1 : (Std.Usize × (Slice Std.U8))) (sent : audit.Sums) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    seed_engine.firm.account.sheet.Sheet)
  := do
  let (p2, m, source) := t
  let (last, late) := p
  let (attempt, described) := p1
  let r ← rebuild.nonce_told m described
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← commit.At.new p2 source attempt
    let v ← commit.At.keys a
    let i := alloc.vec.Vec.len v
    let keys ←
      alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
        seed_engine.k.K.ZERO i
    let w ← audit.Weights.new p2 last attempt late
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) val
    let s := alloc.vec.Vec.deref v1
    let a1 := Array.repeat 1280#usize 0#u32
    let s1 ← lift (Array.to_slice a1)
    let s2 := alloc.vec.Vec.deref keys
    let x ← audit.Weights.sums w s s1 s2
    let x1 ← case.less x sent
    case.audit_rows sheet x1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sheet)

/-- [frazil_robust::case::beside]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.beside (b : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ b ]))
  seed_engine.hash.digest (Rust.toStr "frazil-robust/beside") s

/-- [frazil_robust::case::head]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.head
  (kind : Std.U8) (source : items.Source) : Result (alloc.vec.Vec Std.U8) := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v ← seed_engine.firm.tally.Birth.encode source.birth
  let s := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s

/-- [frazil_robust::case::AUDIT]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.case.AUDIT : Std.U8 := 3#u8

/-- [frazil_robust::case::sums]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.sums_loop.body
  (sent : Slice audit.Sums) (group : frazil.key.Group) (source : items.Source)
  (last : Array Std.U8 64#usize) (late : Slice Std.U8) (set : Slice Std.Usize)
  (described : Slice Std.U8) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sheet : seed_engine.firm.account.sheet.Sheet)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.firm.account.sheet.Sheet × (core.result.Result Unit
    seed_engine.Abort)) (seed_engine.firm.account.sheet.Sheet ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sheet, result))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let i1 ← Slice.index_usize set i
      let i2 ← batch.DESCRIBED
      let i3 ← i2 * i
      let i4 ← i + 1#usize
      let i5 ← batch.DESCRIBED
      let i6 ← i5 * i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) described
          { start := i3, «end» := i6 }
      let s1 ← Slice.index_usize sent i
      let (result1, sheet1) ←
        case.shadow_rows sheet (group.profile, m, source) (last, late) (i1, s)
          s1
      ok (cont (iter1, sheet1, result1))
    else ok (cont (iter1, sheet, result))

/-- [frazil_robust::case::sums]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.sums_loop
  (iter : core.ops.range.Range Std.Usize) (sent : Slice audit.Sums)
  (group : frazil.key.Group) (source : items.Source)
  (last : Array Std.U8 64#usize) (late : Slice Std.U8) (set : Slice Std.Usize)
  (described : Slice Std.U8) (sheet : seed_engine.firm.account.sheet.Sheet)
  (m : Std.Usize) (result : core.result.Result Unit seed_engine.Abort) :
  Result (seed_engine.firm.account.sheet.Sheet × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, sheet1, result1) => case.sums_loop.body sent group source last
      late set described m iter1 sheet1 result1)
    (iter, sheet, result)

/-- [frazil_robust::case::sums]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.sums
  (t : (frazil.key.Group × seed_engine.keys.Terms × Std.Usize))
  (t1 : (items.Source × (Array Std.U8 64#usize) × (Slice Std.U8)))
  (p : ((Slice Std.Usize) × (Slice Std.U8))) (sent : Slice audit.Sums) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (group, terms, j) := t
  let (source, last, late) := t1
  let (set, described) := p
  let sheet ← seed_engine.firm.account.sheet.Sheet.new terms j none
  let s ← seed_engine.keys.Terms.small terms
  let i := Slice.len sent
  let i1 := Slice.len set
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i2 := Slice.len described
    let i3 := Slice.len set
    let i4 ← batch.DESCRIBED
    let i5 ← i4 * i3
    if i2 != i5
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let i6 := Slice.len late
      if i6 != 32#usize
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i7 := Slice.len set
        let (sheet1, result) ←
          case.sums_loop { start := 0#usize, «end» := i7 } sent group source
            last late set described sheet s.m (core.result.Result.Ok ())
        let cf ← core.result.Result.Insts.CoreOpsTry.branch result
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let case1 ← case.head case.AUDIT source
          let s1 ← lift (Array.to_slice last)
          let case2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case1 s1
          let case3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case2 late
          let a ← case.beside described
          let s2 ← lift (Array.to_slice a)
          let case4 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case3 s2
          let v ← audit.put_set source.order.attempts set
          let s3 := alloc.vec.Vec.deref v
          let case5 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case4 s3
          ok (core.result.Result.Ok (case5, sheet1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
            (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::keys_of]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.keys_of_loop.body
  (group : frazil.key.Group) (source : items.Source) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want)) (alloc.vec.Vec frazil.sources.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize set i
    let a ← commit.At.new group.profile source i1
    let v ← commit.At.keys a
    let s := alloc.vec.Vec.deref v
    let out1 ←
      alloc.vec.Vec.extend_from_slice frazil.sources.Want.Insts.CoreCloneClone
        out s
    ok (cont (iter1, out1))

/-- [frazil_robust::case::keys_of]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.keys_of_loop
  (iter : core.ops.range.Range Std.Usize) (group : frazil.key.Group)
  (source : items.Source) (set : Slice Std.Usize)
  (out : alloc.vec.Vec frazil.sources.Want) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  loop
    (fun (iter1, out1) => case.keys_of_loop.body group source set iter1 out1)
    (iter, out)

/-- [frazil_robust::case::keys_of]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.keys_of
  (group : frazil.key.Group) (source : items.Source) (set : Slice Std.Usize) :
  Result (alloc.vec.Vec frazil.sources.Want)
  := do
  let i := Slice.len set
  case.keys_of_loop { start := 0#usize, «end» := i } group source set
    (alloc.vec.Vec.new frazil.sources.Want)

/-- [frazil_robust::case::KEYS]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.case.KEYS : Std.U8 := 4#u8

/-- [frazil_robust::case::keys]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.keys
  (t : (frazil.key.Group × seed_engine.keys.Terms × Std.Usize))
  (source : items.Source) (set : Slice Std.Usize)
  (sent : Slice seed_engine.k.K) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (group, terms, j) := t
  let sheet ← seed_engine.firm.account.sheet.Sheet.new terms j none
  let i := Slice.len sent
  let v ← case.keys_of group source set
  let i1 := alloc.vec.Vec.len v
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i2 := Slice.len sent
    let v1 ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone sent
    let (r, sheet1) ←
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.K i2 (seed_engine.store.Data.K v1)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let case1 ← case.head case.KEYS source
      let v2 ← audit.put_set source.order.attempts set
      let s := alloc.vec.Vec.deref v2
      let case2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case1 s
      ok (core.result.Result.Ok (case2, sheet1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
        (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::nonces_told]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.nonces_told_loop.body
  (m : Std.Usize) (described : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) × (Option seed_engine.Abort))
    ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) × (Option
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fault))
  | some a =>
    let b := core.option.Option.is_none fault
    if b
    then
      let i ← batch.DESCRIBED
      let i1 ← i * a
      let i2 ← a + 1#usize
      let i3 ← batch.DESCRIBED
      let i4 ← i3 * i2
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) described
          { start := i1, «end» := i4 }
      let r ← rebuild.nonce_told m s
      match r with
      | core.result.Result.Ok x =>
        let out1 ← alloc.vec.Vec.push out x
        ok (cont (iter1, out1, fault))
      | core.result.Result.Err why => ok (cont (iter1, out, some why))
    else ok (cont (iter1, out, fault))

/-- [frazil_robust::case::nonces_told]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.nonces_told_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (described : Slice Std.U8)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) × (Option
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, fault1) => case.nonces_told_loop.body m described iter1
      out1 fault1)
    (iter, out, fault)

/-- [frazil_robust::case::nonces_told]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.nonces_told
  (m : Std.Usize) (described : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U64))) seed_engine.Abort)
  := do
  let (out, fault) ←
    case.nonces_told_loop { start := 0#usize, «end» := count } m described
      (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) none
  match fault with
  | none => ok (core.result.Result.Ok out)
  | some why => ok (core.result.Result.Err why)

/-- [frazil_robust::case::planes]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.planes_loop.body
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (slots : Std.Usize)
  (slot : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k % count
    let i1 ← slots * i
    let a ← i1 + slot
    let c ← k / count
    let i2 ← frazil.profile.BOTH * k
    let i3 ← k + 1#usize
    let i4 ← frazil.profile.BOTH * i3
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i2, «end» := i4 }
    let z ← Slice.index_usize x a
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i5 ← frazil.profile.BOTH * c
    let i6 ← c + 1#usize
    let i7 ← frazil.profile.BOTH * i6
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        v { start := i5, «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [frazil_robust::case::planes]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.planes_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (slots : Std.Usize)
  (slot : Std.Usize) (count : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => case.planes_loop.body x slots slot count iter1 out1)
    (iter, out)

/-- [frazil_robust::case::planes]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.planes
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (p : (Std.Usize × Std.Usize)) (m : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (slots, slot) := p
  let i ← m * frazil.profile.BOTH
  let i1 ← i * count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← m * count
  case.planes_loop { start := 0#usize, «end» := i2 } x slots slot count out

/-- [frazil_robust::case::fill_shadow]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.fill_shadow
  (mirror : seed_engine.firm.mirror.Mirror) (row : batch.Row)
  («at» : (Std.Usize × Std.Usize)) (m : Std.Usize)
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) :
  Result seed_engine.firm.mirror.Mirror
  := do
  let p ← seed_engine.firm.mirror.Mirror.impl.plan mirror
  let i ← seed_engine.program.Plan.count p row.minus
  let count ← i / 256#usize
  let v ← case.planes x «at» m count
  let mirror1 ← seed_engine.firm.mirror.Mirror.give_wide mirror row.x v
  let i1 ← m * 256#usize
  let i2 ← i1 * count
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let mirror2 ← seed_engine.firm.mirror.Mirror.give_wide mirror1 row.minus v1
  let i3 ← m * frazil.profile.BOTH
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  seed_engine.firm.mirror.Mirror.give_wide mirror2 row.key v2

/-- [frazil_robust::case::CHECK]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.case.CHECK : Std.U8 := 5#u8

/-- [frazil_robust::case::check]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.check_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec batch.Row) (m : Std.Usize)
  (x : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize)
  (mirror : seed_engine.firm.mirror.Mirror) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.firm.mirror.Mirror) seed_engine.firm.mirror.Mirror)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mirror)
  | some slot =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Row) v
        slot
    let s := alloc.vec.Vec.deref x
    let mirror1 ← case.fill_shadow mirror r (i, slot) m s
    ok (cont (iter1, mirror1))

/-- [frazil_robust::case::check]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.check_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec batch.Row) (m : Std.Usize)
  (mirror : seed_engine.firm.mirror.Mirror)
  (x : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) :
  Result seed_engine.firm.mirror.Mirror
  := do
  loop
    (fun (iter1, mirror1) => case.check_loop.body i v m x iter1 mirror1)
    (iter, mirror)

/-- [frazil_robust::case::check]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.check
  {S : Type} (seed_enginefirmaccountrecordSentInst :
  seed_engine.firm.account.record.Sent S) (terms : seed_engine.keys.Terms)
  (p : (items.Source × (Array Std.U8 64#usize))) (described : Slice Std.U8)
  (sent : S) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × case.Rows)
    seed_engine.Abort)
  := do
  let (source, digest) := p
  let r ← batch.Opening.new terms source
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← seed_engine.keys.Terms.small terms
    let (opening, plan) := val
    let (i, _) ← seed_engine.firm.lanes.Plan.last_tally plan
    let r1 ← seed_enginefirmaccountrecordSentInst.shadow sent i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (mirror, record) := val1
      let i1 := Slice.len described
      let i2 ← batch.DESCRIBED
      let i3 ← i2 * source.order.attempts
      if i1 != i3
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let r2 ← case.nonces_told s.m described source.order.attempts
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i4 := alloc.vec.Vec.len opening.rows
          let mirror1 ←
            case.check_loop { start := 0#usize, «end» := i4 } source.slots
              opening.rows s.m mirror val2
          let case1 ← case.head case.CHECK source
          let s1 ← lift (Array.to_slice digest)
          let case2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case1 s1
          let a ← case.beside described
          let s2 ← lift (Array.to_slice a)
          let case3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case2 s2
          let v ← seed_engine.firm.account.record.Record.encode record
          let s3 := alloc.vec.Vec.deref v
          let case4 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case3 s3
          ok (core.result.Result.Ok (case4,
            {
              terms,
              mirror := mirror1,
              record,
              rid := source.rid,
              check := opening.check
            }))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × case.Rows) (core.convert.FromSame
            seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × case.Rows) (core.convert.FromSame
        seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × case.Rows) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_robust::case::{frazil_robust::case::Rows}::sheet]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Rows.sheet
  {S : Type} (seed_enginefirmaccountrecordSentInst :
  seed_engine.firm.account.record.Sent S) (self : case.Rows) (j : Std.Usize)
  (keys : Option seed_engine.keys.Keys) (sent : S) :
  Result ((core.result.Result seed_engine.firm.account.sheet.Sheet
    seed_engine.Abort) × case.Rows)
  := do
  let out ← seed_engine.firm.account.sheet.Sheet.new self.terms j keys
  let s ← lift (Array.to_slice (Array.make 1#usize [ self.rid ]))
  let (r, out1, m) ←
    seed_engine.firm.account.sheet.Sheet.check
      seed_enginefirmaccountrecordSentInst out keys self.mirror (s,
      self.record) sent self.check
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1, { self with mirror := m })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        seed_engine.firm.account.sheet.Sheet (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, { self with mirror := m })

/-- [frazil_robust::case::negated]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.negated_loop0.body
  (iter : core.ops.range.Range Std.Usize) (wide : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) wide
        i
    let i2 ← core.num.U64.wrapping_neg i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        wide i
    let wide1 := index_mut_back i2
    ok (cont (iter1, wide1))

/-- [frazil_robust::case::negated]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.negated_loop0
  (iter : core.ops.range.Range Std.Usize) (wide : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, wide1) => case.negated_loop0.body iter1 wide1)
    (iter, wide)

/-- [frazil_robust::case::negated]: loop body 1:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.negated_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (whole : alloc.vec.Vec seed_engine.lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.lam.Lam)) (alloc.vec.Vec seed_engine.lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.lam.Lam) whole i
    let l1 ← seed_engine.lam.Lam.minus seed_engine.lam.Lam.ZERO l 32#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.lam.Lam) whole i
    let whole1 := index_mut_back l1
    ok (cont (iter1, whole1))

/-- [frazil_robust::case::negated]: loop 1:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.negated_loop1
  (iter : core.ops.range.Range Std.Usize)
  (whole : alloc.vec.Vec seed_engine.lam.Lam) :
  Result (alloc.vec.Vec seed_engine.lam.Lam)
  := do
  loop
    (fun (iter1, whole1) => case.negated_loop1.body iter1 whole1)
    (iter, whole)

/-- [frazil_robust::case::negated]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.negated
  (claim : seed_engine.store.Data) : Result seed_engine.store.Data := do
  let s ← seed_engine.store.Data.wide claim
  let wide ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let s1 ← seed_engine.store.Data.l claim
  let whole ←
    alloc.slice.Slice.to_vec seed_engine.lam.Lam.Insts.CoreCloneClone s1
  let i := alloc.vec.Vec.len wide
  let wide1 ← case.negated_loop0 { start := 0#usize, «end» := i } wide
  let i1 := alloc.vec.Vec.len whole
  let whole1 ← case.negated_loop1 { start := 0#usize, «end» := i1 } whole
  let b ← alloc.vec.Vec.is_empty Global whole1
  if b
  then ok (seed_engine.store.Data.Wide wide1)
  else ok (seed_engine.store.Data.L whole1)

/-- [frazil_robust::case::origin]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.origin
  (plan : seed_engine.program.Plan) (row : seed_engine.firm.dispute.Basic) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match row with
  | seed_engine.firm.dispute.Basic.Join => ok (alloc.vec.Vec.new Std.U8)
  | seed_engine.firm.dispute.Basic.Word _ => ok (alloc.vec.Vec.new Std.U8)
  | seed_engine.firm.dispute.Basic.Lane w _ =>
    seed_engine.firm.lanes.Plan.origin plan w
  | seed_engine.firm.dispute.Basic.Carried _ _ => ok (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::case::lowered]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.lowered
  (sheet : seed_engine.firm.account.sheet.Sheet)
  (plan : seed_engine.program.Plan) (n : Std.Usize)
  (x : seed_engine.store.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    seed_engine.firm.account.sheet.Sheet)
  := do
  let (_, rings) ← seed_engine.firm.lanes.Plan.last_tally plan
  let s := alloc.vec.Vec.deref rings
  let o ← core.slice.Slice.last s
  match o with
  | none =>
    seed_engine.firm.account.sheet.Sheet.plain sheet
      (seed_engine.program.Ring.Z n) 1#usize x
  | some r =>
    match r with
    | seed_engine.program.Ring.Bit =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.Residue =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.K =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.F =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.Z _ =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.L bits =>
      let i ← seed_engine.program.Plan.held plan n
      let s1 ← seed_engine.store.Data.wide x
      seed_engine.firm.account.sheet.Sheet.plain_in sheet i bits 1#usize s1
    | seed_engine.program.Ring.P =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.Six =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.Short =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.P26 =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.Large =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x
    | seed_engine.program.Ring.Large6 =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        (seed_engine.program.Ring.Z n) 1#usize x

/-- [frazil_robust::case::value_row]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.value_row
  (sheet : seed_engine.firm.account.sheet.Sheet)
  (plan : seed_engine.program.Plan) (ring : seed_engine.program.Ring)
  (x : Option seed_engine.store.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    seed_engine.firm.account.sheet.Sheet)
  := do
  match x with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, sheet)
  | some x1 =>
    match ring with
    | seed_engine.program.Ring.Bit =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.Bit 1#usize x1
    | seed_engine.program.Ring.Residue =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.Residue 1#usize x1
    | seed_engine.program.Ring.K =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.K 1#usize x1
    | seed_engine.program.Ring.F =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.F 1#usize x1
    | seed_engine.program.Ring.Z n => case.lowered sheet plan n x1
    | seed_engine.program.Ring.L _ =>
      seed_engine.firm.account.sheet.Sheet.plain sheet ring 1#usize x1
    | seed_engine.program.Ring.P =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.P 1#usize x1
    | seed_engine.program.Ring.Six =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.Six 1#usize x1
    | seed_engine.program.Ring.Short =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.Short 1#usize x1
    | seed_engine.program.Ring.P26 =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.P26 1#usize x1
    | seed_engine.program.Ring.Large =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.Large 1#usize x1
    | seed_engine.program.Ring.Large6 =>
      seed_engine.firm.account.sheet.Sheet.plain sheet
        seed_engine.program.Ring.Large6 1#usize x1

/-- [frazil_robust::case::basic_row]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.basic_row
  (sheet : seed_engine.firm.account.sheet.Sheet)
  (keys : Option seed_engine.keys.Keys)
  (t : (items.Source × seed_engine.program.Plan × (Array Std.U8 64#usize)))
  (row : seed_engine.firm.dispute.Basic) (x : Option seed_engine.store.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    seed_engine.firm.account.sheet.Sheet)
  := do
  let (source, plan, last) := t
  let p ← seed_engine.firm.lanes.Plan.last_tally plan
  let all ← items.Source.preparers source
  let (round, rings) := p
  match row with
  | seed_engine.firm.dispute.Basic.Join =>
    let s ←
      lift (Array.to_slice (Array.make 1#usize [ seed_engine.program.Ring.K ]))
    seed_engine.firm.account.sheet.Sheet.word sheet keys (source.rid, 0#usize,
      source.rid) (all, s, seed_engine.program.Ring.K) x
  | seed_engine.firm.dispute.Basic.Word ring =>
    let s := alloc.vec.Vec.deref rings
    seed_engine.firm.account.sheet.Sheet.word sheet keys (source.rid, round,
      last) (all, s, ring) x
  | seed_engine.firm.dispute.Basic.Lane w lane =>
    let i ← seed_engine.firm.lanes.Wire.number w
    let o ← seed_engine.firm.lanes.Plan.basic plan i lane
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order, sheet)
    | some found => let (_, r, _) := found
                    case.value_row sheet plan r x
  | seed_engine.firm.dispute.Basic.Carried ring _ =>
    case.value_row sheet plan ring x

/-- [frazil_robust::case::ask]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.ask
  (row : seed_engine.firm.dispute.Basic) : Result (alloc.vec.Vec Std.U8) := do
  let (kind, a, b) ←
    match row with
    | seed_engine.firm.dispute.Basic.Join => ok (0#u8, 0#usize, 0#usize)
    | seed_engine.firm.dispute.Basic.Word ring =>
      do
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          seed_engine.program.Ring.Insts.CoreCmpPartialEqRing ring
          seed_engine.program.Ring.K
      let i ← lift (UScalar.cast_fromBool .Usize b1)
      ok (1#u8, i, 0#usize)
    | seed_engine.firm.dispute.Basic.Lane w lane =>
      do
      let i ← seed_engine.firm.lanes.Wire.number w
      ok (2#u8, i, lane)
    | seed_engine.firm.dispute.Basic.Carried _ number =>
      ok (3#u8, number, 0#usize)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← lift (UScalar.cast .U32 a)
  let a1 ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a1)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let i1 ← lift (UScalar.cast .U32 b)
  let a2 ← lift (core.num.U32.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a2)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1

/-- [frazil_robust::case::BASIC]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.case.BASIC : Std.U8 := 6#u8

/-- [frazil_robust::case::basic]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.basic
  (p : (seed_engine.keys.Terms × Std.Usize))
  (t : (items.Source × seed_engine.program.Plan × (Array Std.U8 64#usize)))
  (row : seed_engine.firm.dispute.Basic) (claim : seed_engine.store.Data) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (terms, j) := p
  let (source, plan, last) := t
  let sheet ← seed_engine.firm.account.sheet.Sheet.new terms j none
  let word : Bool ←
    match row with
    | seed_engine.firm.dispute.Basic.Join => ok false
    | seed_engine.firm.dispute.Basic.Word _ => ok true
    | seed_engine.firm.dispute.Basic.Lane _ _ => ok false
    | seed_engine.firm.dispute.Basic.Carried _ _ => ok false
  if word
  then
    let (r, sheet1) ← case.basic_row sheet none t row (some claim)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let case1 ← case.head case.BASIC source
      let v ← case.ask row
      let s := alloc.vec.Vec.deref v
      let case2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case1 s
      let s1 ← lift (Array.to_slice last)
      let case3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case2 s1
      let v1 ← case.origin plan row
      let s2 := alloc.vec.Vec.deref v1
      let case4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case3 s2
      ok (core.result.Result.Ok (case4, sheet1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
        (core.convert.FromSame seed_engine.Abort) residual
  else
    let b : Bool ←
      match claim with
      | seed_engine.store.Data.None => ok false
      | seed_engine.store.Data.Words _ => ok false
      | seed_engine.store.Data.Residues _ => ok false
      | seed_engine.store.Data.K _ => ok false
      | seed_engine.store.Data.F _ => ok false
      | seed_engine.store.Data.Wide _ => ok true
      | seed_engine.store.Data.L _ => ok true
      | seed_engine.store.Data.Six _ => ok false
      | seed_engine.store.Data.P _ => ok false
      | seed_engine.store.Data.Large _ => ok false
    if b
    then
      let d ← case.negated claim
      let (r, sheet1) ← case.basic_row sheet none t row (some d)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let case1 ← case.head case.BASIC source
        let v ← case.ask row
        let s := alloc.vec.Vec.deref v
        let case2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case1 s
        let v1 ← case.origin plan row
        let s1 := alloc.vec.Vec.deref v1
        let case3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case2 s1
        ok (core.result.Result.Ok (case3, sheet1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
          (core.convert.FromSame seed_engine.Abort) residual
    else
      let (r, sheet1) ← case.basic_row sheet none t row (some claim)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let case1 ← case.head case.BASIC source
        let v ← case.ask row
        let s := alloc.vec.Vec.deref v
        let case2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case1 s
        let v1 ← case.origin plan row
        let s1 := alloc.vec.Vec.deref v1
        let case3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 case2 s1
        ok (core.result.Result.Ok (case3, sheet1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
          (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::last]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.last
  (plan : seed_engine.program.Plan) (views : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let (round, _) ← seed_engine.firm.lanes.Plan.last_tally plan
  let i := Slice.len views
  if i >= round
  then let i1 ← round - 1#usize
       Slice.index_usize views i1
  else ok (Array.repeat 64#usize 0#u8)

/-- [frazil_robust::case::lane]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.lane
  (plan : seed_engine.program.Plan) (number : Std.Usize) (lane : Std.Usize) :
  Result (core.result.Result seed_engine.firm.dispute.Basic seed_engine.Abort)
  := do
  let o ← seed_engine.firm.lanes.Plan.basic plan number lane
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some t =>
    let (w, _, o1) := t
    match o1 with
    | none =>
      ok (core.result.Result.Ok (seed_engine.firm.dispute.Basic.Lane w lane))
    | some _ => ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::case::row]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.row
  (source : items.Source) (plan : seed_engine.program.Plan)
  (bytes : Slice Std.U8) (r : letter.Reader) :
  Result ((core.result.Result seed_engine.firm.dispute.Basic seed_engine.Abort)
    × letter.Reader)
  := do
  let (r1, r2) ← letter.Reader.number r bytes 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← letter.Reader.number r2 bytes 4#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← letter.Reader.number r4 bytes 4#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (_, rings) ← seed_engine.firm.lanes.Plan.last_tally plan
        if val = 0#usize
        then
          let i ← val1 + val2
          if i = 0#usize
          then
            ok (core.result.Result.Ok seed_engine.firm.dispute.Basic.Join, r6)
          else
            if val = 1#usize
            then
              let i1 := alloc.vec.Vec.len rings
              if val1 < i1
              then
                if val2 = 0#usize
                then
                  let r7 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      seed_engine.program.Ring) rings val1
                  ok (core.result.Result.Ok
                    (seed_engine.firm.dispute.Basic.Word r7), r6)
                else
                  if val = 2#usize
                  then let r7 ← case.lane plan val1 val2
                       ok (r7, r6)
                  else
                    if val = 3#usize
                    then
                      if val1 < source.order.kits
                      then
                        if val2 = 0#usize
                        then
                          ok (core.result.Result.Ok
                            (seed_engine.firm.dispute.Basic.Carried
                            (seed_engine.program.Ring.Z frazil.profile.CIRCLE)
                            val1), r6)
                        else
                          ok (core.result.Result.Err seed_engine.Abort.Order,
                            r6)
                      else
                        ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                    else
                      ok (core.result.Result.Err seed_engine.Abort.Order, r6)
              else
                if val = 2#usize
                then let r7 ← case.lane plan val1 val2
                     ok (r7, r6)
                else
                  if val = 3#usize
                  then
                    if val1 < source.order.kits
                    then
                      if val2 = 0#usize
                      then
                        ok (core.result.Result.Ok
                          (seed_engine.firm.dispute.Basic.Carried
                          (seed_engine.program.Ring.Z frazil.profile.CIRCLE)
                          val1), r6)
                      else
                        ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                    else
                      ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                  else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
            else
              if val = 2#usize
              then let r7 ← case.lane plan val1 val2
                   ok (r7, r6)
              else
                if val = 3#usize
                then
                  if val1 < source.order.kits
                  then
                    if val2 = 0#usize
                    then
                      ok (core.result.Result.Ok
                        (seed_engine.firm.dispute.Basic.Carried
                        (seed_engine.program.Ring.Z frazil.profile.CIRCLE)
                        val1), r6)
                    else
                      ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                  else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
        else
          if val = 1#usize
          then
            let i := alloc.vec.Vec.len rings
            if val1 < i
            then
              if val2 = 0#usize
              then
                let r7 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    seed_engine.program.Ring) rings val1
                ok (core.result.Result.Ok (seed_engine.firm.dispute.Basic.Word
                  r7), r6)
              else
                if val = 2#usize
                then let r7 ← case.lane plan val1 val2
                     ok (r7, r6)
                else
                  if val = 3#usize
                  then
                    if val1 < source.order.kits
                    then
                      if val2 = 0#usize
                      then
                        ok (core.result.Result.Ok
                          (seed_engine.firm.dispute.Basic.Carried
                          (seed_engine.program.Ring.Z frazil.profile.CIRCLE)
                          val1), r6)
                      else
                        ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                    else
                      ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                  else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
            else
              if val = 2#usize
              then let r7 ← case.lane plan val1 val2
                   ok (r7, r6)
              else
                if val = 3#usize
                then
                  if val1 < source.order.kits
                  then
                    if val2 = 0#usize
                    then
                      ok (core.result.Result.Ok
                        (seed_engine.firm.dispute.Basic.Carried
                        (seed_engine.program.Ring.Z frazil.profile.CIRCLE)
                        val1), r6)
                    else
                      ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                  else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
          else
            if val = 2#usize
            then let r7 ← case.lane plan val1 val2
                 ok (r7, r6)
            else
              if val = 3#usize
              then
                if val1 < source.order.kits
                then
                  if val2 = 0#usize
                  then
                    ok (core.result.Result.Ok
                      (seed_engine.firm.dispute.Basic.Carried
                      (seed_engine.program.Ring.Z frazil.profile.CIRCLE) val1),
                      r6)
                  else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
                else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
              else ok (core.result.Result.Err seed_engine.Abort.Order, r6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            seed_engine.firm.dispute.Basic (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r7, r6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          seed_engine.firm.dispute.Basic (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r5, r4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        seed_engine.firm.dispute.Basic (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r3, r2)

/-- [frazil_robust::case::below]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.below_loop.body
  (provers : Slice Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize provers i
    ok (cont (iter1, out && (i1 < n)))

/-- [frazil_robust::case::below]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.below_loop
  (iter : core.ops.range.Range Std.Usize) (provers : Slice Std.Usize)
  (n : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => case.below_loop.body provers n iter1 out1)
    (iter, out)

/-- [frazil_robust::case::below]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.below (provers : Slice Std.Usize) (n : Std.Usize) : Result Bool := do
  let i := Slice.len provers
  case.below_loop { start := 0#usize, «end» := i } provers n true

/-- [frazil_robust::case::basic_all]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.basic_all_loop.body
  (keys : seed_engine.keys.Keys) (row : seed_engine.firm.dispute.Basic)
  (x : Option seed_engine.store.Data) (source : items.Source)
  (plan : seed_engine.program.Plan) (last : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.firm.account.sheet.Sheet) × (core.result.Result Unit
    seed_engine.Abort)) ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, sheets))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (s, index_mut_back) ← Slice.index_mut_usize sheets i
      let o1 ← core.option.Option.as_ref x
      let (result1, s1) ←
        case.basic_row s (some keys) (source, plan, last) row o1
      let s2 := index_mut_back s1
      ok (cont (iter1, s2, result1))
    else ok (cont (iter1, sheets, result))

/-- [frazil_robust::case::basic_all]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.basic_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (keys : seed_engine.keys.Keys) (row : seed_engine.firm.dispute.Basic)
  (x : Option seed_engine.store.Data) (source : items.Source)
  (plan : seed_engine.program.Plan) (last : Array Std.U8 64#usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet))
  := do
  loop
    (fun (iter1, sheets1, result1) => case.basic_all_loop.body keys row x
      source plan last iter1 sheets1 result1)
    (iter, sheets, result)

/-- [frazil_robust::case::basic_all]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.basic_all
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (keys : seed_engine.keys.Keys)
  (t : (items.Source × seed_engine.program.Plan × (Array Std.U8 64#usize)))
  (row : seed_engine.firm.dispute.Basic) (x : Option seed_engine.store.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet))
  := do
  let (source, plan, last) := t
  let i := Slice.len sheets
  case.basic_all_loop { start := 0#usize, «end» := i } sheets keys row x source
    plan last (core.result.Result.Ok ())

/-- [frazil_robust::case::carried]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.carried_loop.body
  (drawn : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize)
        drawn
    let ok1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.OfKit) v
        0#usize
    let i ← Array.index_usize ok1.scaled c
    let i1 ← lift (UScalar.cast .U64 i)
    let planes1 ← alloc.vec.Vec.push planes i1
    ok (cont (iter1, planes1))

/-- [frazil_robust::case::carried]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.carried_loop
  (iter : core.ops.range.Range Std.Usize)
  (drawn : zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))
  (planes : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, planes1) => case.carried_loop.body drawn iter1 planes1)
    (iter, planes)

/-- [frazil_robust::case::carried]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.carried
  (keys : seed_engine.keys.Keys) (p : frazil.profile.Profile)
  (source : items.Source) (kit : Std.Usize) :
  Result seed_engine.store.Data
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ kit ]))
  let (_, drawn) ← draw.items keys p (source.rid, source.slots) s s1
  let planes := alloc.vec.Vec.with_capacity Std.U64 8#usize
  let s2 ← seed_engine.keys.Terms.small keys.terms
  let planes1 ←
    case.carried_loop { start := 0#usize, «end» := s2.m } drawn planes
  ok (seed_engine.store.Data.Wide planes1)

/-- [frazil_robust::case::part]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.part
  (keys : seed_engine.keys.Keys)
  (t : (frazil.profile.Profile × items.Source × seed_engine.program.Plan))
  (row : seed_engine.firm.dispute.Basic) :
  Result (core.result.Result (Option seed_engine.store.Data) seed_engine.Abort)
  := do
  let (p, source, plan) := t
  match row with
  | seed_engine.firm.dispute.Basic.Join => ok (core.result.Result.Ok none)
  | seed_engine.firm.dispute.Basic.Word _ => ok (core.result.Result.Ok none)
  | seed_engine.firm.dispute.Basic.Lane w lane =>
    let p1 ← seed_engine.program.Plan.Insts.CoreCloneClone.clone plan
    let m ← seed_engine.firm.mirror.Mirror.holder p1
    let s ← lift (Array.to_slice (Array.make 1#usize [ source.rid ]))
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ (w, lane, 1#usize) ]))
    let o ← seed_engine.firm.mirror.Mirror.runs m keys s s1
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some drawn =>
      let (d, _) ← alloc.vec.Vec.remove Global drawn 0#usize
      ok (core.result.Result.Ok (some d))
  | seed_engine.firm.dispute.Basic.Carried _ kit =>
    let d ← case.carried keys p source kit
    ok (core.result.Result.Ok (some d))

/-- [frazil_robust::case::same_origin]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.same_origin
  (plan : seed_engine.program.Plan) (row : seed_engine.firm.dispute.Basic)
  (b : Slice Std.U8) (r : letter.Reader) :
  Result ((core.result.Result Unit seed_engine.Abort) × letter.Reader)
  := do
  let own ← case.origin plan row
  let i := alloc.vec.Vec.len own
  let (r1, r2) ← letter.Reader.take r b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b1 ← alloc.vec.Vec.is_empty Global own
    let (r3, none1) ←
      if b1
      then
        do
        let b2 : Bool ←
          match row with
          | seed_engine.firm.dispute.Basic.Join => ok false
          | seed_engine.firm.dispute.Basic.Word _ => ok false
          | seed_engine.firm.dispute.Basic.Lane _ _ => ok true
          | seed_engine.firm.dispute.Basic.Carried _ _ => ok false
        ok (r2, b2)
      else ok (r2, false)
    if none1
    then ok (core.result.Result.Err seed_engine.Abort.Order, r3)
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          own ()
      let b2 ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) val s
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order, r3)
      else ok (core.result.Result.Ok (), r3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r3, r2)

/-- [frazil_robust::case::blank]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.blank_loop.body
  (keys : seed_engine.keys.Keys) (provers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet)) (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize provers i
    let s ← seed_engine.firm.account.sheet.Sheet.new keys.terms i1 (some keys)
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [frazil_robust::case::blank]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.blank_loop
  (iter : core.ops.range.Range Std.Usize) (keys : seed_engine.keys.Keys)
  (provers : Slice Std.Usize)
  (out : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet) :
  Result (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  := do
  loop
    (fun (iter1, out1) => case.blank_loop.body keys provers iter1 out1)
    (iter, out)

/-- [frazil_robust::case::blank]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.blank
  (keys : seed_engine.keys.Keys) (provers : Slice Std.Usize) :
  Result (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  := do
  let i := Slice.len provers
  let out := alloc.vec.Vec.with_capacity seed_engine.firm.account.sheet.Sheet i
  let i1 := Slice.len provers
  case.blank_loop { start := 0#usize, «end» := i1 } keys provers out

/-- [frazil_robust::case::within]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.within_loop.body
  (set : Std.U32) (provers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize provers i
    let i2 ← set >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    ok (cont (iter1, out && (i3 = 1#u32)))

/-- [frazil_robust::case::within]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.within_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32)
  (provers : Slice Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => case.within_loop.body set provers iter1 out1)
    (iter, out)

/-- [frazil_robust::case::within]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.within (set : Std.U32) (provers : Slice Std.Usize) : Result Bool := do
  let i := Slice.len provers
  case.within_loop { start := 0#usize, «end» := i } set provers true

/-- [frazil_robust::case::source]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.source
  (group : frazil.key.Group) (b : Slice Std.U8) (r : letter.Reader)
  (provers : Slice Std.Usize) :
  Result ((core.result.Result items.Source seed_engine.Abort) × letter.Reader)
  := do
  let i ← items.Source.BYTES
  let (r1, r2) ← letter.Reader.take r b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← seed_engine.firm.tally.Birth.decode group.kid group.setup val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ← items.Source.new group val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i1 ← items.Source.preparers val2
        let b1 ← case.within i1 provers
        if b1
        then ok (core.result.Result.Ok val2, r2)
        else ok (core.result.Result.Err seed_engine.Abort.Order, r2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            items.Source (core.convert.FromSame seed_engine.Abort) residual
        ok (r5, r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          items.Source (core.convert.FromSame seed_engine.Abort) residual
      ok (r4, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        items.Source (core.convert.FromSame seed_engine.Abort) residual
    ok (r3, r2)

/-- [frazil_robust::case::dead]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.dead
  (p : (frazil.key.Share × seed_engine.keys.Keys)) (b : Slice Std.U8)
  (provers : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (share, keys) := p
  let g ← frazil.key.Share.impl.group share
  let g1 ← frazil.key.Share.impl.group share
  let (r, r1) ← case.source g1 b 0#usize provers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r2 ← batch.Layout.new g.profile keys.terms val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (_, plan) := val1
      let (r3, r4) ← case.row val plan b r1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let b1 : Bool ←
          match val2 with
          | seed_engine.firm.dispute.Basic.Join => ok false
          | seed_engine.firm.dispute.Basic.Word _ => ok true
          | seed_engine.firm.dispute.Basic.Lane _ _ => ok false
          | seed_engine.firm.dispute.Basic.Carried _ _ => ok false
        if b1
        then
          let (r5, r6) ← letter.Reader.digest r4 b
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r7, r8) ← case.same_origin plan val2 b r6
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r9 ← letter.Reader.end r8 b
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let r10 ← case.part keys (g.profile, val, plan) val2
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let out ← case.blank keys provers
                  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
                  let (r11, s1) ←
                    case.basic_all s keys (val, plan, val3) val2 val4
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r11
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let out1 := deref_mut_back s1
                    ok (core.result.Result.Ok out1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                      (core.convert.FromSame seed_engine.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                    (core.convert.FromSame seed_engine.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                  (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
              (core.convert.FromSame seed_engine.Abort) residual
        else
          let last := Array.repeat 64#usize 0#u8
          let (r5, r6) ← case.same_origin plan val2 b r4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r7 ← letter.Reader.end r6 b
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r8 ← case.part keys (g.profile, val, plan) val2
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let out ← case.blank keys provers
                let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
                let (r9, s1) ←
                  case.basic_all s keys (val, plan, last) val2 val3
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let out1 := deref_mut_back s1
                  ok (core.result.Result.Ok out1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                    (core.convert.FromSame seed_engine.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                  (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
              (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
          (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::set_of]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.set_of_loop.body
  (provers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (set : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let i1 ← Slice.index_usize provers i
    let i2 ← 1#u32 <<< i1
    let set1 ← lift (set ||| i2)
    ok (cont (iter1, set1))

/-- [frazil_robust::case::set_of]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.set_of_loop
  (iter : core.ops.range.Range Std.Usize) (provers : Slice Std.Usize)
  (set : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, set1) => case.set_of_loop.body provers iter1 set1)
    (iter, set)

/-- [frazil_robust::case::set_of]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.set_of (provers : Slice Std.Usize) : Result Std.U32 := do
  let i := Slice.len provers
  case.set_of_loop { start := 0#usize, «end» := i } provers 0#u32

/-- [frazil_robust::case::negate]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.negate_loop.body
  (r : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize r i
    let i2 ← core.num.U64.wrapping_neg i1
    let s ← Slice.update out i i2
    ok (cont (iter1, s))

/-- [frazil_robust::case::negate]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.negate_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (r : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => case.negate_loop.body r iter1 out1)
    (iter, out)

/-- [frazil_robust::case::negate]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.negate
  (out : Slice Std.U64) (r : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len out
  case.negate_loop { start := 0#usize, «end» := i } out r

/-- [frazil_robust::case::minus]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.minus_loop.body
  (drawn : Slice draw.OfAttempt) (slots : Std.Usize) (slot : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k % count
    let i1 ← slots * i
    let a ← i1 + slot
    let c ← k / count
    let i2 ← 256#usize * k
    let i3 ← k + 1#usize
    let i4 ← 256#usize * i3
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i2, «end» := i4 }
    let oa ← Slice.index_usize drawn a
    let i5 ← 256#usize * c
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) oa.r { start := i5 }
    let s2 ← case.negate s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [frazil_robust::case::minus]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.minus_loop
  (iter : core.ops.range.Range Std.Usize) (drawn : Slice draw.OfAttempt)
  (slots : Std.Usize) (slot : Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => case.minus_loop.body drawn slots slot count iter1
      out1)
    (iter, out)

/-- [frazil_robust::case::minus]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.minus
  (drawn : Slice draw.OfAttempt) (p : (Std.Usize × Std.Usize)) (m : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (slots, slot) := p
  let i ← m * 256#usize
  let i1 ← i * count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← m * count
  case.minus_loop { start := 0#usize, «end» := i2 } drawn slots slot count out

/-- [frazil_robust::case::fill_holder]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.fill_holder
  (mirror : seed_engine.firm.mirror.Mirror)
  (t : (batch.Row × (Std.Usize × Std.Usize) × Std.Usize))
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (p : ((Slice draw.OfAttempt) × (Slice Std.U64))) :
  Result seed_engine.firm.mirror.Mirror
  := do
  let (drawn, key) := p
  let (row, «at», m) := t
  let p1 ← seed_engine.firm.mirror.Mirror.impl.plan mirror
  let i ← seed_engine.program.Plan.count p1 row.minus
  let count ← i / 256#usize
  let p2 ← seed_engine.firm.mirror.Mirror.impl.plan mirror
  let held ← seed_engine.program.Plan.held p2 17#usize
  let nonces ← case.planes x «at» m count
  let masks ← case.minus drawn «at» m count
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut nonces)
  let s1 ← seed_engine.lifts.cut s held
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut masks)
  let s3 ← seed_engine.lifts.cut s2 held
  let nonces1 := deref_mut_back s1
  let mirror1 ← seed_engine.firm.mirror.Mirror.give_wide mirror row.x nonces1
  let masks1 := deref_mut_back1 s3
  let mirror2 ←
    seed_engine.firm.mirror.Mirror.give_wide mirror1 row.minus masks1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 key
  seed_engine.firm.mirror.Mirror.give_wide mirror2 row.key v

/-- [frazil_robust::case::told]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.told
  (source : items.Source) (these : Slice Std.Usize) (more : Slice Std.U8)
  (memory : Option ahead.Ahead) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match memory with
  | none => alloc.slice.Slice.to_vec core.clone.CloneU8 more
  | some ahead1 =>
    let b ← core.slice.Slice.is_empty more
    if b
    then
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          ahead1.source.rid source.rid
      if b1
      then ahead.Ahead.described ahead1 these
      else alloc.slice.Slice.to_vec core.clone.CloneU8 more
    else alloc.slice.Slice.to_vec core.clone.CloneU8 more

/-- [frazil_robust::case::checked]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.checked_loop.body
  (share : frazil.key.Share) (i : Std.Usize) (v : alloc.vec.Vec batch.Row)
  (m : Std.Usize)
  (x : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (drawn : alloc.vec.Vec draw.OfAttempt)
  (iter : core.ops.range.Range Std.Usize)
  (mirror : seed_engine.firm.mirror.Mirror) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.firm.mirror.Mirror) seed_engine.firm.mirror.Mirror)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mirror)
  | some slot =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Row) v
        slot
    let s := alloc.vec.Vec.deref x
    let s1 := alloc.vec.Vec.deref drawn
    let (_, s2, _) ← frazil.key.Share.points share
    let v1 ← Slice.index_usize s2 slot
    let s3 := alloc.vec.Vec.deref v1
    let mirror1 ← case.fill_holder mirror (r, (i, slot), m) s (s1, s3)
    ok (cont (iter1, mirror1))

/-- [frazil_robust::case::checked]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.checked_loop
  (iter : core.ops.range.Range Std.Usize) (share : frazil.key.Share)
  (i : Std.Usize) (v : alloc.vec.Vec batch.Row) (m : Std.Usize)
  (x : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (mirror : seed_engine.firm.mirror.Mirror)
  (drawn : alloc.vec.Vec draw.OfAttempt) :
  Result seed_engine.firm.mirror.Mirror
  := do
  loop
    (fun (iter1, mirror1) => case.checked_loop.body share i v m x drawn iter1
      mirror1)
    (iter, mirror)

/-- [frazil_robust::case::checked]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.checked
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (t : ((Slice Std.U8) × (Slice Std.U8) × (Option ahead.Ahead)))
  (provers : Slice Std.Usize) :
  Result (core.result.Result case.Rows seed_engine.Abort)
  := do
  let (share, keys) := p
  let (b, more, memory) := t
  let g ← frazil.key.Share.impl.group share
  let (r, r1) ← case.source g b 0#usize provers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← letter.Reader.digest r1 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.digest r3 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s ← letter.Reader.rest r5 b
        let r6 ← seed_engine.firm.account.record.Record.decode s
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r7 ← batch.Opening.new keys.terms val
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (record, len) := val3
            let (opening, plan) := val4
            let all ← items.upto val.order.attempts
            let s1 ← seed_engine.keys.Terms.small keys.terms
            let s2 := alloc.vec.Vec.deref all
            let more1 ← case.told val s2 more memory
            let s3 ← letter.Reader.rest r5 b
            let i := Slice.len s3
            if len != i
            then ok (core.result.Result.Err seed_engine.Abort.Malformed)
            else
              let s4 := alloc.vec.Vec.deref more1
              let a ← case.beside s4
              let b1 ←
                core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val2
                  a
              if b1
              then ok (core.result.Result.Err seed_engine.Abort.Malformed)
              else
                let i1 ← seed_engine.firm.account.record.Record.done record
                let (i2, _) ← seed_engine.firm.lanes.Plan.last_tally plan
                if i1 != i2
                then ok (core.result.Result.Err seed_engine.Abort.Malformed)
                else
                  let a1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      (Array Std.U8 64#usize)) record.views 0#usize
                  let g1 ← frazil.key.Share.impl.group share
                  let a2 ← batch.name g1 val val1
                  let b2 ←
                    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                      a1 a2
                  if b2
                  then ok (core.result.Result.Err seed_engine.Abort.Order)
                  else
                    let s5 := alloc.vec.Vec.deref all
                    let s6 := alloc.vec.Vec.deref more1
                    let r8 ← rebuild.nonces p val (s5, s6) memory
                    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf5 with
                    | core.ops.control_flow.ControlFlow.Continue val5 =>
                      let mirror ← seed_engine.firm.mirror.Mirror.holder plan
                      let g2 ← frazil.key.Share.impl.group share
                      let s7 := alloc.vec.Vec.deref all
                      let s8 ←
                        lift (Array.to_slice (Std.Array.empty Std.Usize))
                      let (drawn, _) ←
                        draw.items keys g2.profile (val.rid, val.slots) s7 s8
                      let i3 := alloc.vec.Vec.len opening.rows
                      let mirror1 ←
                        case.checked_loop { start := 0#usize, «end» := i3 }
                          share val.slots opening.rows s1.m val5 mirror drawn
                      let i4 ← case.set_of provers
                      let mirror2 ←
                        seed_engine.firm.mirror.Mirror.serve mirror1 i4
                      ok (core.result.Result.Ok
                        {
                          terms := keys.terms,
                          mirror := mirror2,
                          record,
                          rid := val.rid,
                          check := opening.check
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        case.Rows (core.convert.FromSame seed_engine.Abort)
                        residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              case.Rows (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Rows (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          case.Rows (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        case.Rows (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      case.Rows (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::plain]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.plain_loop.body
  (ring : seed_engine.program.Ring) (count : Std.Usize)
  (rows : seed_engine.store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) × (core.result.Result Unit
    seed_engine.Abort)) ((alloc.vec.Vec seed_engine.firm.account.sheet.Sheet) ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, result))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seed_engine.firm.account.sheet.Sheet) out i
      let (result1, s1) ←
        seed_engine.firm.account.sheet.Sheet.plain s ring count rows
      let out1 := index_mut_back s1
      ok (cont (iter1, out1, result1))
    else ok (cont (iter1, out, result))

/-- [frazil_robust::case::plain]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.plain_loop
  (iter : core.ops.range.Range Std.Usize) (ring : seed_engine.program.Ring)
  (count : Std.Usize) (rows : seed_engine.store.Data)
  (out : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec seed_engine.firm.account.sheet.Sheet) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, result1) => case.plain_loop.body ring count rows iter1
      out1 result1)
    (iter, out, result)

/-- [frazil_robust::case::plain]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.plain
  (keys : seed_engine.keys.Keys) (provers : Slice Std.Usize)
  (p : (seed_engine.program.Ring × Std.Usize)) (rows : seed_engine.store.Data)
  :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (ring, count) := p
  let out ← case.blank keys provers
  let i := alloc.vec.Vec.len out
  let (out1, result) ←
    case.plain_loop { start := 0#usize, «end» := i } ring count rows out
      (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::single]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.single
  (p : (frazil.key.Share × seed_engine.keys.Keys)) (b : Slice Std.U8)
  (provers : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (share, keys) := p
  let g ← frazil.key.Share.impl.group share
  let (r, r1) ← case.source g b 0#usize provers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← letter.Reader.rest r1 b
    let r2 ← audit.take_set val.order.attempts s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let g1 ← frazil.key.Share.impl.group share
      let s1 := alloc.vec.Vec.deref val1
      let v ← case.keys_of g1 val s1
      let s2 := alloc.vec.Vec.deref v
      let s3 ← lift (Array.to_slice (Std.Array.empty frazil.sources.Want))
      let points ← frazil.sources.expand keys val.rid s2 s3
      let (v1, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault seed_engine.k.K)
          points.k
      let s4 ← seed_engine.store.Data.k (seed_engine.store.Data.K v1)
      let i := Slice.len s4
      case.plain keys provers (seed_engine.program.Ring.K, i)
        (seed_engine.store.Data.K v1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::audit_all]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.audit_all_loop.body
  (x : audit.Sums) (iter : core.ops.range.Range Std.Usize)
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.firm.account.sheet.Sheet) × (core.result.Result Unit
    seed_engine.Abort)) ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, sheets))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (s, index_mut_back) ← Slice.index_mut_usize sheets i
      let (result1, s1) ← case.audit_rows s x
      let s2 := index_mut_back s1
      ok (cont (iter1, s2, result1))
    else ok (cont (iter1, sheets, result))

/-- [frazil_robust::case::audit_all]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.audit_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (sheets : Slice seed_engine.firm.account.sheet.Sheet) (x : audit.Sums)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet))
  := do
  loop
    (fun (iter1, sheets1, result1) => case.audit_all_loop.body x iter1 sheets1
      result1)
    (iter, sheets, result)

/-- [frazil_robust::case::audit_all]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.audit_all
  (sheets : Slice seed_engine.firm.account.sheet.Sheet) (x : audit.Sums) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet))
  := do
  let i := Slice.len sheets
  case.audit_all_loop { start := 0#usize, «end» := i } sheets x
    (core.result.Result.Ok ())

/-- [frazil_robust::case::audit_each]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.audit_each_loop.body
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (p : frazil.profile.Profile) (set : Slice Std.Usize)
  (last : Array Std.U8 64#usize) (late : Slice Std.U8)
  (drawn : Slice draw.OfAttempt) (keys : Slice seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize)
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.firm.account.sheet.Sheet) × (core.result.Result Unit
    seed_engine.Abort)) ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, sheets))
  | some a =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let i := Slice.len keys
      let i1 := Slice.len set
      let each ← i / i1
      let i2 ← each * a
      let i3 ← a + 1#usize
      let i4 ← each * i3
      let these ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice seed_engine.k.K) keys
          { start := i2, «end» := i4 }
      let i5 ← Slice.index_usize set a
      let w ← audit.Weights.new p last i5 late
      let z ← Slice.index_usize x a
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v
      let oa ← Slice.index_usize drawn a
      let s1 := alloc.vec.Vec.deref oa.mask
      let s2 ← audit.Weights.sums w s s1 these
      let (result1, sheets1) ← case.audit_all sheets s2
      ok (cont (iter1, sheets1, result1))
    else ok (cont (iter1, sheets, result))

/-- [frazil_robust::case::audit_each]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.audit_each_loop
  (iter : core.ops.range.Range Std.Usize)
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (p : frazil.profile.Profile) (set : Slice Std.Usize)
  (last : Array Std.U8 64#usize) (late : Slice Std.U8)
  (drawn : Slice draw.OfAttempt) (keys : Slice seed_engine.k.K)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet))
  := do
  loop
    (fun (iter1, sheets1, result1) => case.audit_each_loop.body x p set last
      late drawn keys iter1 sheets1 result1)
    (iter, sheets, result)

/-- [frazil_robust::case::audit_each]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.audit_each
  (sheets : Slice seed_engine.firm.account.sheet.Sheet)
  (p : (frazil.profile.Profile × (Slice Std.Usize)))
  (p1 : ((Array Std.U8 64#usize) × (Slice Std.U8)))
  (x : Slice (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (p2 : ((Slice draw.OfAttempt) × (Slice seed_engine.k.K))) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.firm.account.sheet.Sheet))
  := do
  let (p3, set) := p
  let (last, late) := p1
  let (drawn, keys) := p2
  let i := Slice.len set
  case.audit_each_loop { start := 0#usize, «end» := i } sheets x p3 set last
    late drawn keys (core.result.Result.Ok ())

/-- [frazil_robust::case::audited]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.audited
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (t : ((Slice Std.U8) × (Slice Std.U8) × (Option ahead.Ahead)))
  (provers : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (share, keys) := p
  let (b, more, memory) := t
  let g ← frazil.key.Share.impl.group share
  let g1 ← frazil.key.Share.impl.group share
  let (r, r1) ← case.source g1 b 0#usize provers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← letter.Reader.digest r1 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.take r3 b 32#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r6, r7) ← letter.Reader.digest r5 b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s ← letter.Reader.rest r7 b
          let r8 ← audit.take_set val.order.attempts s
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let s1 := alloc.vec.Vec.deref val4
            let more1 ← case.told val s1 more memory
            let s2 := alloc.vec.Vec.deref more1
            let a ← case.beside s2
            let b1 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 val3 a
            if b1
            then ok (core.result.Result.Err seed_engine.Abort.Malformed)
            else
              let s3 := alloc.vec.Vec.deref val4
              let s4 := alloc.vec.Vec.deref more1
              let r9 ← rebuild.nonces p val (s3, s4) memory
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let s5 := alloc.vec.Vec.deref val4
                let s6 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
                let (drawn, _) ←
                  draw.items keys g.profile (val.rid, val.slots) s5 s6
                let g2 ← frazil.key.Share.impl.group share
                let s7 := alloc.vec.Vec.deref val4
                let v ← case.keys_of g2 val s7
                let s8 := alloc.vec.Vec.deref v
                let s9 ←
                  lift (Array.to_slice (Std.Array.empty frazil.sources.Want))
                let points ← frazil.sources.expand keys val.rid s8 s9
                let out ← case.blank keys provers
                let (s10, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
                let s11 := alloc.vec.Vec.deref val4
                let s12 := alloc.vec.Vec.deref val5
                let s13 := alloc.vec.Vec.deref drawn
                let s14 := alloc.vec.Vec.deref points.k
                let (r10, s15) ←
                  case.audit_each s10 (g.profile, s11) (val1, val2) s12 (s13,
                    s14)
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let out1 := deref_mut_back s15
                  ok (core.result.Result.Ok out1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                    (core.convert.FromSame seed_engine.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                  (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
              (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
            (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
          (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::summed]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.summed
  (p : (frazil.key.Share × seed_engine.keys.Keys)) (b : Slice Std.U8)
  (provers : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (share, keys) := p
  let group ← frazil.key.Share.impl.group share
  let hash := Array.repeat 48#usize 0#u8
  let (r, r1) ← letter.Reader.number 0#usize b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← letter.Reader.number r1 b 1#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut hash)
      let (r4, r5) ← letter.Reader.take r3 b 48#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val2
        let (r6, r7) ← letter.Reader.digest r5 b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← letter.Reader.take r7 b 32#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (r10, r11) ← case.source group b r9 provers
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let r12 ← letter.Reader.end r11 b
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                if val >= val5.order.attempts
                then ok (core.result.Result.Err seed_engine.Abort.Order)
                else
                  let s2 ← lift (Array.to_slice (Array.make 1#usize [ val ]))
                  let s3 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
                  let (drawn, _) ←
                    draw.items keys group.profile (val5.rid, val5.slots) s2 s3
                  let (s4, _, _) ← frazil.key.Share.points share
                  let hash1 := to_slice_mut_back s1
                  let a ← moulin_core.fips.ball hash1
                  let s5 ← lift (Array.to_slice a)
                  let oa ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      draw.OfAttempt) drawn 0#usize
                  let s6 := alloc.vec.Vec.deref oa.lanes
                  let places ← draw.response s4 s5 s6
                  let weights ← story.bundle_weights group val3 val1 val4
                  let s7 := alloc.vec.Vec.deref weights
                  let v ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U32.Insts.ZeroizeDefaultIsZeroes)) places
                  let s8 := alloc.vec.Vec.deref v
                  let v1 ← story.lane_sums group s7 s8
                  let s9 ←
                    seed_engine.store.Data.f (seed_engine.store.Data.F v1)
                  let i := Slice.len s9
                  case.plain keys provers (seed_engine.program.Ring.F, i)
                    (seed_engine.store.Data.F v1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                  (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
                (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
              (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
            (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
          (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::{frazil_robust::case::Parts}::blinds_at]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.blinds_at_loop.body
  («by» : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.large.Six)) (alloc.vec.Vec seed_engine.large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) out t
    let s1 ← seed_engine.large.Six.scale s «by»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) out t
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::blinds_at]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.blinds_at_loop
  (iter : core.ops.range.Range Std.Usize) («by» : Std.U64)
  (out : alloc.vec.Vec seed_engine.large.Six) :
  Result (alloc.vec.Vec seed_engine.large.Six)
  := do
  loop
    (fun (iter1, out1) => case.Parts.blinds_at_loop.body «by» iter1 out1)
    (iter, out)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::blinds_at]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.blinds_at
  (self : case.Parts) («by» : Std.U64) :
  Result (alloc.vec.Vec seed_engine.large.Six)
  := do
  let s := alloc.vec.Vec.deref self.blinds
  let out ←
    alloc.slice.Slice.to_vec seed_engine.large.Six.Insts.CoreCloneClone s
  let i := alloc.vec.Vec.len out
  case.Parts.blinds_at_loop { start := 0#usize, «end» := i } «by» out

/-- [frazil_robust::case::weight]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.weight
  (terms : seed_engine.keys.Terms) (signers : Std.U32) (j : Std.Usize)
  (slot : Std.Usize) :
  Result seed_engine.k.K
  := do
  let s ← seed_engine.keys.Terms.small terms
  let s1 ← seed_engine.keys.Terms.small terms
  let i ← seed_engine.keys.Terms.slot terms slot
  let i1 ← seed_engine.small.Small.lagrange_at s1 signers j i
  seed_engine.k.K.embed s i1

/-- [frazil_robust::case::{frazil_robust::case::Parts}::linear_at]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.linear_at_loop.body
  (self : case.Parts) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (signers : Std.U32) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) self.linear s
    let k1 ←
      case.weight { n := i, f := i1, holders := a, long := l, slots := i2 }
        signers j s
    let k2 ← seed_engine.k.K.times k k1
    let sum1 ← seed_engine.k.K.plus sum k2
    ok (cont (iter1, sum1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::linear_at]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.linear_at_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Parts) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long)
  (i2 : Std.Usize) (signers : Std.U32) (j : Std.Usize) (sum : seed_engine.k.K)
  :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, sum1) => case.Parts.linear_at_loop.body self i i1 a l i2
      signers j iter1 sum1)
    (iter, sum)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::linear_at]:
    Source: 'frazil-robust/src/case.rs' -/
@[reducible]
def _root_.frazil_robust.case.Parts.linear_at
  (self : case.Parts) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (j : Std.Usize) (sum : seed_engine.k.K) :
  Result seed_engine.k.K
  := do
  case.Parts.linear_at_loop { start := 0#usize, «end» := terms.slots } self
    terms.n terms.f terms.holders terms.long terms.slots signers j sum

/-- [frazil_robust::case::{frazil_robust::case::Parts}::left_at]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.left_at_loop.body
  (v : alloc.vec.Vec Std.Usize) (terms : seed_engine.keys.Terms)
  (signers : Std.U32) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) out t
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v t
    let k1 ← case.weight terms signers j i
    let k2 ← seed_engine.k.K.times k k1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) out t
    let out1 := index_mut_back k2
    ok (cont (iter1, out1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::left_at]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.left_at_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (terms : seed_engine.keys.Terms) (signers : Std.U32) (j : Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => case.Parts.left_at_loop.body v terms signers j iter1
      out1)
    (iter, out)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::left_at]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.left_at
  (self : case.Parts) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (j : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let s := alloc.vec.Vec.deref self.left
  let out ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s
  let i := alloc.vec.Vec.len self.slots
  case.Parts.left_at_loop { start := 0#usize, «end» := i } self.slots terms
    signers j out

/-- [frazil_robust::case::both]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.both
  (sheet : seed_engine.firm.account.sheet.Sheet)
  (k : (seed_engine.store.Data × seed_engine.store.Data ×
  seed_engine.store.Data))
  (p : (seed_engine.store.Data × seed_engine.store.Data ×
  seed_engine.store.Data)) (wide : Bool) :
  Result (core.result.Result seed_engine.firm.account.sheet.Sheet
    seed_engine.Abort)
  := do
  let (d, d1, d2) := k
  let (r, sheet1) ←
    seed_engine.firm.account.sheet.Sheet.row sheet seed_engine.program.Ring.K d
      d1 d2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if wide
    then
      let (d3, d4, d5) := p
      let (r1, sheet2) ←
        seed_engine.firm.account.sheet.Sheet.row sheet1
          seed_engine.program.Ring.Large6 d3 d4 d5
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok sheet2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          seed_engine.firm.account.sheet.Sheet (core.convert.FromSame
          seed_engine.Abort) residual
    else ok (core.result.Result.Ok sheet1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      seed_engine.firm.account.sheet.Sheet (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_robust::case::{frazil_robust::case::Parts}::sheet]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.sheet
  (self : case.Parts) (keys : seed_engine.keys.Keys)
  (p : (Std.U32 × Std.Usize)) (p1 : (seed_engine.k.K × seed_engine.large.Six))
  (wide : Bool) :
  Result (core.result.Result seed_engine.firm.account.sheet.Sheet
    seed_engine.Abort)
  := do
  let (k, p2) := p1
  let (signers, j) := p
  let «by» ← seed_engine.large.lagrange signers j
  let left ← case.Parts.left_at self keys.terms signers j
  let linear ← case.Parts.linear_at self keys.terms signers j k
  let s := alloc.vec.Vec.deref self.right
  let v ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ linear ] : Array
      seed_engine.k.K 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s1 ← seed_engine.large.Six.scale self.rest «by»
  let rest ← seed_engine.large.Six.plus p2 s1
  let v1 ← case.Parts.blinds_at self «by»
  let s2 := alloc.vec.Vec.deref self.gaps
  let v2 ←
    alloc.slice.Slice.to_vec seed_engine.large.Six.Insts.CoreCloneClone s2
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ rest ] : Array
      seed_engine.large.Six 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let s3 ← seed_engine.firm.account.sheet.Sheet.new keys.terms j (some keys)
  case.both s3 (seed_engine.store.Data.K left, seed_engine.store.Data.K v,
    seed_engine.store.Data.K ret) (seed_engine.store.Data.Large v1,
    seed_engine.store.Data.Large v2, seed_engine.store.Data.Large ret1) wide

/-- [frazil_robust::case::{frazil_robust::case::Parts}::sheets]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.sheets_loop.body
  (self : case.Parts) (keys : seed_engine.keys.Keys) (signers : Std.U32)
  (wide : Bool) (provers : Slice Std.Usize) (k : Slice seed_engine.k.K)
  (p : Slice seed_engine.large.Six) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) × (Option seed_engine.Abort))
    ((alloc.vec.Vec seed_engine.firm.account.sheet.Sheet) × (Option
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fault))
  | some i =>
    let b := core.option.Option.is_none fault
    if b
    then
      let i1 ← Slice.index_usize provers i
      let k1 ← Slice.index_usize k i
      let s ← Slice.index_usize p i
      let r ← case.Parts.sheet self keys (signers, i1) (k1, s) wide
      match r with
      | core.result.Result.Ok sheet =>
        let out1 ← alloc.vec.Vec.push out sheet
        ok (cont (iter1, out1, fault))
      | core.result.Result.Err why => ok (cont (iter1, out, some why))
    else ok (cont (iter1, out, fault))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::sheets]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.sheets_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Parts)
  (keys : seed_engine.keys.Keys) (signers : Std.U32) (wide : Bool)
  (provers : Slice Std.Usize) (k : Slice seed_engine.k.K)
  (p : Slice seed_engine.large.Six)
  (out : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec seed_engine.firm.account.sheet.Sheet) × (Option
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, fault1) => case.Parts.sheets_loop.body self keys signers
      wide provers k p iter1 out1 fault1)
    (iter, out, fault)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::sheets]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.sheets
  (self : case.Parts) (keys : seed_engine.keys.Keys)
  (p : (Std.U32 × (Slice Std.Usize)))
  (p1 : ((Slice seed_engine.k.K) × (Slice seed_engine.large.Six)))
  (wide : Bool) :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (signers, provers) := p
  let (k, p2) := p1
  let i := Slice.len provers
  let out := alloc.vec.Vec.with_capacity seed_engine.firm.account.sheet.Sheet i
  let i1 := Slice.len provers
  let (out1, fault) ←
    case.Parts.sheets_loop { start := 0#usize, «end» := i1 } self keys signers
      wide provers k p2 out none
  match fault with
  | none => ok (core.result.Result.Ok out1)
  | some why => ok (core.result.Result.Err why)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::keeper]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.keeper_loop.body
  (w : seed_engine.large.Six) (p : Slice seed_engine.large.Six)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.large.Six)) (alloc.vec.Vec seed_engine.large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← «from» + i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) v i1
    let i2 ← 1#usize + i
    let s1 ← Slice.index_usize p i2
    let s2 ← seed_engine.large.Six.times w s1
    let s3 ← seed_engine.large.Six.plus s s2
    let i3 ← «from» + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) v i3
    let v1 := index_mut_back s3
    ok (cont (iter1, v1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::keeper]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.keeper_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.large.Six) (w : seed_engine.large.Six)
  (p : Slice seed_engine.large.Six) («from» : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.large.Six)
  := do
  loop
    (fun (iter1, v1) => case.Parts.keeper_loop.body w p «from» iter1 v1)
    (iter, v)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::keeper]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.keeper
  (self : case.Parts) (w : seed_engine.large.Six)
  (p : Slice seed_engine.large.Six) (p1 : (Std.Usize × Std.Usize)) :
  Result case.Parts
  := do
  let («from», len) := p1
  let s ← Slice.index_usize p 0#usize
  let s1 ← seed_engine.large.Six.times w s
  let s2 ← seed_engine.large.Six.plus self.rest s1
  let v ←
    case.Parts.keeper_loop { start := 0#usize, «end» := len } self.blinds w p
      «from»
  ok { self with blinds := v, rest := s2 }

/-- [frazil_robust::case::{frazil_robust::case::Parts}::next_p]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.next_p
  (self : case.Parts) (b : story.Bunch) (weights : Slice seed_engine.large.Six)
  (p : ((Slice seed_engine.large.Six) × (Slice Std.U64))) («from» : Std.Usize)
  :
  Result case.Parts
  := do
  let (p1, numbers) := p
  let i ← Array.index_usize self.weights 1#usize
  let w ← Slice.index_usize weights i
  let «at» ← Array.index_usize self.points 1#usize
  if b.kind = story.MASK
  then
    let i1 ← Slice.index_usize numbers b.position
    let s ← seed_engine.large.Six.scale w i1
    let s1 ← seed_engine.large.Six.plus self.rest s
    let i2 ← Array.index_usize self.weights 1#usize
    let i3 ← i2 + 1#usize
    let a ← Array.update self.weights 1#usize i3
    ok { self with rest := s1, weights := a }
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.large.Six)
        p1 { start := «at» }
    let i1 ← b.end - b.position
    let self1 ← case.Parts.keeper self w s («from», i1)
    let i2 ← «at» + 1#usize
    let i3 ← i2 + b.end
    let i4 ← i3 - b.position
    let a ← Array.update self1.points 1#usize i4
    let i5 ← Array.index_usize self1.weights 1#usize
    let i6 ← i5 + 1#usize
    let a1 ← Array.update self1.weights 1#usize i6
    ok { self1 with weights := a1, points := a }

/-- [frazil_robust::case::{frazil_robust::case::Parts}::term]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.term_loop.body
  (w : seed_engine.k.K) (k : Slice seed_engine.k.K) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← first + i
    let i2 ← i1 - 1#usize
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i2
    let k2 ← Slice.index_usize k i
    let k3 ← seed_engine.k.K.times w k2
    let k4 ← seed_engine.k.K.plus k1 k3
    let i3 ← first + i
    let i4 ← i3 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i4
    let v1 := index_mut_back k4
    ok (cont (iter1, v1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::term]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.term_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (w : seed_engine.k.K) (k : Slice seed_engine.k.K) (first : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, v1) => case.Parts.term_loop.body w k first iter1 v1)
    (iter, v)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::term]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.term
  (self : case.Parts) (w : seed_engine.k.K) (k : Slice seed_engine.k.K)
  (t : (Std.Usize × Std.Usize × Std.Usize)) :
  Result case.Parts
  := do
  let (first, each, slot) := t
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      self.linear slot
  let k2 ← Slice.index_usize k 0#usize
  let k3 ← seed_engine.k.K.times w k2
  let k4 ← seed_engine.k.K.plus k1 k3
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) self.linear slot
  let v := index_mut_back k4
  let v1 ←
    case.Parts.term_loop { start := 1#usize, «end» := each } self.left w k
      first
  ok { self with left := v1, linear := v }

/-- [frazil_robust::case::{frazil_robust::case::Parts}::next_k]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.next_k
  (self : case.Parts) (weights : Slice seed_engine.k.K)
  (k : Slice seed_engine.k.K) (t : (Std.Usize × Std.Usize × Std.Usize)) :
  Result case.Parts
  := do
  let (_, each, _) := t
  let i ← Array.index_usize self.weights 0#usize
  let w ← Slice.index_usize weights i
  let «at» ← Array.index_usize self.points 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.k.K) k
      { start := «at» }
  let self1 ← case.Parts.term self w s t
  let i1 ← «at» + each
  let a ← Array.update self1.points 0#usize i1
  let i2 ← Array.index_usize self1.weights 0#usize
  let i3 ← i2 + 1#usize
  let a1 ← Array.update self1.weights 0#usize i3
  ok { self1 with weights := a1, points := a }

/-- [frazil_robust::case::{frazil_robust::case::Parts}::guards]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.guards_loop.body
  (numbers : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : case.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × case.Parts)
    case.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.Vec.push self.blinds s
    let i1 ← Slice.index_usize numbers i
    let s1 ← seed_engine.large.Six.embed i1
    let v1 ← alloc.vec.Vec.push self.gaps s1
    ok (cont (iter1, { self with blinds := v, gaps := v1 }))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::guards]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.guards_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Parts)
  (numbers : Slice Std.U64) :
  Result case.Parts
  := do
  loop
    (fun (iter1, self1) => case.Parts.guards_loop.body numbers iter1 self1)
    (iter, self)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::guards]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.guards
  (self : case.Parts) (b : story.Bunch) (numbers : Slice Std.U64) :
  Result case.Parts
  := do
  let i ← if b.kind = story.KEEPERS
          then ok b.end
          else ok 0#usize
  case.Parts.guards_loop { start := b.position, «end» := i } self numbers

/-- [frazil_robust::case::{frazil_robust::case::Parts}::factors]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.factors
  (self : case.Parts) (story1 : story.Story) (b : story.Bunch)
  (k : Slice seed_engine.k.K) (bits : Slice seed_engine.k.K) :
  Result (Std.Usize × case.Parts)
  := do
  if b.kind = story.KEYS
  then
    let a := Array.repeat 2#usize seed_engine.k.K.ZERO
    let s ← lift (Array.to_slice a)
    let v ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
        self.left s
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.k.K) k
        { «end» := 2#usize }
    let v1 ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
        self.right s1
    let a1 := Array.repeat 2#usize 0#usize
    let s2 ← lift (Array.to_slice a1)
    let v2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneUsize self.slots s2
    ok (0#usize, { self with left := v, slots := v2, right := v1 })
  else
    if b.kind = story.BODY
    then
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          story.Position) story1.positions b.position
      let («at», kit) := p.kit
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          items.Source) story1.sources «at»
      let slot ← items.Source.slot s kit
      let v ← alloc.vec.Vec.push self.left seed_engine.k.K.ZERO
      let k1 ← Slice.index_usize bits b.position
      let v1 ← alloc.vec.Vec.push self.right k1
      let v2 ← alloc.vec.Vec.push self.slots slot
      ok (slot, { self with left := v, slots := v2, right := v1 })
    else ok (0#usize, self)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::add]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.add_loop.body
  (weights : story.Open) (a : Array Std.U8 64#usize) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (k : Slice seed_engine.k.K) (p : Slice seed_engine.large.Six)
  (numbers : Slice Std.U64) (first : Std.Usize) («from» : Std.Usize)
  (slot : Std.Usize) (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : case.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × case.Parts)
    case.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some _ =>
    let b ← story.over_p i
    if b
    then
      let s := alloc.vec.Vec.deref weights.p
      let self1 ←
        case.Parts.next_p self
          { d := a, kind := i, position := i1, «end» := i2, count := i3 } s (p,
          numbers) «from»
      ok (cont (iter1, self1))
    else
      let s := alloc.vec.Vec.deref weights.k
      let self1 ← case.Parts.next_k self s k (first, each, slot)
      ok (cont (iter1, self1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::add]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Parts)
  (weights : story.Open) (a : Array Std.U8 64#usize) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (k : Slice seed_engine.k.K) (p : Slice seed_engine.large.Six)
  (numbers : Slice Std.U64) (first : Std.Usize) («from» : Std.Usize)
  (slot : Std.Usize) (each : Std.Usize) :
  Result case.Parts
  := do
  loop
    (fun (iter1, self1) => case.Parts.add_loop.body weights a i i1 i2 i3 k p
      numbers first «from» slot each iter1 self1)
    (iter, self)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::add]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.add
  (self : case.Parts) (p : (story.Story × story.Bunch)) (weights : story.Open)
  (p1 : ((Slice seed_engine.k.K) × (Slice seed_engine.k.K)))
  (p2 : ((Slice seed_engine.large.Six) × (Slice Std.U64))) :
  Result case.Parts
  := do
  let (story1, b) := p
  let (k, bits) := p1
  let (p3, numbers) := p2
  let first := alloc.vec.Vec.len self.left
  let «from» := alloc.vec.Vec.len self.blinds
  let (slot, self1) ← case.Parts.factors self story1 b k bits
  let i := alloc.vec.Vec.len self1.left
  let i1 ← 1#usize + i
  let each ← i1 - first
  let self2 ← case.Parts.guards self1 b numbers
  case.Parts.add_loop { start := 0#usize, «end» := b.count } self2 weights 
    b.d b.kind b.position b.end b.count k p3 numbers first «from» slot each

/-- [frazil_robust::case::{frazil_robust::case::Parts}::add_all]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Parts.add_all_loop.body
  (weights : story.Open) (story1 : story.Story) (bunches : Slice story.Bunch)
  (k : Slice seed_engine.k.K) (bits : Slice seed_engine.k.K)
  (p : Slice seed_engine.large.Six) (numbers : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : case.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × case.Parts)
    case.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let b ← Slice.index_usize bunches i
    let self1 ← case.Parts.add self (story1, b) weights (k, bits) (p, numbers)
    ok (cont (iter1, self1))

/-- [frazil_robust::case::{frazil_robust::case::Parts}::add_all]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Parts.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Parts)
  (weights : story.Open) (story1 : story.Story) (bunches : Slice story.Bunch)
  (k : Slice seed_engine.k.K) (bits : Slice seed_engine.k.K)
  (p : Slice seed_engine.large.Six) (numbers : Slice Std.U64) :
  Result case.Parts
  := do
  loop
    (fun (iter1, self1) => case.Parts.add_all_loop.body weights story1 bunches
      k bits p numbers iter1 self1)
    (iter, self)

/-- [frazil_robust::case::{frazil_robust::case::Parts}::add_all]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.add_all
  (self : case.Parts) (p : (story.Story × (Slice story.Bunch)))
  (weights : story.Open)
  (p1 : ((Slice seed_engine.k.K) × (Slice seed_engine.k.K)))
  (p2 : ((Slice seed_engine.large.Six) × (Slice Std.U64))) :
  Result case.Parts
  := do
  let (story1, bunches) := p
  let (k, bits) := p1
  let (p3, numbers) := p2
  let i := Slice.len bunches
  case.Parts.add_all_loop { start := 0#usize, «end» := i } self weights story1
    bunches k bits p3 numbers

/-- [frazil_robust::case::{frazil_robust::case::Parts}::new]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.new
  (room : Std.Usize) (slots : Std.Usize) : Result case.Parts := do
  let v := alloc.vec.Vec.with_capacity seed_engine.k.K room
  let v1 := alloc.vec.Vec.with_capacity seed_engine.k.K room
  let v2 ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO slots
  let v3 := alloc.vec.Vec.with_capacity seed_engine.large.Six room
  let v4 := alloc.vec.Vec.with_capacity seed_engine.large.Six room
  let s ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  let a := Array.repeat 2#usize 0#usize
  let a1 := Array.repeat 2#usize 0#usize
  ok
    {
      left := v,
      slots := (alloc.vec.Vec.new Std.Usize),
      right := v1,
      linear := v2,
      blinds := v3,
      gaps := v4,
      rest := s,
      weights := a,
      points := a1
    }

/-- [frazil_robust::case::{impl core::ops::drop::Drop for frazil_robust::case::Parts}::drop]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Parts.Insts.CoreOpsDropDrop.drop
  (self : case.Parts) : Result case.Parts := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.left
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.right
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.linear
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes) self.blinds
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes) self.gaps
  let s ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes self.rest
  ok
    {
      self
        with
        left := v,
        right := v1,
        linear := v2,
        blinds := v3,
        gaps := v4,
        rest := s
    }

/-- [frazil_robust::case::cells]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.cells_loop.body
  (p : frazil.profile.Profile) (story1 : story.Story)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        story1.numbers i
    let i2 ← frazil.profile.Profile.first_cell p i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [frazil_robust::case::cells]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.cells_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (story1 : story.Story) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => case.cells_loop.body p story1 iter1 out1)
    (iter, out)

/-- [frazil_robust::case::cells]:
    Source: 'frazil-robust/src/case.rs' -/
@[reducible]
def _root_.frazil_robust.case.cells
  (p : frazil.profile.Profile) (story1 : story.Story) (height : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  case.cells_loop { start := 0#usize, «end» := height } p story1
    (alloc.vec.Vec.new Std.Usize)

/-- [frazil_robust::case::items]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.items_loop.body
  (v : alloc.vec.Vec story.Position) (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Std.Usize × Std.Usize))
  (kits : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize × Std.Usize)))
    ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize ×
    Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempts, kits))
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i
    let attempts1 ← alloc.vec.Vec.push attempts p.attempt
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i
    let kits1 ← alloc.vec.Vec.push kits p1.kit
    ok (cont (iter1, attempts1, kits1))

/-- [frazil_robust::case::items]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.items_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Position)
  (attempts : alloc.vec.Vec (Std.Usize × Std.Usize))
  (kits : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, attempts1, kits1) => case.items_loop.body v iter1 attempts1
      kits1)
    (iter, attempts, kits)

/-- [frazil_robust::case::items]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.items
  (story1 : story.Story) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Std.Usize ×
    Std.Usize)))
  := do
  let i := alloc.vec.Vec.len story1.positions
  case.items_loop { start := 0#usize, «end» := i } story1.positions
    (alloc.vec.Vec.new (Std.Usize × Std.Usize)) (alloc.vec.Vec.new (Std.Usize ×
    Std.Usize))

/-- [frazil_robust::case::keeper_wants]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.keeper_wants_loop.body
  (v : alloc.vec.Vec story.Position) (keeper : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × frazil.sources.Want)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × frazil.sources.Want))) (alloc.vec.Vec (Std.Usize ×
    frazil.sources.Want)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i
    let («at», kit) := p.kit
    let i1 ← frazil.sources.keeper_blind kit keeper
    let out1 ←
      alloc.vec.Vec.push out («at»,
        ({ block := i1, slot := 0#usize, owner := 0#u32 } :
        frazil.sources.Want))
    ok (cont (iter1, out1))

/-- [frazil_robust::case::keeper_wants]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.keeper_wants_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Position)
  (keeper : Std.Usize) (out : alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  :
  Result (alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  := do
  loop
    (fun (iter1, out1) => case.keeper_wants_loop.body v keeper iter1 out1)
    (iter, out)

/-- [frazil_robust::case::keeper_wants]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.keeper_wants
  (story1 : story.Story) (b : story.Bunch) (keeper : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × frazil.sources.Want)) :
  Result (alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Position)
      story1.positions b.position
  let («at», kit) := p.kit
  let i ← frazil.sources.keeper_key kit keeper
  let i1 ← 1#u32 <<< keeper
  let out1 ←
    alloc.vec.Vec.push out («at», ({ block := i, slot := 0#usize, owner := i1 }
      : frazil.sources.Want))
  case.keeper_wants_loop { start := b.position, «end» := b.end }
    story1.positions keeper out1

/-- [frazil_robust::case::want]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.want
  (story1 : story.Story) (b : story.Bunch) (p : (Std.Usize × Std.Usize))
  (out : rebuild.Wants) :
  Result rebuild.Wants
  := do
  let (l, j) := p
  let owner ← 1#u32 <<< j
  let (coin, index) := story1.coin
  if b.kind = story.COIN
  then
    let i ← frazil.sources.coin index
    let i1 ← 2#usize * l
    let i2 ← i + i1
    let v ←
      alloc.vec.Vec.push out.k (coin,
        ({ block := i2, slot := 0#usize, owner := 0#u32 } :
        frazil.sources.Want))
    ok { out with k := v }
  else
    if b.kind = story.KEYS
    then
      let block ← frazil.sources.coin_key index j
      let v ←
        alloc.vec.Vec.push out.k (coin, ({ block, slot := 0#usize, owner } :
          frazil.sources.Want))
      let i ← block + 2#usize
      let v1 ←
        alloc.vec.Vec.push v (coin,
          ({ block := i, slot := 0#usize, owner := 0#u32 } :
          frazil.sources.Want))
      let i1 ← block + 4#usize
      let v2 ←
        alloc.vec.Vec.push v1 (coin,
          ({ block := i1, slot := 0#usize, owner := 0#u32 } :
          frazil.sources.Want))
      ok { out with k := v2 }
    else
      if b.kind = story.BODY
      then
        let p1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            story.Position) story1.positions b.position
        let («at», kit) := p1.kit
        let block ← frazil.sources.seed kit j
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            items.Source) story1.sources «at»
        let slot ← items.Source.slot s kit
        let v ←
          alloc.vec.Vec.push out.k («at», ({ block, slot, owner } :
            frazil.sources.Want))
        let i ← block + 2#usize
        let v1 ←
          alloc.vec.Vec.push v («at», ({ block := i, slot, owner } :
            frazil.sources.Want))
        ok { out with k := v1 }
      else
        if b.kind = story.KEEPERS
        then let v ← case.keeper_wants story1 b j out.p
             ok { out with p := v }
        else ok out

/-- [frazil_robust::case::want_all]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.want_all_loop.body
  (story1 : story.Story) (a : Array Std.U8 64#usize) (i : Std.U8)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : rebuild.Wants) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rebuild.Wants)
    rebuild.Wants)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i4 ← Slice.index_usize all l
    let out1 ←
      case.want story1
        { d := a, kind := i, position := i1, «end» := i2, count := i3 } (l, i4)
        out
    ok (cont (iter1, out1))

/-- [frazil_robust::case::want_all]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.want_all_loop
  (iter : core.ops.range.Range Std.Usize) (story1 : story.Story)
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (all : Slice Std.Usize) (out : rebuild.Wants) :
  Result rebuild.Wants
  := do
  loop
    (fun (iter1, out1) => case.want_all_loop.body story1 a i i1 i2 i3 all iter1
      out1)
    (iter, out)

/-- [frazil_robust::case::want_all]:
    Source: 'frazil-robust/src/case.rs' -/
@[reducible]
def _root_.frazil_robust.case.want_all
  (story1 : story.Story) (b : story.Bunch) (all : Slice Std.Usize)
  (out : rebuild.Wants) :
  Result rebuild.Wants
  := do
  case.want_all_loop { start := 0#usize, «end» := b.count } story1 b.d 
    b.kind b.position b.end b.count all out

/-- [frazil_robust::case::wants]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.wants_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (bunches : Slice story.Bunch) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : rebuild.Wants) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rebuild.Wants)
    rebuild.Wants)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let b1 ← Slice.index_usize bunches b
    let s := alloc.vec.Vec.deref all
    let out1 ←
      case.want_all
        {
          signers := i,
          sources := v,
          coin := p,
          positions := v1,
          first := a,
          shown := v2,
          steps := v3,
          hashes := v4,
          numbers := v5
        } b1 s out
    ok (cont (iter1, out1))

/-- [frazil_robust::case::wants]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.wants_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (bunches : Slice story.Bunch) (all : alloc.vec.Vec Std.Usize)
  (out : rebuild.Wants) :
  Result rebuild.Wants
  := do
  loop
    (fun (iter1, out1) => case.wants_loop.body i v p v1 a v2 v3 v4 v5 bunches
      all iter1 out1)
    (iter, out)

/-- [frazil_robust::case::wants]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.wants
  (story1 : story.Story) (bunches : Slice story.Bunch) :
  Result rebuild.Wants
  := do
  let all ← seed_engine.program.members story1.signers
  let out ← rebuild.Wants.Insts.CoreDefaultDefault.default
  let i := Slice.len bunches
  case.wants_loop { start := 0#usize, «end» := i } story1.signers
    story1.sources story1.coin story1.positions story1.first story1.shown
    story1.steps story1.hashes story1.numbers bunches all out

/-- [frazil_robust::case::disputed]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.disputed
  (p : (frazil.key.Share × seed_engine.keys.Keys)) (b : Slice Std.U8)
  (provers : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (share, keys) := p
  let g ← frazil.key.Share.impl.group share
  let r ← story.Story.decode g b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (story1, q) := val
    let g1 ← frazil.key.Share.impl.group share
    let bunches ← story.Story.bunches story1 g1 q.height
    let b1 ← case.within story1.signers provers
    if b1
    then
      let s := alloc.vec.Vec.deref bunches
      let counts ← story.counts s
      let (attempts, kits) ← case.items story1
      let g2 ← frazil.key.Share.impl.group share
      let cells ← case.cells g2.profile story1 q.height
      let weights ← story.Quarrel.weights q counts
      let s1 := alloc.vec.Vec.deref bunches
      let w ← case.wants story1 s1
      let s2 := alloc.vec.Vec.deref story1.sources
      let (k, p1) ← rebuild.Wants.expand w keys s2
      let s3 := alloc.vec.Vec.deref story1.sources
      let s4 := alloc.vec.Vec.deref attempts
      let s5 := alloc.vec.Vec.deref kits
      let s6 := alloc.vec.Vec.deref story1.hashes
      let numbers ← rebuild.numbers p s3 (s4, s5) s6
      let s7 := alloc.vec.Vec.deref story1.sources
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          (Std.Usize × Std.Usize)) kits { «end» := q.height }
      let s9 := alloc.vec.Vec.deref cells
      let r1 ← rebuild.verdicts p s7 s8 s9
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let masks ← rebuild.masks keys q story1.signers provers
        let i := alloc.vec.Vec.len story1.positions
        let i1 ← 2#usize + i
        let parts ← case.Parts.new i1 keys.terms.slots
        let s10 := alloc.vec.Vec.deref bunches
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) k
        let s11 := alloc.vec.Vec.deref v
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) val1
        let s12 := alloc.vec.Vec.deref v1
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes)) p1
        let s13 := alloc.vec.Vec.deref v2
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) numbers
        let s14 := alloc.vec.Vec.deref v3
        let parts1 ←
          case.Parts.add_all parts (story1, s10) weights (s11, s12) (s13, s14)
        let (z, z1) := masks
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) z
        let s15 := alloc.vec.Vec.deref v4
        let v5 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes)) z1
        let s16 := alloc.vec.Vec.deref v5
        let i2 ← Array.index_usize counts 1#usize
        case.Parts.sheets parts1 keys (story1.signers, provers) (s15, s16) (i2
          > 0#usize)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
          (core.convert.FromSame seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::case::held]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.held
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (p1 : ((Slice Std.U8) × (Slice Std.U8))) (provers : Slice Std.Usize)
  (memory : Option ahead.Ahead) :
  Result (core.result.Result case.Sheets seed_engine.Abort)
  := do
  let (_, keys) := p
  let (case1, more) := p1
  let b ← case.below provers keys.terms.n
  if b
  then
    let b1 ← core.slice.Slice.is_empty case1
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let b2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) case1
          { start := 1#usize }
      let i ← Slice.index_usize case1 0#usize
      match i with
      | 1#uscalar =>
        let r ← case.disputed p b2 provers
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (case.Sheets.Made val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Sheets (core.convert.FromSame seed_engine.Abort) residual
      | 2#uscalar =>
        let r ← case.summed p b2 provers
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (case.Sheets.Made val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Sheets (core.convert.FromSame seed_engine.Abort) residual
      | 3#uscalar =>
        let r ← case.audited p (b2, more, memory) provers
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (case.Sheets.Made val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Sheets (core.convert.FromSame seed_engine.Abort) residual
      | 4#uscalar =>
        let r ← case.single p b2 provers
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (case.Sheets.Made val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Sheets (core.convert.FromSame seed_engine.Abort) residual
      | 5#uscalar =>
        let r ← case.checked p (b2, more, memory) provers
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (case.Sheets.Due val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Sheets (core.convert.FromSame seed_engine.Abort) residual
      | 6#uscalar =>
        let r ← case.dead p b2 provers
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (case.Sheets.Made val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            case.Sheets (core.convert.FromSame seed_engine.Abort) residual
      | _ => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::case::{frazil_robust::case::Sheets}::last]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Sheets.last
  (self : case.Sheets) (j : Std.Usize) (keys : seed_engine.keys.Keys) :
  Result ((core.result.Result seed_engine.firm.account.sheet.Sheet
    seed_engine.Abort) × case.Sheets)
  := do
  match self with
  | case.Sheets.Made all =>
    let (o, all1) ← alloc.vec.Vec.pop Global all
    let r ← core.option.Option.ok_or o seed_engine.Abort.Order
    ok (r, case.Sheets.Made all1)
  | case.Sheets.Due rows =>
    let (r, rows1) ←
      case.Rows.sheet
        seed_engine.firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent
        rows j (some keys) ()
    ok (r, case.Sheets.Due rows1)

/-- [frazil_robust::case::prove]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.prove
  (h : holder.Holder) (p : ((Slice Std.U8) × (Slice Std.U8)))
  (shadow : seed_engine.firm.account.sheet.Sheet) (memory : Option ahead.Ahead)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    holder.Holder)
  := do
  let (case1, _) := p
  let s ← lift (Array.to_slice (Array.make 1#usize [ h.keys.me ]))
  let r ← case.held (h.share, h.keys) p s memory
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, _) ← case.Sheets.last val h.keys.me h.keys
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let g ← frazil.key.Share.impl.group h.share
      let (r2, s1) ←
        seed_engine.firm.account.prover.prove h.signer h.keys g.kid case1 val1
          shadow
      ok (r2, { h with signer := s1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, h)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, h)

/-- [frazil_robust::case::DISPUTE]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.case.DISPUTE : Std.U8 := 1#u8

/-- [frazil_robust::case::LANES]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.case.LANES : Std.U8 := 2#u8

/-- [frazil_robust::case::STACK]
    Source: 'frazil-robust/src/case.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.case.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [frazil_robust::case::numbers_told]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.numbers_told_loop.body
  (v : alloc.vec.Vec story.Position)
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        48#usize)) v1 i
    let s := alloc.vec.Vec.deref x.shown
    let i1 ← rebuild.number_told a s x.told.shown
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [frazil_robust::case::numbers_told]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.numbers_told_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Position)
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize)) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => case.numbers_told_loop.body v v1 iter1 out1)
    (iter, out)

/-- [frazil_robust::case::numbers_told]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.numbers_told
  (story1 : story.Story) : Result (alloc.vec.Vec Std.U64) := do
  let i := alloc.vec.Vec.len story1.hashes
  case.numbers_told_loop { start := 0#usize, «end» := i } story1.positions
    story1.hashes (alloc.vec.Vec.new Std.U64)

/-- [frazil_robust::case::{frazil_robust::case::Shadow}::add]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Shadow.add_loop.body
  (story1 : story.Story) (told : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : case.Shadow) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × case.Shadow)
    case.Shadow)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize told i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        story1.numbers i
    let i3 ← seed_engine.large.sub i1 i2
    let s ← seed_engine.large.Six.embed i3
    let v ← alloc.vec.Vec.push self.gaps s
    ok (cont (iter1, { self with gaps := v }))

/-- [frazil_robust::case::{frazil_robust::case::Shadow}::add]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Shadow.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Shadow)
  (story1 : story.Story) (told : Slice Std.U64) :
  Result case.Shadow
  := do
  loop
    (fun (iter1, self1) => case.Shadow.add_loop.body story1 told iter1 self1)
    (iter, self)

/-- [frazil_robust::case::{frazil_robust::case::Shadow}::add]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Shadow.add
  (self : case.Shadow) (p : (frazil.profile.Profile × story.Story))
  (b : story.Bunch) (weights : Slice seed_engine.large.Six)
  (p1 : ((Slice Std.U64) × Std.U64)) :
  Result case.Shadow
  := do
  let (p2, story1) := p
  let (told, «by») := p1
  let (self1, story2) ←
    if b.kind = story.KEYS
    then
      do
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) story1.shown { «end» := 32#usize }
      let k ← seed_engine.k.K.decode s
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) story1.shown { start := 32#usize }
      let k1 ← seed_engine.k.K.decode s1
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ k, k1 ]))
      let v ←
        alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
          self.right s2
      ok ({ self with right := v }, story1)
    else
      if b.kind = story.BODY
      then
        do
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            story1.numbers b.position
        let cell ← frazil.profile.Profile.first_cell p2 i
        let p3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            story.Position) story1.positions b.position
        let i1 ← p3.told.kept >>> cell
        let i2 ← lift (UScalar.cast .U64 i1)
        let i3 ← lift (i2 &&& 1#u64)
        let v ←
          alloc.vec.Vec.push self.right
            (Array.make 4#usize [ i3, 0#u64, 0#u64, 0#u64 ] : Array Std.U64
            4#usize)
        ok ({ self with right := v }, story1)
      else
        do
        let s ←
          if b.kind = story.MASK
          then
            do
            let s1 ← Slice.index_usize weights 0#usize
            let i ← Slice.index_usize told b.position
            let i1 ← seed_engine.large.mul «by» i
            let s2 ← seed_engine.large.Six.scale s1 i1
            let s3 ← seed_engine.large.Six.plus self.p s2
            ok { self with p := s3 }
          else ok self
        ok (s, story1)
  let i ← if b.kind = story.KEEPERS
          then ok b.end
          else ok 0#usize
  case.Shadow.add_loop { start := b.position, «end» := i } self1 story2 told

/-- [frazil_robust::case::{frazil_robust::case::Shadow}::add_all]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.Shadow.add_all_loop.body
  (bunches : Slice story.Bunch) (weights : Slice seed_engine.large.Six)
  («by» : Std.U64) (p : frazil.profile.Profile) (story1 : story.Story)
  (told : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : case.Shadow) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × case.Shadow ×
    Std.Usize) case.Shadow)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some b =>
    let b1 ← Slice.index_usize bunches b
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.large.Six)
        weights { start := «at» }
    let s1 := alloc.vec.Vec.deref told
    let self1 ← case.Shadow.add self (p, story1) b1 s (s1, «by»)
    let b2 ← Slice.index_usize bunches b
    let b3 ← Slice.index_usize bunches b
    let b4 ← story.over_p b3.kind
    let i ← lift (UScalar.cast_fromBool .Usize b4)
    let i1 ← b2.count * i
    let at1 ← «at» + i1
    ok (cont (iter1, self1, at1))

/-- [frazil_robust::case::{frazil_robust::case::Shadow}::add_all]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.Shadow.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : case.Shadow)
  (bunches : Slice story.Bunch) (weights : Slice seed_engine.large.Six)
  («by» : Std.U64) (p : frazil.profile.Profile) (story1 : story.Story)
  (told : alloc.vec.Vec Std.U64) («at» : Std.Usize) :
  Result case.Shadow
  := do
  loop
    (fun (iter1, self1, at1) => case.Shadow.add_all_loop.body bunches weights
      «by» p story1 told iter1 self1 at1)
    (iter, self, «at»)

/-- [frazil_robust::case::{frazil_robust::case::Shadow}::add_all]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.Shadow.add_all
  (self : case.Shadow) (p : (frazil.profile.Profile × story.Story))
  (bunches : Slice story.Bunch) (weights : Slice seed_engine.large.Six)
  («by» : Std.U64) :
  Result case.Shadow
  := do
  let (p1, story1) := p
  let told ← case.numbers_told story1
  let i := Slice.len bunches
  case.Shadow.add_all_loop { start := 0#usize, «end» := i } self bunches
    weights «by» p1 story1 told 0#usize

/-- [frazil_robust::case::sketched]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.sketched_loop0.body
  (sketches : story.Open) (iter : core.ops.range.Range Std.Usize)
  (k : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    (story.Open × seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sketches, k))
  | some o1 =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) sketches.k o1
    let k2 ← seed_engine.k.K.plus k k1
    ok (cont (iter1, k2))

/-- [frazil_robust::case::sketched]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.sketched_loop0
  (iter : core.ops.range.Range Std.Usize) (sketches : story.Open)
  (k : seed_engine.k.K) :
  Result (story.Open × seed_engine.k.K)
  := do
  loop
    (fun (iter1, k1) => case.sketched_loop0.body sketches iter1 k1)
    (iter, k)

/-- [frazil_robust::case::sketched]: loop body 1:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.sketched_loop1.body
  (v : alloc.vec.Vec seed_engine.large.Six) (j : Std.Usize)
  (others : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.large.Six) seed_engine.large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some o1 =>
    let i ← Slice.index_usize others o1
    if j < i
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.large.Six) v o1
      let p1 ← seed_engine.large.Six.plus p s
      ok (cont (iter1, p1))
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.large.Six) v o1
      let p1 ← seed_engine.large.Six.minus p s
      ok (cont (iter1, p1))

/-- [frazil_robust::case::sketched]: loop 1:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.sketched_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.large.Six) (j : Std.Usize)
  (p : seed_engine.large.Six) (others : Slice Std.Usize) :
  Result seed_engine.large.Six
  := do
  loop
    (fun (iter1, p1) => case.sketched_loop1.body v j others iter1 p1)
    (iter, p)

/-- [frazil_robust::case::sketched]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.sketched
  (sketches : story.Open) (p : ((Slice Std.Usize) × Std.Usize))
  (k : seed_engine.k.K) (p1 : seed_engine.large.Six) :
  Result (seed_engine.k.K × seed_engine.large.Six)
  := do
  let (others, j) := p
  let i := Slice.len others
  let (sketches1, k1) ←
    case.sketched_loop0 { start := 0#usize, «end» := i } sketches k
  let i1 := alloc.vec.Vec.len sketches1.p
  let p2 ←
    case.sketched_loop1 { start := 0#usize, «end» := i1 } sketches1.p j p1
      others
  ok (k1, p2)

/-- [frazil_robust::case::dispute]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.dispute
  (t : (frazil.key.Group × seed_engine.keys.Terms × Std.Usize))
  (p : (story.Story × story.Quarrel)) (sent : story.Open)
  (sketches : story.Open) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (group, terms, j) := t
  let (story1, q) := p
  let bunches ← story.Story.bunches story1 group q.height
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (story1.signers &&& i1)
  let others ← seed_engine.program.members i2
  let s := alloc.vec.Vec.deref bunches
  let counts ← story.counts s
  let i3 := alloc.vec.Vec.len sent.k
  let i4 := alloc.vec.Vec.len sent.p
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
      (Array.make 2#usize [ i3, i4 ]) counts
  let (sketches1, fits) ←
    if b
    then
      let i5 := alloc.vec.Vec.len sketches.k
      let i6 := alloc.vec.Vec.len others
      ok (sketches, decide (i5 = i6))
    else ok (sketches, false)
  if fits
  then
    let i5 := alloc.vec.Vec.len sketches1.p
    let i6 := alloc.vec.Vec.len others
    let i7 ← Array.index_usize counts 1#usize
    let i8 ← lift (UScalar.cast_fromBool .Usize (i7 > 0#usize))
    let i9 ← i6 * i8
    if i5 != i9
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let i10 ← story1.signers >>> j
      let i11 ← lift (i10 &&& 1#u32)
      if i11 = 0#u32
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let weights ← story.Quarrel.weights q counts
        let «by» ← seed_engine.large.lagrange story1.signers j
        let (k, minus) ← story.Open.under sent weights
        let s1 ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
        let s2 ← seed_engine.large.Six.minus s1 minus
        let s3 := alloc.vec.Vec.deref bunches
        let s4 := alloc.vec.Vec.deref weights.p
        let x ←
          case.Shadow.add_all
            {
              right := (alloc.vec.Vec.new seed_engine.k.K),
              gaps := (alloc.vec.Vec.new seed_engine.large.Six),
              p := s2
            } (group.profile, story1) s3 s4 «by»
        let s5 := alloc.vec.Vec.deref others
        let (k1, p1) ← case.sketched sketches1 (s5, j) k x.p
        let i12 := alloc.vec.Vec.len x.right
        let v ←
          alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
            seed_engine.k.K.ZERO i12
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array
            seed_engine.k.K 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let s6 ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
        let i13 := alloc.vec.Vec.len x.gaps
        let v1 ←
          alloc.vec.from_elem seed_engine.large.Six.Insts.CoreCloneClone s6 i13
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ p1 ] : Array
            seed_engine.large.Six 1#usize))
        let ret1 := alloc.slice.Slice.into_vec y1
        let s7 ← seed_engine.firm.account.sheet.Sheet.new terms j none
        let i14 ← Array.index_usize counts 1#usize
        let r ←
          case.both s7 (seed_engine.store.Data.K v, seed_engine.store.Data.K
            x.right, seed_engine.store.Data.K ret)
            (seed_engine.store.Data.Large v1, seed_engine.store.Data.Large
            x.gaps, seed_engine.store.Data.Large ret1) (i14 > 0#usize)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let y2 ←
            lift (Std.Array.to_slice (Array.make 1#usize [ case.DISPUTE ] :
              Array Std.U8 1#usize))
          let ret2 := alloc.slice.Slice.into_vec y2
          let v2 ← story.Story.encode story1 q
          let s8 := alloc.vec.Vec.deref v2
          let ret3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s8
          ok (core.result.Result.Ok (ret3, val))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
            (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- Trait implementation: [frazil_robust::case::{impl core::ops::drop::Drop for frazil_robust::case::Parts}]
    Source: 'frazil-robust/src/case.rs' -/
@[reducible]
def _root_.frazil_robust.case.Parts.Insts.CoreOpsDropDrop : core.ops.drop.Drop case.Parts := {
  drop := case.Parts.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::case::lanes]: loop body 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.case.lanes_loop.body
  (sums : Slice seed_engine.fq.F) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some s =>
    let f ← Slice.index_usize sums s
    let f1 ← seed_engine.fq.F.minus seed_engine.fq.F.ZERO f
    let rows1 ← alloc.vec.Vec.push rows f1
    ok (cont (iter1, rows1))

/-- [frazil_robust::case::lanes]: loop 0:
    Source: 'frazil-robust/src/case.rs' -/
@[rust_loop]
def _root_.frazil_robust.case.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice seed_engine.fq.F)
  (rows : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, rows1) => case.lanes_loop.body sums iter1 rows1)
    (iter, rows)

/-- [frazil_robust::case::lanes]:
    Source: 'frazil-robust/src/case.rs' -/
def _root_.frazil_robust.case.lanes
  (t : (frazil.key.Group × seed_engine.keys.Terms × Std.Usize))
  (story1 : story.Story) (p : (Std.Usize × (Slice Std.U8)))
  (sums : Slice seed_engine.fq.F) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (group, terms, j) := t
  let (position, late) := p
  let o ← story.Story.sent_under story1 position
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some d =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) story1.positions position
    let sheet ← seed_engine.firm.account.sheet.Sheet.new terms j none
    let (source, index) := p1.attempt
    let i := Slice.len late
    if i != 32#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let i1 := Slice.len sums
      let i2 ← frazil.profile.Profile.lanes group.profile
      if i1 != i2
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i3 := Slice.len sums
        let rows ←
          case.lanes_loop { start := 0#usize, «end» := i3 } sums
            (alloc.vec.Vec.new seed_engine.fq.F)
        let i4 := Slice.len sums
        let (r, sheet1) ←
          seed_engine.firm.account.sheet.Sheet.plain sheet
            seed_engine.program.Ring.F i4 (seed_engine.store.Data.F rows)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 ← lift (UScalar.cast .U8 index)
          let i6 ← lift (UScalar.cast .U8 position)
          let y ←
            lift (Std.Array.to_slice (Array.make 3#usize [ case.LANES, i5, i6 ]
              : Array Std.U8 3#usize))
          let ret := alloc.slice.Slice.into_vec y
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 48#usize)) story1.hashes position
          let s ← lift (Array.to_slice a)
          let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
          let s1 ← lift (Array.to_slice d)
          let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
          let ret3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 late
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              items.Source) story1.sources source
          let v ← seed_engine.firm.tally.Birth.encode s2.birth
          let s3 := alloc.vec.Vec.deref v
          let ret4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret3 s3
          ok (core.result.Result.Ok (ret4, sheet1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × seed_engine.firm.account.sheet.Sheet)
            (core.convert.FromSame seed_engine.Abort) residual

end frazil_robust
