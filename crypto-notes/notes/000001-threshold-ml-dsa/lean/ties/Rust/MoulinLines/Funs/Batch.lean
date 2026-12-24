-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Hash
import Rust.MoulinLines.Funs.Layout
import Rust.MoulinLines.Funs.Paley
import Rust.MoulinLines.Funs.Signs
import Rust.MoulinLines.Funs.Sums
import Rust.MoulinLines.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::batch::VERSION]
    Source: 'moulin/lines/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.batch.VERSION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8, 109#u8, 45#u8,
      108#u8, 105#u8, 110#u8, 101#u8, 115#u8, 45#u8, 49#u8
      ])

/-- [moulin_lines::batch::COIN_PRODUCTS]
    Source: 'moulin/lines/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.batch.COIN_PRODUCTS : Result Std.Usize := do
  let i ← Array.index_usize moulin_majority.coins.STEPS 0#usize
  let i1 ← Array.index_usize moulin_majority.coins.STEPS 1#usize
  let i2 ← i + i1
  let i3 ← Array.index_usize moulin_majority.coins.STEPS 2#usize
  let i4 ← i2 + i3
  let i5 ← Array.index_usize moulin_majority.coins.STEPS 3#usize
  let i6 ← i4 + i5
  let i7 ← Array.index_usize moulin_majority.coins.STEPS 4#usize
  let i8 ← i6 + i7
  let i9 ← Array.index_usize moulin_majority.coins.STEPS 5#usize
  i8 + i9

/-- [moulin_lines::batch::KEPT]
    Source: 'moulin/lines/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.batch.KEPT : Result Std.Usize := do
  let i ← moulin_majority.coins.TIED
  let i1 ← 2#usize * i
  moulin_core.ntt.N + i1

/-- [moulin_lines::batch::BIND_FIELD]
    Source: 'moulin/lines/src/batch.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.batch.BIND_FIELD : Std.Usize := 2#usize

/-- [moulin_lines::batch::PIECE_FIELD]
    Source: 'moulin/lines/src/batch.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.batch.PIECE_FIELD : Std.Usize := 4#usize

/-- [moulin_lines::batch::fits]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.fits (suite1 : suite.Suite) : Result Bool := do
  let p ← moulin_majority.suite.PARAMS
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64
      suite1.params.scales p.scales
  let scaled : Bool ←
    if b
    then
      do
      let p1 ← moulin_majority.suite.PARAMS
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
        suite1.params.lifts p1.lifts
    else ok false
  if suite1.params.id < 256#u32
  then
    let p1 ← moulin_majority.suite.PARAMS
    let b1 ←
      moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq
        suite1.params.key p1.key
    if b1
    then
      if scaled
      then
        let p2 ← moulin_majority.suite.PARAMS
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
          suite1.params.caps p2.caps
      else ok false
    else ok false
  else ok false

/-- [moulin_lines::batch::task]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.task
  (on : moulin_majority.committee.Shared) (set : Slice Std.U8)
  (suite1 : suite.Suite) :
  Result (Option moulin_majority.committee.Task)
  := do
  let b ← moulin_majority.committee.Committee.is_own on.committee
  if b
  then
    let b1 ← batch.fits suite1
    if b1
    then
      let o ←
        moulin_majority.committee.Task.sized on set suite1.profile.attempts
          0#usize 0#usize
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← suite1.profile.attempts / 4#usize
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 batch.VERSION
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) val.parts 0#usize
        let v1 := index_mut_back v
        let i1 ← lift (UScalar.cast .U8 suite1.params.id)
        let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v3 ← alloc.vec.Vec.push v1 v2
        ok (some
          { val with audits := i, params := suite1.params, parts := v3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          moulin_majority.committee.Task residual
    else ok none
  else ok none

/-- [moulin_lines::batch::read_task]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.read_task
  (bytes : Slice Std.U8) (on : moulin_majority.committee.Shared)
  (suite1 : suite.Suite) :
  Result (Option moulin_majority.committee.Task)
  := do
  let o ← moulin_core.hash.spans bytes 8#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) val 4#usize
    let s1 ← moulin_core.hash.Span.of s bytes
    let b ← core.slice.Slice.is_empty s1
    if b
    then ok none
    else
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val 4#usize
      let s3 ← moulin_core.hash.Span.of s2 bytes
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s3
          { start := 1#usize }
      let o1 ← batch.task on s4 suite1
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← moulin_majority.committee.Task.write val1
        let b1 ←
          alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
            core.cmp.PartialEqU8 v bytes
        if b1
        then ok (some val1)
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          moulin_majority.committee.Task residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      moulin_majority.committee.Task residual

/-- [moulin_lines::batch::admit]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.admit
  (share : moulin_majority.committee.Share) (bytes : Slice Std.U8)
  (suite1 : suite.Suite) (most : Std.Usize) :
  Result (core.result.Result moulin_majority.committee.Task
    moulin_majority.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) share.pair_keys
  let i := alloc.vec.Vec.len v
  let i1 ← moulin_majority.committee.Committee.n share.public.committee
  let i2 ← moulin_majority.committee.KEY * i1
  let r ← moulin_majority.require (i = i2) moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← batch.read_task bytes share.public suite1
    match o with
    | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
    | some task =>
      let i3 ← moulin_majority.group.Group.size task.group
      let r1 ← moulin_majority.require (i3 <= most) moulin_majority.Abort.Task
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok task)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_majority.committee.Task (core.convert.FromSame
          moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_majority.committee.Task (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_lines::batch::is_named]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.is_named
  (parts : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) (id : Std.U8) :
  Result Bool
  := do
  let i := Slice.len parts
  if i = count
  then
    let v ← Slice.index_usize parts 0#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) batch.VERSION ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    if b
    then
      let v1 ← Slice.index_usize parts 7#usize
      let i1 := alloc.vec.Vec.len v1
      if i1 = 1#usize
      then
        let v2 ← Slice.index_usize parts 7#usize
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
            0#usize
        ok (i2 = id)
      else ok false
    else ok false
  else ok false

/-- [moulin_lines::batch::is_under]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.is_under
  (task : moulin_majority.committee.Task) (suite1 : suite.Suite) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref task.parts
  let i ← lift (UScalar.cast_fromBool .Usize task.sealed)
  let i1 ← 8#usize + i
  let i2 ← lift (UScalar.cast .U8 suite1.params.id)
  let named ← batch.is_named s i1 i2
  let sized : Bool ←
    if task.attempts = suite1.profile.attempts
    then
      do
      let i3 ← suite1.profile.attempts / 4#usize
      if task.audits = i3
      then ok (task.group.k = 0#usize)
      else ok false
    else ok false
  if named
  then
    if sized
    then
      moulin_core.params.Params.Insts.CoreCmpPartialEqParams.eq task.params
        suite1.params
    else ok false
  else ok false

/-- [moulin_lines::batch::{impl moulin_majority::prepare::Program for moulin_lines::batch::Lines<A>}::outputs]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.Insts.Moulin_majorityPrepareProgram.outputs
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A) :
  Result moulin_majority.prepare.Outputs
  := do
  ok self.outputs

/-- [moulin_lines::batch::candidate]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.candidate
  {F : Type} (all : Slice F) (c : Std.Usize) : Result (Slice F) := do
  let b ← core.slice.Slice.is_empty all
  if b
  then ok all
  else
    let i ← moulin_core.dist.COORDINATES * c
    let i1 ← c + 1#usize
    let i2 ← moulin_core.dist.COORDINATES * i1
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice F)
      all { start := i, «end» := i2 }

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::keep]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.keep_loop.body
  (e : moulin_majority.prepare.Early) (v : alloc.vec.Vec moulin_core.field.Fq)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (v2 : alloc.vec.Vec moulin_core.field.Fp)
  (a : moulin_majority.rounding.Audit)
  (opened : alloc.vec.Vec moulin_core.field.Fp)
  (s : moulin_majority.engine.Sizes)
  (a1 : Array ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) 2#usize)
  (w : moulin_majority.coins.Work)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (i : Std.Usize) (o : Option moulin_majority.relations.Claim)
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec
  (moulin_majority.extension.Ext moulin_core.field.Fp 8#usize))) 2#usize)
  (s4 : moulin_core.secret.Secret (Array (moulin_majority.extension.Ext
  moulin_core.field.Fp 8#usize) 1#usize))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec (moulin_majority.extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a3 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (Option moulin_majority.prepare.Made)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option moulin_majority.prepare.Made))) (alloc.vec.Vec (Option
    moulin_majority.prepare.Made)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done v3)
  | some i1 =>
    let s6 := alloc.vec.Vec.deref opened
    let i2 ← 2#usize * i1
    let i3 ← 2#usize * i1
    let i4 ← i3 + 2#usize
    let c ← moulin_majority.coins.first_one s6 i2 i4
    let live ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        a.live i1
    let s7 := alloc.vec.Vec.deref v1
    let s8 ← batch.candidate s7 i1
    let told ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s8
    let i5 ← 2#usize * i1
    let i6 ← i5 + 2#usize
    if c = i6
    then let v4 ← alloc.vec.Vec.push v3 none
         ok (cont (iter1, v4))
    else
      let i7 ← moulin_core.fips.LEN_K
      let i8 ← i7 * i1
      let i9 ← i1 + 1#usize
      let i10 ← moulin_core.fips.LEN_K
      let i11 ← i10 * i9
      let s9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fq) v { start := i8, «end» := i11 }
      let v4 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s9
      let i12 ← moulin_core.dist.COORDINATES * live
      let s10 := alloc.vec.Vec.deref told
      let s11 ←
        moulin_majority.engine.Engine.unmasked
          {
            sizes := s,
            own := a1,
            work := w,
            plain_q := s1,
            kept := (s2, s3),
            next_kept := i,
            claim := o,
            folded := a2,
            z := s4,
            h := s5,
            fits := a3
          } i12 s10
      let i13 ← moulin_core.ntt.N * i1
      let i14 ← first + i13
      let i15 ← moulin_core.ntt.N * i1
      let i16 ← i1 + 1#usize
      let i17 ← moulin_core.ntt.N * i16
      let s12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v2 { start := i15, «end» := i17 }
      let s13 ←
        moulin_majority.engine.Engine.unmasked
          {
            sizes := s,
            own := a1,
            work := w,
            plain_q := s1,
            kept := (s2, s3),
            next_kept := i,
            claim := o,
            folded := a2,
            z := s4,
            h := s5,
            fits := a3
          } i14 s12
      let i18 ← moulin_core.ntt.N * e.task.attempts
      let i19 ← first + i18
      let i20 ← moulin_majority.coins.TIED
      let i21 ← i20 * c
      let i22 ← i19 + i21
      let i23 ← 2#usize * e.task.attempts
      let i24 ← moulin_majority.coins.TIED
      let i25 ← i24 * c
      let i26 ← i23 + i25
      let i27 ← 2#usize * e.task.attempts
      let i28 ← c + 1#usize
      let i29 ← moulin_majority.coins.TIED
      let i30 ← i29 * i28
      let i31 ← i27 + i30
      let s14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) opened { start := i26, «end» := i31 }
      let s15 ←
        moulin_majority.engine.Engine.unmasked
          {
            sizes := s,
            own := a1,
            work := w,
            plain_q := s1,
            kept := (s2, s3),
            next_kept := i,
            claim := o,
            folded := a2,
            z := s4,
            h := s5,
            fits := a3
          } i22 s14
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s3
      let s16 := alloc.vec.Vec.deref v5
      let s17 ← batch.candidate s16 live
      let v6 ←
        alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s17
      let s18 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
      let v7 ←
        alloc.vec.Vec.push v3 (some
          ({
             image := v4,
             told,
             nonce := s11,
             correlation := s13,
             coin := s15,
             mask_q := s18
           } : moulin_majority.prepare.Made))
      ok (cont (iter1, v7))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::keep]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.keep_loop
  (e : moulin_majority.prepare.Early) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fq)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (v2 : alloc.vec.Vec moulin_core.field.Fp)
  (v3 : alloc.vec.Vec (Option moulin_majority.prepare.Made))
  (a : moulin_majority.rounding.Audit)
  (opened : alloc.vec.Vec moulin_core.field.Fp)
  (s : moulin_majority.engine.Sizes)
  (a1 : Array ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) 2#usize)
  (w : moulin_majority.coins.Work)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (i : Std.Usize) (o : Option moulin_majority.relations.Claim)
  (a2 : Array (moulin_core.secret.Secret (alloc.vec.Vec
  (moulin_majority.extension.Ext moulin_core.field.Fp 8#usize))) 2#usize)
  (s4 : moulin_core.secret.Secret (Array (moulin_majority.extension.Ext
  moulin_core.field.Fp 8#usize) 1#usize))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec (moulin_majority.extension.Ext
  moulin_core.field.Fp 8#usize)))
  (a3 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize)
  (first : Std.Usize) :
  Result (alloc.vec.Vec (Option moulin_majority.prepare.Made))
  := do
  loop
    (fun (iter1, v4) => batch.Lines.keep_loop.body e v v1 v2 a opened s a1 w s1
      s2 s3 i o a2 s4 s5 a3 first iter1 v4)
    (iter, v3)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::keep]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.keep
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (landed : moulin_majority.wire.Landed) :
  Result ((core.result.Result Unit moulin_majority.Abort) × (batch.Lines A))
  := do
  let all ← moulin_majority.rounding.candidates e.task
  let opened ←
    moulin_majority.wire.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize 0#usize
  let i ← 2#usize * e.task.attempts
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) opened { «end» := i }
  let b ← moulin_majority.coins.are_bits s
  let r ← moulin_majority.require b moulin_majority.Abort.NoBit
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 := alloc.vec.Vec.deref opened
    let (_, engine) ← moulin_majority.engine.Engine.land self.engine s1
    let i1 ← all + 1#usize
    let first ← i1 * moulin_core.dist.COORDINATES
    let (s2, s3) := engine.kept
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s4 := alloc.vec.Vec.deref v
    let s5 ← batch.candidate s4 all
    let v1 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5
    let s6 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let v2 ←
      batch.Lines.keep_loop e { start := 0#usize, «end» := e.task.attempts }
        self.images self.nonces self.correlations self.outputs.attempts 
        e.audit opened engine.sizes engine.own engine.work engine.plain_q s2 s3
        engine.next_kept engine.claim engine.folded engine.z engine.h
        engine.fits first
    ok (core.result.Result.Ok (),
      {
        self
          with
          engine, outputs := { self.outputs with mask := s6, attempts := v2 }
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::pieces]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.pieces_loop.body
  {A : Type} (self : batch.Lines A) (a : Array Std.U8 64#usize)
  (landed : moulin_majority.wire.Landed) (group : moulin_majority.group.Group)
  (dealers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coin : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (core.result.Result (alloc.vec.Vec Std.U8) moulin_majority.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok coin))
  | some d =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers d
    let piece ← moulin_majority.wire.Landed.entry landed batch.PIECE_FIELD i
    let i1 ← hash.BIND_BYTES * d
    let i2 ← d + 1#usize
    let i3 ← hash.BIND_BYTES * i2
    let due ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.binds { start := i1, «end» := i3 }
    let s ← lift (Array.to_slice a)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers d
    let a1 ← moulin_majority.group.Group.number group i4
    let v ← hash.bind s a1 piece
    let b ←
      alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
        core.cmp.PartialEqU8 v due
    let r ← moulin_majority.require b moulin_majority.Abort.Inconsistent
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let coin1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 coin piece
      ok (cont (iter1, coin1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_majority.Abort)
          residual
      ok (done r1)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::pieces]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.pieces_loop
  {A : Type} (iter : core.ops.range.Range Std.Usize) (self : batch.Lines A)
  (a : Array Std.U8 64#usize) (landed : moulin_majority.wire.Landed)
  (group : moulin_majority.group.Group) (coin : alloc.vec.Vec Std.U8)
  (dealers : alloc.vec.Vec Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) moulin_majority.Abort)
  := do
  loop
    (fun (iter1, coin1) => batch.Lines.pieces_loop.body self a landed group
      dealers iter1 coin1)
    (iter, coin)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::pieces]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.pieces
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (landed : moulin_majority.wire.Landed) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) moulin_majority.Abort)
  := do
  let dealers ← moulin_majority.group.Group.dealers e.ch.group
  let i := alloc.vec.Vec.len dealers
  batch.Lines.pieces_loop { start := 0#usize, «end» := i } self e.ch.session
    landed e.ch.group (alloc.vec.Vec.new Std.U8) dealers

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.tie_loop0.body
  {A : Type} (iter : core.ops.range.Range Std.Usize) (self : batch.Lines A) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (batch.Lines A))
    (batch.Lines A))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let f ← moulin_majority.coins.Coins.in_range self.coins c
    let r ←
      moulin_majority.relations.Relations.close self.engine.work.relations f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1,
      {
        self
          with
          engine :=
            { self.engine with work := { self.engine.work with relations := r }
            }
      }))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.tie_loop0
  {A : Type} (iter : core.ops.range.Range Std.Usize) (self : batch.Lines A) :
  Result (batch.Lines A)
  := do
  loop
    (fun (iter1, self1) => batch.Lines.tie_loop0.body iter1 self1)
    (iter, self)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]: loop body 2:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.tie_loop1_loop0.body
  (tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.engine.Engine) moulin_majority.engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some j =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) tied
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v j
    let e1 ← moulin_majority.engine.Engine.tie e f
    ok (cont (iter1, e1))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]: loop 2:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.tie_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine)
  (tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result moulin_majority.engine.Engine
  := do
  loop
    (fun (iter1, e1) => batch.Lines.tie_loop1_loop0.body tied iter1 e1)
    (iter, e)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]: loop body 1:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.tie_loop1.body
  {A : Type} (iter : core.ops.range.Range Std.Usize) (self : batch.Lines A) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (batch.Lines A))
    (batch.Lines A))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let tied ← moulin_majority.coins.Coins.tied self.coins c
    let i ← moulin_majority.coins.TIED
    let e ←
      batch.Lines.tie_loop1_loop0 { start := 0#usize, «end» := i } self.engine
        tied
    ok (cont (iter1, { self with engine := e }))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]: loop 1:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.tie_loop1
  {A : Type} (iter : core.ops.range.Range Std.Usize) (self : batch.Lines A) :
  Result (batch.Lines A)
  := do
  loop
    (fun (iter1, self1) => batch.Lines.tie_loop1.body iter1 self1)
    (iter, self)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::tie]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.tie
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (k : Std.Usize) :
  Result (batch.Lines A)
  := do
  let i ← 2#usize * k
  let self1 ← batch.Lines.tie_loop0 { start := 0#usize, «end» := i } self
  let i1 ← 2#usize * k
  let self2 ← batch.Lines.tie_loop1 { start := 0#usize, «end» := i1 } self1
  let c ← moulin_majority.coins.Coins.Insts.CoreDefaultDefault.default
  ok { self2 with coins := c }

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::correlate]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.correlate_loop.body
  (p : moulin_core.params.Params)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.engine.Engine) moulin_majority.engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some n =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
    let s := alloc.vec.Vec.deref v
    let i ← n / moulin_core.ntt.N
    let s1 ← batch.candidate s i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mask
    let s2 := alloc.vec.Vec.deref v1
    let i1 ← n % moulin_core.ntt.N
    let r ← moulin_majority.plain.correlation e.work.relations p s1 s2 i1
    let e1 ←
      moulin_majority.engine.Engine.tie
        { e with work := { e.work with relations := r } }
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, e1))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::correlate]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.correlate_loop
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine)
  (p : moulin_core.params.Params)
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result moulin_majority.engine.Engine
  := do
  loop
    (fun (iter1, e1) => batch.Lines.correlate_loop.body p mask slots iter1 e1)
    (iter, e)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::correlate]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.correlate
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (nonces : Slice moulin_core.field.Fp) :
  Result (batch.Lines A)
  := do
  let (s, _) := self.engine.kept
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s1 := alloc.vec.Vec.deref v
  let i ← moulin_majority.rounding.candidates e.task
  let s2 ← batch.candidate s1 i
  let v1 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
  let mask ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone nonces
  let slots ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mask
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s4 ← moulin_core.ntt.forward_each s3
  let (v4, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) slots
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let s6 ← moulin_core.ntt.forward_each s5
  let i1 := Slice.len nonces
  let i2 ← i1 / moulin_core.dist.COORDINATES
  let i3 ← moulin_core.ntt.N * i2
  let v5 := deref_mut_back3 s6
  let slots1 := deref_mut_back2 v5
  let v6 := deref_mut_back1 s4
  let mask1 := deref_mut_back v6
  let e1 ←
    batch.Lines.correlate_loop { start := 0#usize, «end» := i3 } self.engine
      e.params mask1 slots1
  ok { self with engine := e1 }

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::nonces]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.impl.nonces_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (e : moulin_majority.prepare.Early)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e1 : moulin_majority.engine.Engine)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.engine.Engine) moulin_majority.engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e1)
  | some v =>
    let (s1, _) := e1.kept
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let i ← v / moulin_core.dist.COORDINATES
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        e.audit.live i
    let i2 ← moulin_core.dist.COORDINATES * i1
    let i3 ← v % moulin_core.dist.COORDINATES
    let i4 ← i2 + i3
    let mask ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i4
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 v
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) mixed
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 v
    let r ← moulin_majority.relations.Relations.product e1.work.relations f f1
    let r1 ←
      moulin_majority.relations.Relations.close r moulin_core.field.Fp.ZERO
        mask
    ok (cont (iter1, { e1 with work := { e1.work with relations := r1 } }))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::nonces]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.impl.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (e1 : moulin_majority.prepare.Early)
  (mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result moulin_majority.engine.Engine
  := do
  loop
    (fun (iter1, e2) => batch.Lines.impl.nonces_loop.body s e1 mixed iter1 e2)
    (iter, e)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::nonces]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.impl.nonces
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (entries : Slice moulin_core.field.Fp) :
  Result (batch.Lines A)
  := do
  let i := Slice.len entries
  let p ← paley.Paley.new i
  let mixed ← paley.Paley.apply p entries
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.signs
  let i1 := alloc.vec.Vec.len v
  let e1 ←
    batch.Lines.impl.nonces_loop { start := 0#usize, «end» := i1 } self.engine
      self.signs e mixed
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  ok { self with engine := e1, signs := s }

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::entries]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.entries_loop.body
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_majority.engine.Engine) moulin_majority.engine.Engine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some l =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) short
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v l
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) long
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 l
    let w ← moulin_majority.coins.Work.times e.work f f1
    ok (cont (iter1, { e with work := w }))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::entries]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.entries_loop
  (iter : core.ops.range.Range Std.Usize) (e : moulin_majority.engine.Engine)
  (short : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (long : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result moulin_majority.engine.Engine
  := do
  loop
    (fun (iter1, e1) => batch.Lines.entries_loop.body short long iter1 e1)
    (iter, e)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::entries]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.entries
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (coin : Slice Std.U8) :
  Result (batch.Lines A)
  := do
  let s ← suiteAcceptedInst.SUITE
  let s1 ← lift (Array.to_slice e.ch.session)
  let «public» ← signs.expand s.profile s1 coin
  let s2 := alloc.vec.Vec.deref «public»
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.signs
  let s3 := alloc.vec.Vec.deref v
  let (short, long) ← sums.factors s.profile s2 s3
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) short
  let i := alloc.vec.Vec.len v1
  let e1 ←
    batch.Lines.entries_loop { start := 0#usize, «end» := i } self.engine short
      long
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.signs
  let i1 ← layout.Profile.outer s.profile
  let i2 ← layout.Profile.signs s.profile
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v2 { start := i1, «end» := i2 }
  let v3 ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s4
  let s5 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
  ok { self with engine := e1, signs := s5 }

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::program]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.program
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (landed : moulin_majority.wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec moulin_majority.wire.Field) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
    moulin_majority.Abort) × (batch.Lines A))
  := do
  let step ← e.ch.round - 5#usize
  let opened ←
    moulin_majority.wire.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize 0#usize
  let i := alloc.vec.Vec.len opened
  let i1 ← Array.index_usize moulin_majority.coins.STEPS step
  let i2 ← i1 * e.task.attempts
  let lead ← i - i2
  let s := alloc.vec.Vec.deref opened
  let (out, e1) ← moulin_majority.engine.Engine.land self.engine s
  if step = 0#usize
  then
    let r ←
      batch.Lines.pieces suiteAcceptedInst { self with engine := e1 } e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        moulin_majority.wire.Landed.values
          moulin_core.field.Fq.Insts.Moulin_coreFieldScalar landed 3#usize
          0#usize
      let b ← moulin_majority.engine.Engine.deals_in e1
      let self1 ←
        if b
        then
          do
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              moulin_core.field.Fp) v1 { start := lead }
          let c ← moulin_majority.coins.Coins.land self.coins step s1
          let self2 ←
            if step = 0#usize
            then
              let s2 := alloc.vec.Vec.deref val
              batch.Lines.entries suiteAcceptedInst
                { self with engine := e1, coins := c, images := v } e s2
            else
              if step = 1#usize
              then
                do
                let v2 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
                let s2 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice
                    moulin_core.field.Fp) v2 { «end» := lead }
                batch.Lines.impl.nonces suiteAcceptedInst
                  { self with engine := e1, coins := c, images := v } e s2
              else
                if step = 2#usize
                then
                  do
                  let v2 ←
                    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
                  let s2 ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice
                      moulin_core.field.Fp) v2 { «end» := lead }
                  batch.Lines.correlate suiteAcceptedInst
                    { self with engine := e1, coins := c, images := v } e s2
                else ok { self with engine := e1, coins := c, images := v }
          if step < 5#usize
          then
            let i3 ← step + 1#usize
            let w ←
              moulin_majority.coins.Coins.open self2.coins i3 self2.engine.work
            ok { self2 with engine := { self2.engine with work := w } }
          else batch.Lines.tie suiteAcceptedInst self2 e.task.attempts
        else ok { self with engine := e1, images := v }
      let s1 ← suiteAcceptedInst.SUITE
      let i3 ← layout.Profile.lines s1.profile
      let i4 ← moulin_core.dist.COORDINATES * e.task.attempts
      let i5 ← moulin_core.ntt.N * e.task.attempts
      let own ←
        Array.index_usize
          (Array.make 6#usize [ i3, i4, i5, 0#usize, 0#usize, 0#usize ]) step
      let i6 ← Array.index_usize moulin_majority.coins.STEPS 1#usize
      let i7 ← Array.index_usize moulin_majority.coins.STEPS 2#usize
      let i8 ← Array.index_usize moulin_majority.coins.STEPS 3#usize
      let i9 ← Array.index_usize moulin_majority.coins.STEPS 4#usize
      let i10 ← Array.index_usize moulin_majority.coins.STEPS 5#usize
      let i11 ← moulin_majority.coins.TIED
      let i12 ← 2#usize * i11
      let i13 ← 2#usize + i12
      let coins ←
        Array.index_usize (Array.make 6#usize [ i6, i7, i8, i9, i10, i13 ])
          step
      let i14 ← coins * e.task.attempts
      let i15 ← own + i14
      let (p, e2) ← moulin_majority.engine.Engine.open self1.engine e.ch i15
      ok (core.result.Result.Ok p, { self1 with engine := e2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, { self with engine := e1 })
  else
    let (e2, v, v1) ←
      if step = 2#usize
      then
        do
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            moulin_core.field.Fp) opened { «end» := lead }
        let v2 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s1
        ok (e1, v2, self.correlations)
      else
        do
        let v2 ←
          if step = 3#usize
          then
            do
            let s1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                moulin_core.field.Fp) opened { «end» := lead }
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              s1
          else ok self.correlations
        ok (e1, self.nonces, v2)
    let b ← moulin_majority.engine.Engine.deals_in e2
    let self1 ←
      if b
      then
        do
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            moulin_core.field.Fp) v2 { start := lead }
        let c ← moulin_majority.coins.Coins.land self.coins step s1
        let self2 ←
          if step = 0#usize
          then
            let s2 := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
            batch.Lines.entries suiteAcceptedInst
              {
                self
                  with
                  engine := e2, coins := c, nonces := v, correlations := v1
              } e s2
          else
            if step = 1#usize
            then
              do
              let v3 ←
                moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                  (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                  moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
              let s2 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice
                  moulin_core.field.Fp) v3 { «end» := lead }
              batch.Lines.impl.nonces suiteAcceptedInst
                {
                  self
                    with
                    engine := e2, coins := c, nonces := v, correlations := v1
                } e s2
            else
              if step = 2#usize
              then
                do
                let v3 ←
                  moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                    (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
                let s2 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice
                    moulin_core.field.Fp) v3 { «end» := lead }
                batch.Lines.correlate suiteAcceptedInst
                  {
                    self
                      with
                      engine := e2, coins := c, nonces := v, correlations := v1
                  } e s2
              else
                ok
                  {
                    self
                      with
                      engine := e2, coins := c, nonces := v, correlations := v1
                  }
        if step < 5#usize
        then
          let i3 ← step + 1#usize
          let w ←
            moulin_majority.coins.Coins.open self2.coins i3 self2.engine.work
          ok { self2 with engine := { self2.engine with work := w } }
        else batch.Lines.tie suiteAcceptedInst self2 e.task.attempts
      else ok { self with engine := e2, nonces := v, correlations := v1 }
    let s1 ← suiteAcceptedInst.SUITE
    let i3 ← layout.Profile.lines s1.profile
    let i4 ← moulin_core.dist.COORDINATES * e.task.attempts
    let i5 ← moulin_core.ntt.N * e.task.attempts
    let own ←
      Array.index_usize
        (Array.make 6#usize [ i3, i4, i5, 0#usize, 0#usize, 0#usize ]) step
    let i6 ← Array.index_usize moulin_majority.coins.STEPS 1#usize
    let i7 ← Array.index_usize moulin_majority.coins.STEPS 2#usize
    let i8 ← Array.index_usize moulin_majority.coins.STEPS 3#usize
    let i9 ← Array.index_usize moulin_majority.coins.STEPS 4#usize
    let i10 ← Array.index_usize moulin_majority.coins.STEPS 5#usize
    let i11 ← moulin_majority.coins.TIED
    let i12 ← 2#usize * i11
    let i13 ← 2#usize + i12
    let coins ←
      Array.index_usize (Array.make 6#usize [ i6, i7, i8, i9, i10, i13 ]) step
    let i14 ← coins * e.task.attempts
    let i15 ← own + i14
    let (p, e3) ← moulin_majority.engine.Engine.open self1.engine e.ch i15
    ok (core.result.Result.Ok p, { self1 with engine := e3 })

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::fourth]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.fourth
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (landed : moulin_majority.wire.Landed) :
  Result ((core.result.Result ((alloc.vec.Vec moulin_majority.wire.Field) ×
    (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
    moulin_majority.Abort) × (batch.Lines A))
  := do
  let (r, e1) ← moulin_majority.engine.Engine.signs self.engine landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let i := alloc.vec.Vec.len v
    let s ← suiteAcceptedInst.SUITE
    let i1 ← layout.Profile.signs s.profile
    let block ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) val
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) v1 { start := block }
    let s2 ← moulin_majority.engine.bits s1
    let s3 ← suiteAcceptedInst.SUITE
    let c ← moulin_majority.coins.Coins.under s2 s3.thresholds
    let w ← moulin_majority.coins.Coins.open c 0#usize e1.work
    let i2 ← Array.index_usize moulin_majority.coins.STEPS 0#usize
    let i3 ← i2 * e.task.attempts
    let (message, e2) ←
      moulin_majority.engine.Engine.open { e1 with work := w } e.ch i3
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
    let s4 := alloc.vec.Vec.deref v2
    let (s5, s6) := e2.kept
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
    let s7 := alloc.vec.Vec.deref v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s6
    let s8 := alloc.vec.Vec.deref v4
    let (v5, v6) ←
      moulin_majority.rounding.Audit.answer e.audit e.ch e.params s4 s7 s8
        message
    let s9 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
    let i4 ← moulin_core.fips.LEN_K
    let i5 ← i4 * e.task.attempts
    let v7 ← moulin_core.pack.Vector.values_q i5
    let s10 ← lift (Array.to_slice (Array.make 1#usize [ v7 ]))
    let f ←
      moulin_majority.wire.Field.plain e.ch.group
        moulin_majority.wire.Route.Word s9 s10
    let v8 ← alloc.vec.Vec.push v5 f
    let s11 ← moulin_majority.channel.empty
    let v9 ← alloc.vec.Vec.push v6 s11
    let v10 ← moulin_core.pack.Vector.bytes hash.PIECE_BYTES
    let s12 ← lift (Array.to_slice (Array.make 1#usize [ v10 ]))
    let f1 ← moulin_majority.engine.coin_field e.ch s12
    let v11 ← alloc.vec.Vec.push v8 f1
    let s13 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let (s14, s15) := core.mem.replace self.piece s13
    let v12 ← alloc.vec.Vec.push v9 s14
    ok (core.result.Result.Ok (v11, v12),
      { self with engine := e2, signs := val, coins := c, piece := s15 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
        (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, { self with engine := e1 })

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::third]: loop body 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.batch.Lines.third_loop.body
  {A : Type} (landed : moulin_majority.wire.Landed)
  (dealers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Lines A) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (batch.Lines A))
    (batch.Lines A))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some d =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        dealers d
    let s ← moulin_majority.wire.Landed.entry landed batch.BIND_FIELD i
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.binds s
    ok (cont (iter1, { self with binds := v }))

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::third]: loop 0:
    Source: 'moulin/lines/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_lines.batch.Lines.third_loop
  {A : Type} (iter : core.ops.range.Range Std.Usize) (self : batch.Lines A)
  (landed : moulin_majority.wire.Landed) (dealers : alloc.vec.Vec Std.Usize) :
  Result (batch.Lines A)
  := do
  loop
    (fun (iter1, self1) => batch.Lines.third_loop.body landed dealers iter1
      self1)
    (iter, self)

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::third]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.third
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (landed : moulin_majority.wire.Landed) :
  Result (((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × (batch.Lines A))
  := do
  let dealers ← moulin_majority.group.Group.dealers e.ch.group
  let i := alloc.vec.Vec.len dealers
  let self1 ←
    batch.Lines.third_loop { start := 0#usize, «end» := i } self landed dealers
  let ((fields, entries), e1) ←
    moulin_majority.engine.Engine.squares self1.engine e.ch landed
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
  let s := alloc.vec.Vec.deref v
  let (s1, s2) := e1.kept
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let s3 := alloc.vec.Vec.deref v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s4 := alloc.vec.Vec.deref v2
  let i1 ← moulin_majority.rounding.candidates e.task
  let (field, entry) ←
    moulin_majority.rounding.Dithers.round e.dithers e.ch e.params s s3 s4 i1
  let fields1 ← alloc.vec.Vec.push fields field
  let entries1 ← alloc.vec.Vec.push entries entry
  let s5 ← lift (Array.to_slice (Std.Array.empty Std.Usize))
  let v3 ← moulin_core.pack.Vector.bytes 64#usize
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ v3 ]))
  let f ←
    moulin_majority.wire.Field.plain e.ch.group moulin_majority.wire.Route.Word
      s5 s6
  let fields2 ← alloc.vec.Vec.push fields1 f
  let s7 ← moulin_majority.channel.empty
  let entries2 ← alloc.vec.Vec.push entries1 s7
  ok ((fields2, entries2), { self1 with engine := e1 })

/-- [moulin_lines::batch::{moulin_lines::batch::Lines<A>}::second]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.second
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) :
  Result (((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) × (batch.Lines A))
  := do
  let ((fields, entries), e1) ←
    moulin_majority.engine.Engine.deal self.engine e.ch
  let bound ← moulin_majority.channel.empty
  let v ← moulin_majority.group.Group.dealers e.ch.group
  let s := alloc.vec.Vec.deref v
  let b ← moulin_majority.group.has s e.ch.me
  let (s1, bound1) ←
    if b
    then
      do
      let s2 ← lift (Array.to_slice e.ch.session)
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) e.seeds
      let s3 := alloc.vec.Vec.deref v1
      let s4 ← hash.piece s2 s3
      let s5 ← lift (Array.to_slice e.ch.session)
      let a ← moulin_majority.group.Group.number e.ch.group e.ch.me
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) s4
      let s6 := alloc.vec.Vec.deref v2
      let v3 ← hash.bind s5 a s6
      let bound2 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v3
      ok (s4, bound2)
    else ok (self.piece, bound)
  let v1 ← moulin_majority.group.Group.dealers e.ch.group
  let s2 := alloc.vec.Vec.deref v1
  let v2 ← moulin_core.pack.Vector.bytes hash.BIND_BYTES
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ v2 ]))
  let f ←
    moulin_majority.wire.Field.plain e.ch.group moulin_majority.wire.Route.List
      s2 s3
  let fields1 ← alloc.vec.Vec.push fields f
  let entries1 ← alloc.vec.Vec.push entries bound1
  ok ((fields1, entries1), { self with engine := e1, piece := s1 })

/-- [moulin_lines::batch::{impl moulin_majority::prepare::Program for moulin_lines::batch::Lines<A>}::step]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.Insts.Moulin_majorityPrepareProgram.step
  {A : Type} (suiteAcceptedInst : suite.Accepted A) (self : batch.Lines A)
  (e : moulin_majority.prepare.Early) (landed : moulin_majority.wire.Landed) :
  Result ((core.result.Result (Option ((alloc.vec.Vec
    moulin_majority.wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8))))) moulin_majority.Abort) × (batch.Lines A))
  := do
  match e.ch.round.val with
  | 2 =>
    let s ← suiteAcceptedInst.SUITE
    let b ← batch.is_under e.task s
    let r ← moulin_majority.require b moulin_majority.Abort.Task
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (p, self1) ← batch.Lines.second suiteAcceptedInst self e
      ok (core.result.Result.Ok (some p), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, self)
  | 3 =>
    let (p, self1) ← batch.Lines.third suiteAcceptedInst self e landed
    ok (core.result.Result.Ok (some p), self1)
  | 4 =>
    let (r, self1) ← batch.Lines.fourth suiteAcceptedInst self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, self1)
  | 11 =>
    let (r, self1) ← batch.Lines.keep suiteAcceptedInst self e landed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let p ← moulin_majority.engine.Engine.check_start self1.engine e.ch
      ok (core.result.Result.Ok (some p), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option ((alloc.vec.Vec moulin_majority.wire.Field) × (alloc.vec.Vec
          (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1, self1)
  | _ =>
    if 5#usize <= e.ch.round
    then
      if e.ch.round <= 10#usize
      then
        let (r, self1) ← batch.Lines.program suiteAcceptedInst self e landed
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (some val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option ((alloc.vec.Vec moulin_majority.wire.Field) ×
              (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
              Std.U8))))) (core.convert.FromSame moulin_majority.Abort)
              residual
          ok (r1, self1)
      else
        let i ← e.ch.round - 11#usize
        let (r, e1) ←
          moulin_majority.engine.Engine.check self.engine e.ch landed i
        ok (r, { self with engine := e1 })
    else
      let i ← e.ch.round - 11#usize
      let (r, e1) ←
        moulin_majority.engine.Engine.check self.engine e.ch landed i
      ok (r, { self with engine := e1 })

/-- [moulin_lines::batch::sizes]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.sizes
  (suite1 : suite.Suite) (task : moulin_majority.committee.Task) :
  Result moulin_majority.engine.Sizes
  := do
  let all ← moulin_majority.rounding.candidates task
  let lines ← layout.Profile.lines suite1.profile
  let i ← layout.Profile.signs suite1.profile
  let i1 ← moulin_majority.coins.COIN_BITS * task.attempts
  let signs1 ← i + i1
  let i2 ← all + 1#usize
  let first ← i2 * moulin_core.dist.COORDINATES
  let i3 ← batch.COIN_PRODUCTS
  let i4 ← i3 * task.attempts
  let i5 ← lines + i4
  let i6 ← batch.KEPT
  let i7 ← i6 * task.attempts
  let i8 ← first + i7
  let i9 ← moulin_core.dist.COORDINATES * all
  let i10 ← signs1 + lines
  let i11 ← 2#usize * moulin_core.dist.COORDINATES
  let i12 ← batch.COIN_PRODUCTS
  let i13 ← i11 + i12
  let i14 ← i13 * task.attempts
  let i15 ← i10 + i14
  ok
    {
      signs := signs1,
      masks := i5,
      kept := (Array.make 2#usize [ i8, i9 ]),
      first,
      products := i15
    }

/-- [moulin_lines::batch::{impl moulin_majority::prepare::Program for moulin_lines::batch::Lines<A>}::new]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.Lines.Insts.Moulin_majorityPrepareProgram.new
  {A : Type} (suiteAcceptedInst : suite.Accepted A)
  (task : moulin_majority.committee.Task) :
  Result (batch.Lines A)
  := do
  let s ← suiteAcceptedInst.SUITE
  let s1 ← batch.sizes s task
  let e ← moulin_majority.engine.Engine.new s1
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let c ← moulin_majority.coins.Coins.Insts.CoreDefaultDefault.default
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let o ← moulin_majority.prepare.Outputs.Insts.CoreDefaultDefault.default
  ok
    {
      accepted := (),
      engine := e,
      signs := s2,
      coins := c,
      images := (alloc.vec.Vec.new moulin_core.field.Fq),
      nonces := (alloc.vec.Vec.new moulin_core.field.Fp),
      correlations := (alloc.vec.Vec.new moulin_core.field.Fp),
      piece := s3,
      binds := (alloc.vec.Vec.new Std.U8),
      outputs := o
    }

/-- Trait implementation: [moulin_lines::batch::{impl moulin_majority::prepare::Program for moulin_lines::batch::Lines<A>}]
    Source: 'moulin/lines/src/batch.rs' -/
@[reducible]
def _root_.moulin_lines.batch.Lines.Insts.Moulin_majorityPrepareProgram {A : Type}
  (suiteAcceptedInst : suite.Accepted A) : moulin_majority.prepare.Program
  (batch.Lines A) := {
  new := batch.Lines.Insts.Moulin_majorityPrepareProgram.new suiteAcceptedInst
  step := batch.Lines.Insts.Moulin_majorityPrepareProgram.step
    suiteAcceptedInst
  outputs := batch.Lines.Insts.Moulin_majorityPrepareProgram.outputs
    suiteAcceptedInst
}

/-- [moulin_lines::batch::start_unsealed]:
    Source: 'moulin/lines/src/batch.rs' -/
def _root_.moulin_lines.batch.start_unsealed
  {A : Type} (suiteAcceptedInst : suite.Accepted A)
  (share : moulin_majority.committee.Share) (task : Slice Std.U8)
  (seed : Array Std.U8 64#usize) (most : Std.Usize) :
  Result (core.result.Result ((moulin_majority.prepare.Prepare (batch.Lines A))
    × (alloc.vec.Vec Std.U8)) moulin_majority.Abort)
  := do
  let s ← suiteAcceptedInst.SUITE
  let r ← batch.admit share task s most
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    moulin_majority.prepare.Prepare.start_on
      (batch.Lines.Insts.Moulin_majorityPrepareProgram suiteAcceptedInst) share
      val seed
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_majority.prepare.Prepare (batch.Lines A)) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame moulin_majority.Abort) residual

end moulin_lines
