-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajoritySealed.Types
import Rust.MoulinCore.Models.Hash
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : moulin_majority.Ext]

/-- Trait implementation: [core::option::{impl core::clone::Clone for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.moulin_majority.core.option.Option.Insts.CoreCloneClone {T : Type} (cloneCloneInst :
  core.clone.Clone T) : core.clone.Clone (Option T) := {
  clone := core.option.Option.Insts.CoreCloneClone.clone cloneCloneInst
}

/-- [moulin_majority::sealed::coins]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.coins
  (secret : Slice Std.U8) (task : Slice Std.U8) («from» : Array Std.U8 2#usize)
  («to» : Array Std.U8 2#usize) (key1 : Slice Std.U8) :
  Result (moulin_core.secret.Secret (Array Std.U8 32#usize))
  := do
  let s ← lift (Array.to_slice «from»)
  let s1 ← lift (Array.to_slice «to»)
  let s2 ← lift (Array.to_slice (Array.make 4#usize [ task, s, s1, key1 ]))
  let s3 ← moulin_core.hash.prf secret suite.SEALED_COINS s2
  let (a, _) ← moulin_core.hash.Stream.bytes 32#usize s3
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::sealed]: loop body 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.pairs.Greeting.sealed_loop0.body
  (old : committee.Committee) (new : committee.Committee) (joins : Bool)
  (group1 : group.Group) (own : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (group.Group × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group1, me))
  | some i =>
    let i1 := alloc.vec.Vec.len group1.old
    if (i >= i1) = joins
    then
      let new1 ← if i >= i1
                 then ok new
                 else ok old
      let i2 ← group.Group.point group1 i
      let s ← committee.Committee.key new1 i2
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          own ()
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      if b
      then ok (cont (iter1, i))
      else ok (cont (iter1, me))
    else ok (cont (iter1, me))

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::sealed]: loop 0:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop]
def _root_.moulin_majority.pairs.Greeting.sealed_loop0
  (iter : core.ops.range.Range Std.Usize) (old : committee.Committee)
  (new : committee.Committee) (joins : Bool) (group1 : group.Group)
  (own : alloc.vec.Vec Std.U8) (me : Std.Usize) :
  Result (group.Group × Std.Usize)
  := do
  loop
    (fun (iter1, me1) => pairs.Greeting.sealed_loop0.body old new joins group1
      own iter1 me1)
    (iter, me)

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::sealed]: loop body 1:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.pairs.Greeting.sealed_loop1.body
  (old : committee.Committee) (new : committee.Committee) (draw : Slice Std.U8)
  (group1 : group.Group) (me : Std.Usize) («to» : alloc.vec.Vec Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (greeting : pairs.Greeting) (valid : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pairs.Greeting ×
    Bool) (group.Group × pairs.Greeting × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group1, greeting, valid))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» k
    let i1 := alloc.vec.Vec.len group1.old
    let old1 ← if i < i1
               then ok old
               else ok new
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» k
    let i3 ← group.Group.point group1 i2
    let key1 ← committee.Committee.key old1 i3
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) draw
        { start := committee.KEY }
    let s1 := alloc.vec.Vec.deref bytes
    let a ← group.Group.number group1 me
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «to» k
    let a1 ← group.Group.number group1 i4
    let coins1 ← sealed.coins s s1 a a1 key1
    if valid
    then
      let a2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins1
      let (valid1, v, s2) ←
        pairs.encapsulate key1 a2 greeting.sent greeting.secrets
      ok (cont (iter1, { greeting with sent := v, secrets := s2 }, valid1))
    else ok (cont (iter1, greeting, false))

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::sealed]: loop 1:
    Source: 'moulin/majority/src/pairs.rs' -/
@[rust_loop]
def _root_.moulin_majority.pairs.Greeting.sealed_loop1
  (iter : core.ops.range.Range Std.Usize) (old : committee.Committee)
  (new : committee.Committee) (draw : Slice Std.U8) (group1 : group.Group)
  (me : Std.Usize) («to» : alloc.vec.Vec Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) (greeting : pairs.Greeting) (valid : Bool) :
  Result (group.Group × pairs.Greeting × Bool)
  := do
  loop
    (fun (iter1, greeting1, valid1) => pairs.Greeting.sealed_loop1.body old new
      draw group1 me «to» bytes iter1 greeting1 valid1)
    (iter, greeting, valid)

/-- [moulin_majority::pairs::{moulin_majority::pairs::Greeting}::sealed]:
    Source: 'moulin/majority/src/pairs.rs' -/
def _root_.moulin_majority.pairs.Greeting.sealed
  (task : committee.Task) (old : committee.Committee)
  (new : committee.Committee) (joins : Bool) (kem_seed : Array Std.U8 64#usize)
  (keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (draw : Slice Std.U8) :
  Result (core.result.Result (channel.Channel × pairs.Greeting ×
    ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec (moulin_core.secret.Secret
    (alloc.vec.Vec Std.U8))))) Abort)
  := do
  let own ← ext.kem_key kem_seed
  let me ← group.Group.size task.group
  let i ← group.Group.size task.group
  let (group1, me1) ←
    pairs.Greeting.sealed_loop0 { start := 0#usize, «end» := i } old new joins
      task.group own me
  let i1 ← group.Group.size group1
  let r ← require (me1 < i1) Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let «to» ← pairs.targets group1 me1
    let bytes ← committee.Task.write task
    let greeting ← pairs.Greeting.Insts.CoreDefaultDefault.default
    let i2 := alloc.vec.Vec.len «to»
    let (group2, greeting1, valid) ←
      pairs.Greeting.sealed_loop1 { start := 0#usize, «end» := i2 } old new
        draw group1 me1 «to» bytes greeting true
    let r1 ← require valid Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          kem_seed
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) draw
          { «end» := committee.KEY }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let s2 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v
      let s3 := alloc.vec.Vec.deref greeting1.sent
      let first ← pairs.Greeting.fields group2 s2 s3
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys
      let b ← alloc.vec.Vec.is_empty Global v1
      let keys1 ←
        if b
        then
          do
          let i3 ← group.Group.size group2
          let i4 ← committee.KEY * i3
          let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) v2
        else ok keys
      let g ← group.Group.Insts.CoreCloneClone.clone group2
      let c ← channel.Channel.new g me1 keys1
      ok (core.result.Result.Ok (c, { greeting1 with kem_seed := s }, first))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (channel.Channel × pairs.Greeting × ((alloc.vec.Vec wire.Field) ×
        (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (channel.Channel × pairs.Greeting × ((alloc.vec.Vec wire.Field) ×
      (alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))))
      (core.convert.FromSame Abort) residual

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::start_sealed]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.start_sealed
  {P : Type} (ProgramInst : prepare.Program P) (share : committee.Share)
  (task : committee.Task)
  (draw : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((prepare.Prepare P) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let me ← prepare.place_of task.group share.index
  let i ← group.Group.size task.group
  let b ← if me < i
          then committee.Task.suits task share.public
          else ok false
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← group.Group.Insts.CoreCloneClone.clone task.group
    let s ← prepare.placed share task.group
    let ch ← channel.Channel.new g me s
    let pk ←
      moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone share.public.key
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) draw
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := committee.KEY }
    let s2 ← channel.empty
    let (party, message) ← prepare.Prepare.new ProgramInst task ch pk s1 s2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fp) v1 { «end» := committee.SHARE }
    let v2 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s3
    let s4 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
    let i1 ← moulin_core.fips.LEN_L
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        moulin_core.field.Fq) v3 { «end» := i1 }
    let v4 ←
      alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s5
    let s6 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v4
    ok (core.result.Result.Ok ({ party with share := s4, share_q := s6, draw },
      message))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((prepare.Prepare P) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::sealed::chain::{impl core::default::Default for moulin_majority::sealed::chain::Opened}::default]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Opened.Insts.CoreDefaultDefault.default
  : Result sealed.chain.Opened := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Option (alloc.vec.Vec
      Std.U8))
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U8)
  ok { messages := v, sums := v1 }

/-- Trait implementation: [moulin_majority::sealed::chain::{impl core::default::Default for moulin_majority::sealed::chain::Opened}]
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[reducible]
def _root_.moulin_majority.sealed.chain.Opened.Insts.CoreDefaultDefault : core.default.Default
  sealed.chain.Opened := {
  default := sealed.chain.Opened.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority::sealed::chain::start]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.start
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (j : Std.Usize) :
  Result (Option (Std.Usize × Std.U8))
  := do
  let i := Slice.len messages
  if j >= i
  then ok none
  else
    let o ← Slice.index_usize messages j
    match o with
    | none => ok none
    | some message =>
      let i1 := alloc.vec.Vec.len message
      let b ← alloc.vec.Vec.is_empty Global message
      if b
      then ok (some (i1, 0#u8))
      else
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            message 0#usize
        ok (some (i1, i2))

/-- [moulin_majority::sealed::chain::lacking]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.lacking_loop.body
  (group1 : group.Group) (set : Slice Std.U8) (among : Slice Std.Usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (least : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings)
    select.Findings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some s =>
    let i ← Slice.index_usize among s
    let own ← group.Group.point group1 i
    let i1 ← Slice.index_usize among s
    let o1 ← sealed.chain.start messages i1
    match o1 with
    | none =>
      let v ← alloc.vec.Vec.push found.silent own
      ok (cont (iter1, { found with silent := v }))
    | some p =>
      let (length, first) := p
      if length = 1#usize
      then
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ first ]))
        let b ← coordinator.blames set own s1
        if b
        then
          let v ← alloc.vec.Vec.push found.disputes (own, first)
          ok (cont (iter1, { found with disputes := v }))
        else
          let i2 ← Slice.index_usize least s
          if length < i2
          then
            let v ← alloc.vec.Vec.push found.cheaters own
            ok (cont (iter1, { found with cheaters := v }))
          else ok (cont (iter1, found))
      else
        let i2 ← Slice.index_usize least s
        if length < i2
        then
          let v ← alloc.vec.Vec.push found.cheaters own
          ok (cont (iter1, { found with cheaters := v }))
        else ok (cont (iter1, found))

/-- [moulin_majority::sealed::chain::lacking]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.lacking_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (set : Slice Std.U8) (among : Slice Std.Usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (least : Slice Std.Usize)
  (found : select.Findings) :
  Result select.Findings
  := do
  loop
    (fun (iter1, found1) => sealed.chain.lacking_loop.body group1 set among
      messages least iter1 found1)
    (iter, found)

/-- [moulin_majority::sealed::chain::lacking]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.lacking
  (group1 : group.Group) (set : Slice Std.U8) (among : Slice Std.Usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (least : Slice Std.Usize)
  :
  Result select.Findings
  := do
  let found ← select.Findings.Insts.CoreDefaultDefault.default
  let i := Slice.len among
  sealed.chain.lacking_loop { start := 0#usize, «end» := i } group1 set among
    messages least found

/-- [moulin_majority::sealed::chain::is_empty]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.is_empty (found : select.Findings) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global found.silent
  if b
  then
    let b1 ← alloc.vec.Vec.is_empty Global found.disputes
    if b1
    then alloc.vec.Vec.is_empty Global found.cheaters
    else ok false
  else ok false

/-- [moulin_majority::sealed::MARK]
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.sealed.MARK : Std.Usize := 48#usize

/-- [moulin_majority::sealed::chain::tags_for]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.tags_for_loop.body
  (among : Slice Std.Usize) (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tags : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags)
  | some s =>
    let i ← Slice.index_usize among s
    let o1 ← Slice.index_usize messages i
    match o1 with
    | none => ok (cont (iter1, tags))
    | some message =>
      if s != r
      then
        let r1 ← if r < s
                 then ok r
                 else r - 1#usize
        let «at» ← sealed.MARK * r1
        let i1 ← «at» + sealed.MARK
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) message { start := «at», «end» := i1 }
        let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s1
        ok (cont (iter1, tags1))
      else ok (cont (iter1, tags))

/-- [moulin_majority::sealed::chain::tags_for]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.tags_for_loop
  (iter : core.ops.range.Range Std.Usize) (among : Slice Std.Usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (r : Std.Usize)
  (tags : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, tags1) => sealed.chain.tags_for_loop.body among messages r
      iter1 tags1)
    (iter, tags)

/-- [moulin_majority::sealed::chain::tags_for]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.tags_for
  (among : Slice Std.Usize) (messages : Slice (Option (alloc.vec.Vec Std.U8)))
  (r : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len among
  let i1 ← sealed.MARK * i
  let tags := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len among
  sealed.chain.tags_for_loop { start := 0#usize, «end» := i2 } among messages r
    tags

/-- [moulin_majority::sealed::add]: loop body 0:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.add_loop.body
  (more : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Slice.index_usize more k
    let i1 ← Slice.index_usize sum k
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update sum k i2
    ok (cont (iter1, s))

/-- [moulin_majority::sealed::add]: loop 0:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.add_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U8)
  (more : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sum1) => sealed.add_loop.body more iter1 sum1)
    (iter, sum)

/-- [moulin_majority::sealed::add]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.add
  (sum : Slice Std.U8) (more : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len sum
  sealed.add_loop { start := 0#usize, «end» := i } sum more

/-- [moulin_majority::sealed::chain::summed]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.summed_loop.body
  (tags : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 48#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    48#usize)) (Array Std.U8 48#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sum)
    let i ← sealed.MARK * k
    let i1 ← k + 1#usize
    let i2 ← sealed.MARK * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) tags { start := i, «end» := i2 }
    let s2 ← sealed.add s s1
    let sum1 := to_slice_mut_back s2
    ok (cont (iter1, sum1))

/-- [moulin_majority::sealed::chain::summed]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.summed_loop
  (iter : core.ops.range.Range Std.Usize) (tags : Slice Std.U8)
  (sum : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  loop
    (fun (iter1, sum1) => sealed.chain.summed_loop.body tags iter1 sum1)
    (iter, sum)

/-- [moulin_majority::sealed::chain::summed]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.summed
  (tags : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let sum := Array.repeat 48#usize 0#u8
  let i := Slice.len tags
  let i1 ← i / sealed.MARK
  sealed.chain.summed_loop { start := 0#usize, «end» := i1 } tags sum

/-- [moulin_majority::sealed::tag_hash]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.tag_hash
  (on : Array Std.U8 64#usize) («from» : Array Std.U8 2#usize)
  («to» : Array Std.U8 2#usize) (tag : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice on)
  let s1 ← lift (Array.to_slice «from»)
  let s2 ← lift (Array.to_slice «to»)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, tag ]))
  let s4 ← moulin_core.hash.g suite.TAG_HASH s3
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s4
  ok a

/-- [moulin_majority::sealed::HASH]
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.sealed.HASH : Std.Usize := 64#usize

/-- [moulin_majority::sealed::chain::misses]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.misses_loop.body
  (group1 : group.Group) (among : Slice Std.Usize) (r : Std.Usize)
  (on : Array Std.U8 64#usize) (tags : Slice Std.U8) (hashes : Slice Std.U8)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let k1 ← if k < r
             then ok k
             else k + 1#usize
    let j ← Slice.index_usize among k1
    let a ← group.Group.number group1 j
    let a1 ← group.Group.number group1 i
    let i1 ← sealed.MARK * k
    let i2 ← k + 1#usize
    let i3 ← sealed.MARK * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) tags { start := i1, «end» := i3 }
    let hash ← sealed.tag_hash on a a1 s
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) hash ()
    let i4 ← sealed.HASH * k
    let i5 ← k + 1#usize
    let i6 ← sealed.HASH * i5
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) hashes { start := i4, «end» := i6 }
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s2
    if b
    then
      let i7 ← group.Group.point group1 i
      let i8 ← group.Group.point group1 j
      let v1 ← alloc.vec.Vec.push v (i7, i8)
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [moulin_majority::sealed::chain::misses]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.misses_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (among : Slice Std.Usize) (r : Std.Usize) (on : Array Std.U8 64#usize)
  (tags : Slice Std.U8) (hashes : Slice Std.U8)
  (v : alloc.vec.Vec (Std.U8 × Std.U8)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, v1) => sealed.chain.misses_loop.body group1 among r on tags
      hashes i iter1 v1)
    (iter, v)

/-- [moulin_majority::sealed::chain::misses]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.misses
  (group1 : group.Group) (among : Slice Std.Usize) (r : Std.Usize)
  (on : Array Std.U8 64#usize) (tags : Slice Std.U8) (hashes : Slice Std.U8)
  (found : select.Findings) :
  Result select.Findings
  := do
  let i ← Slice.index_usize among r
  let before := alloc.vec.Vec.len found.disputes
  let i1 := Slice.len among
  let i2 ← i1 - 1#usize
  let v ←
    sealed.chain.misses_loop { start := 0#usize, «end» := i2 } group1 among r
      on tags hashes found.disputes i
  let i3 := alloc.vec.Vec.len v
  if i3 = before
  then
    let i4 ← group.Group.point group1 i
    let v1 ← alloc.vec.Vec.push found.cheaters i4
    ok { found with cheaters := v1, disputes := v }
  else ok { found with disputes := v }

/-- [moulin_majority::sealed::stream]: loop body 0:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.stream_loop.body
  (bytes : Slice Std.U8) (source : moulin_core.hash.Stream)
  (block : moulin_core.secret.Secret (Array Std.U8 1088#usize))
  («at» : Std.Usize) :
  Result (ControlFlow ((Slice Std.U8) × moulin_core.hash.Stream ×
    (moulin_core.secret.Secret (Array Std.U8 1088#usize)) × Std.Usize) (Slice
    Std.U8))
  := do
  let i := Slice.len bytes
  if «at» < i
  then
    let i1 := Slice.len bytes
    let i2 ← «at» + 1088#usize
    let «end» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let (a, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 1088#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) block
    let i3 ← «end» - «at»
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := i3 }
    let (source1, s1) ← moulin_core.hash.Stream.fill source s
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
        { start := «at», «end» }
    let a1 := index_mut_back s1
    let block1 := deref_mut_back a1
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 1088#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) block1
    let i4 ← «end» - «at»
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a2
        { «end» := i4 }
    let s4 ← sealed.add s2 s3
    let bytes1 := index_mut_back1 s4
    ok (cont (bytes1, source1, block1, «end»))
  else ok (done bytes)

/-- [moulin_majority::sealed::stream]: loop 0:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.stream_loop
  (bytes : Slice Std.U8) (source : moulin_core.hash.Stream)
  (block : moulin_core.secret.Secret (Array Std.U8 1088#usize))
  («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (bytes1, source1, block1, at1) => sealed.stream_loop.body bytes1
      source1 block1 at1)
    (bytes, source, block, «at»)

/-- [moulin_majority::sealed::stream]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.stream
  (label : Str) (sum : Slice Std.U8) (on : Array Std.U8 64#usize)
  (number : Array Std.U8 2#usize) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← lift (Array.to_slice on)
  let s1 ← lift (Array.to_slice number)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let source ← moulin_core.hash.g_under sum label s2
  let a := Array.repeat 1088#usize 0#u8
  let block ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 1088#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  sealed.stream_loop bytes source block 0#usize

/-- [moulin_majority::sealed::ZEROS]
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.sealed.ZEROS : Std.Usize := 48#usize

/-- [moulin_majority::sealed::chain::open]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.open_loop0.body
  (among : Slice Std.Usize) (last : Slice Std.Usize) (head : Std.Usize)
  (long : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (least : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done least)
  | some r =>
    let i ← Slice.index_usize among r
    let b ← group.has last i
    if b
    then
      let i1 ← long + sealed.ZEROS
      let least1 ← alloc.vec.Vec.push least i1
      ok (cont (iter1, least1))
    else
      let i1 ← head + sealed.ZEROS
      let least1 ← alloc.vec.Vec.push least i1
      ok (cont (iter1, least1))

/-- [moulin_majority::sealed::chain::open]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.open_loop0
  (iter : core.ops.range.Range Std.Usize) (among : Slice Std.Usize)
  (last : Slice Std.Usize) (head : Std.Usize) (long : Std.Usize)
  (least : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, least1) => sealed.chain.open_loop0.body among last head long
      iter1 least1)
    (iter, least)

/-- [moulin_majority::sealed::chain::open]: loop body 1:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.open_loop1.body
  (group1 : group.Group) (among : Slice Std.Usize) (last : Slice Std.Usize)
  (label : Str) (on : Array Std.U8 64#usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (head : Std.Usize)
  (long : Std.Usize) (least : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings)
  (v : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (hand : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (shut : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings ×
    (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    (select.Findings × (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, v, v1, hand, shut))
  | some r =>
    let i ← Slice.index_usize among r
    let o1 ← Slice.index_usize messages i
    match o1 with
    | none => ok (cont (iter1, found, v, v1, hand, shut))
    | some message =>
      let i1 ← Slice.index_usize among r
      let tags ← sealed.chain.tags_for among messages r
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          least r
      let i3 ← i2 - sealed.ZEROS
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) message { start := i3 }
      let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let s1 := alloc.vec.Vec.deref tags
      let sum ← sealed.chain.summed s1
      let s2 ← lift (Array.to_slice sum)
      let a ← group.Group.number group1 i1
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut body)
      let s4 ← sealed.stream label s2 on a s3
      let body1 := deref_mut_back s4
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) body1 { «end» := sealed.ZEROS }
      let a1 := Array.repeat 48#usize 0#u8
      let b ← Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s5 a1
      if b
      then
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) body1 { start := sealed.ZEROS }
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
        let s7 ← lift (Array.to_slice sum)
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option (alloc.vec.Vec Std.U8))) v i1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v1 i1
        let v4 := index_mut_back1 v3
        let v5 := index_mut_back (some v2)
        ok (cont (iter1, found, v5, v4, hand, shut))
      else
        let b1 ← group.has last i1
        if b1
        then
          let s6 := alloc.vec.Vec.deref tags
          let s7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) message { start := head, «end» := long }
          let found1 ← sealed.chain.misses group1 among r on s6 s7 found
          ok (cont (iter1, found1, v, v1, hand, shut))
        else
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) hand i1
          let hand1 := index_mut_back tags
          ok (cont (iter1, found, v, v1, hand1, true))

/-- [moulin_majority::sealed::chain::open]: loop 1:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.open_loop1
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (among : Slice Std.Usize) (last : Slice Std.Usize) (label : Str)
  (on : Array Std.U8 64#usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) (head : Std.Usize)
  (long : Std.Usize) (least : alloc.vec.Vec Std.Usize)
  (found : select.Findings) (v : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (hand : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (shut : Bool) :
  Result (select.Findings × (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, found1, v2, v3, hand1, shut1) => sealed.chain.open_loop1.body
      group1 among last label on messages head long least iter1 found1 v2 v3
      hand1 shut1)
    (iter, found, v, v1, hand, shut)

/-- [moulin_majority::sealed::chain::open]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.open
  (group1 : group.Group) (set : Slice Std.U8) (among : Slice Std.Usize)
  (last : Slice Std.Usize) (label : Str) (on : Array Std.U8 64#usize)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result sealed.chain.Opened sealed.chain.Stop)
  := do
  let i := Slice.len among
  let i1 ← i - 1#usize
  let head ← sealed.MARK * i1
  let i2 ← sealed.MARK + sealed.HASH
  let i3 := Slice.len among
  let i4 ← i3 - 1#usize
  let long ← i2 * i4
  let i5 := Slice.len among
  let least ←
    sealed.chain.open_loop0 { start := 0#usize, «end» := i5 } among last head
      long (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref least
  let found ← sealed.chain.lacking group1 set among messages s
  let i6 ← group.Group.size group1
  let v ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec core.clone.CloneU8)) none i6
  let i7 ← group.Group.size group1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i7
  let i8 ← group.Group.size group1
  let hand ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i8
  let b ← sealed.chain.is_empty found
  let i9 ← if b
           then ok (Slice.len among)
           else ok 0#usize
  let (found1, v2, v3, hand1, shut) ←
    sealed.chain.open_loop1 { start := 0#usize, «end» := i9 } group1 among last
      label on messages head long least found v v1 hand false
  let b1 ← sealed.chain.is_empty found1
  if b1
  then
    if shut
    then ok (core.result.Result.Err (sealed.chain.Stop.Hand hand1))
    else ok (core.result.Result.Ok { messages := v2, sums := v3 })
  else
    ok (core.result.Result.Err (sealed.chain.Stop.Failed
      (coordinator.Failure.Found found1)))

/-- [moulin_majority::sealed::chain::handed]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.handed_loop.body
  (hand : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (among : alloc.vec.Vec Std.Usize) (none1 : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (among, none1))
  | some i =>
    let v ← Slice.index_usize hand i
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then ok (cont (iter1, among, none1))
    else
      let among1 ← alloc.vec.Vec.push among i
      let none2 ← alloc.vec.Vec.push none1 core.num.Usize.MAX
      ok (cont (iter1, among1, none2))

/-- [moulin_majority::sealed::chain::handed]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.handed_loop
  (iter : core.ops.range.Range Std.Usize) (hand : Slice (alloc.vec.Vec Std.U8))
  (among : alloc.vec.Vec Std.Usize) (none1 : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, among1, none2) => sealed.chain.handed_loop.body hand iter1
      among1 none2)
    (iter, among, none1)

/-- [moulin_majority::sealed::chain::handed]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.handed
  (group1 : group.Group) (set : Slice Std.U8)
  (hand : Slice (alloc.vec.Vec Std.U8))
  (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result select.Findings
  := do
  let i := Slice.len hand
  let (among, none1) ←
    sealed.chain.handed_loop { start := 0#usize, «end» := i } hand
      (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref among
  let s1 := alloc.vec.Vec.deref none1
  sealed.chain.lacking group1 set s answers s1

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::new]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.new (on : Bool) : Result sealed.chain.Chain := do
  let a := Array.repeat 64#usize 0#u8
  ok { on, view := a, round := 1#usize }

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::is_on]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.is_on (self : sealed.chain.Chain) : Result Bool := do
  ok self.on

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::encrypts]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.encrypts (self : sealed.chain.Chain) : Result Bool := do
  if self.on
  then ok (self.round >= 3#usize)
  else ok false

/-- [moulin_majority::sealed::taggers]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.taggers
  (group1 : group.Group) (round : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let b ←
    group.Kind.Insts.CoreCmpPartialEqKind.eq group1.kind group.Kind.Reshare
  if b
  then
    if round >= 7#usize
    then group.Group.news group1
    else let i ← group.Group.size group1
         group.span 0#usize i
  else let i ← group.Group.size group1
       group.span 0#usize i

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::open]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.open
  (self : sealed.chain.Chain) (group1 : group.Group) (set : Slice Std.U8)
  (last : Slice Std.Usize) (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result sealed.chain.Opened sealed.chain.Stop)
  := do
  let v ← sealed.taggers group1 self.round
  let s := alloc.vec.Vec.deref v
  sealed.chain.open group1 set s last suite.VIEW_STREAM self.view messages

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::open_failed]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.open_failed
  (self : sealed.chain.Chain) (group1 : group.Group)
  (session : Array Std.U8 64#usize)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    select.Findings)
  := do
  if self.on
  then
    let i ← group.Group.size group1
    let all ← group.span 0#usize i
    let s := alloc.vec.Vec.deref group1.old
    let s1 := alloc.vec.Vec.deref all
    let s2 := alloc.vec.Vec.deref all
    let r ←
      sealed.chain.open group1 s s1 s2 suite.FAILED_STREAM session disclosures
    match r with
    | core.result.Result.Ok opened =>
      ok (core.result.Result.Ok opened.messages)
    | core.result.Result.Err s3 =>
      match s3 with
      | sealed.chain.Stop.Failed f =>
        match f with
        | coordinator.Failure.Found found => ok (core.result.Result.Err found)
        | coordinator.Failure.Disclose =>
          let f1 ← select.Findings.Insts.CoreDefaultDefault.default
          ok (core.result.Result.Err f1)
        | coordinator.Failure.Abort _ =>
          let f1 ← select.Findings.Insts.CoreDefaultDefault.default
          ok (core.result.Result.Err f1)
      | sealed.chain.Stop.Hand _ =>
        let f ← select.Findings.Insts.CoreDefaultDefault.default
        ok (core.result.Result.Err f)
  else
    let v ←
      alloc.slice.Slice.to_vec (core.option.Option.Insts.CoreCloneClone
        (core.clone.CloneallocvecVec core.clone.CloneU8)) disclosures
    ok (core.result.Result.Ok v)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::open_keying]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.open_keying
  (self : sealed.chain.Chain) (group1 : group.Group)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result sealed.chain.Opened Abort)
  := do
  let (self1, last) ←
    if group1.new > 0#usize
    then
      do
      let v ←
        if self.round = 6#usize
        then group.Group.olds group1
        else ok (alloc.vec.Vec.new Std.Usize)
      ok (self, v)
    else ok (self, alloc.vec.Vec.new Std.Usize)
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 := alloc.vec.Vec.deref last
  let r ← sealed.chain.Chain.open self1 group1 s s1 messages
  match r with
  | core.result.Result.Ok opened => ok (core.result.Result.Ok opened)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Missing)

/-- [moulin_majority::sealed::private_hash]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.private_hash
  («private» : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ «private» ]))
  let s1 ← moulin_core.hash.g suite.PRIVATE s
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s1
  ok a

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::wrap]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.Chain.wrap_loop0.body
  (opened : sealed.chain.Opened) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (list : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, list))
  | some j =>
    let i := alloc.vec.Vec.len opened.sums
    let v1 ←
      if j < i
      then
        do
        let (v2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v j
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) opened.sums j
        let s := alloc.vec.Vec.deref v3
        let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
        ok (index_mut_back v4)
      else ok v
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 j
    let s := alloc.vec.Vec.deref v2
    let a ← sealed.private_hash s
    let s1 ← lift (Array.to_slice a)
    let list1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list s1
    ok (cont (iter1, v1, list1))

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::wrap]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.Chain.wrap_loop0
  (iter : core.ops.range.Range Std.Usize) (opened : sealed.chain.Opened)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (list : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v1, list1) => sealed.chain.Chain.wrap_loop0.body opened iter1
      v1 list1)
    (iter, v, list)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::wrap]: loop body 1:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.Chain.wrap_loop1.body
  (list : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v j
    let s := alloc.vec.Vec.deref list
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::wrap]: loop 1:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.Chain.wrap_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (list : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v1) => sealed.chain.Chain.wrap_loop1.body list iter1 v1)
    (iter, v)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Chain}::wrap]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Chain.wrap
  (self : sealed.chain.Chain) (session : Array Std.U8 64#usize)
  (opened : sealed.chain.Opened) (reply : wire.Reply) :
  Result (wire.Reply × sealed.chain.Chain)
  := do
  if self.on
  then
    let i := alloc.vec.Vec.len reply.private
    let i1 ← sealed.HASH * i
    let list := alloc.vec.Vec.with_capacity Std.U8 i1
    let i2 := alloc.vec.Vec.len reply.private
    let (v, list1) ←
      sealed.chain.Chain.wrap_loop0 { start := 0#usize, «end» := i2 } opened
        reply.private list
    let i3 := alloc.vec.Vec.len v
    let v1 ←
      sealed.chain.Chain.wrap_loop1 { start := 0#usize, «end» := i3 } v list1
    let session1 ← if self.round = 1#usize
                   then ok session
                   else ok self.view
    let s := alloc.vec.Vec.deref reply.common
    let s1 := alloc.vec.Vec.deref list1
    let a ← channel.chained session1 s s1
    let i4 ← self.round + 1#usize
    ok ({ reply with «private» := v1 }, { on := true, view := a, round := i4 })
  else ok (reply, self)

/-- [moulin_majority::sealed::NAME]
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.sealed.NAME : Slice Std.U8 :=
  Array.to_slice
    (Array.make 6#usize [ 115#u8, 101#u8, 97#u8, 108#u8, 101#u8, 100#u8 ])

/-- [moulin_majority::sealed::sealed_task]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.sealed_task (task : committee.Task) : Result committee.Task := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 sealed.NAME
  let v1 ← alloc.vec.Vec.push task.parts v
  ok { task with sealed := true, parts := v1 }

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::start]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.start
  {P : Type} (prepareProgramInst : prepare.Program P) (on : committee.Shared)
  (task : committee.Task) (strings : Array (Array Std.U8 64#usize) 2#usize)
  (sealed1 : Bool) :
  Result ((sealed.chain.Preparing P) × (alloc.vec.Vec Std.U8))
  := do
  let task1 ← if sealed1
              then sealed.sealed_task task
              else ok task
  let (inner, bytes) ←
    coordinator.Preparing.start_on prepareProgramInst on task1 strings
  let c ← sealed.chain.Chain.new sealed1
  ok ({ inner, chain := c, ended := false }, bytes)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::group]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.group
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P) :
  Result group.Group
  := do
  coordinator.Preparing.group prepareProgramInst self.inner

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::channel]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.channel
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P) :
  Result channel.Channel
  := do
  coordinator.Preparing.channel prepareProgramInst self.inner

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::leaving]: loop body 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.chain.Preparing.leaving_loop.body
  (group1 : group.Group) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref group1.holders
    let b ← group.has s i
    if b
    then ok (cont (iter1, out))
    else let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::leaving]: loop 0:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.chain.Preparing.leaving_loop
  (iter : core.ops.range.Range Std.Usize) (group1 : group.Group)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => sealed.chain.Preparing.leaving_loop.body group1 iter1
      out1)
    (iter, out)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::leaving]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.leaving
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let group1 ← coordinator.Preparing.group prepareProgramInst self.inner
  let b ← prepare.Prepare.is_early prepareProgramInst self.inner.follower
  let i ← if b
          then ok 0#usize
          else group.Group.size group1
  sealed.chain.Preparing.leaving_loop { start := 0#usize, «end» := i } group1
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::open_last]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.open_last
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
    select.Findings)
  := do
  if self.chain.on
  then
    let group1 ← coordinator.Preparing.group prepareProgramInst self.inner
    let s := alloc.vec.Vec.deref self.inner.task.group.old
    let v ← group.Group.olds group1
    let s1 := alloc.vec.Vec.deref v
    let r ← sealed.chain.Chain.open self.chain group1 s s1 messages
    match r with
    | core.result.Result.Ok opened =>
      ok (core.result.Result.Ok opened.messages)
    | core.result.Result.Err s2 =>
      match s2 with
      | sealed.chain.Stop.Failed f =>
        match f with
        | coordinator.Failure.Found found => ok (core.result.Result.Err found)
        | coordinator.Failure.Disclose =>
          let f1 ← select.Findings.Insts.CoreDefaultDefault.default
          ok (core.result.Result.Err f1)
        | coordinator.Failure.Abort _ =>
          let f1 ← select.Findings.Insts.CoreDefaultDefault.default
          ok (core.result.Result.Err f1)
      | sealed.chain.Stop.Hand _ =>
        let f ← select.Findings.Insts.CoreDefaultDefault.default
        ok (core.result.Result.Err f)
  else
    let v ←
      alloc.slice.Slice.to_vec (core.option.Option.Insts.CoreCloneClone
        (core.clone.CloneallocvecVec core.clone.CloneU8)) messages
    ok (core.result.Result.Ok v)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::turn]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.turn
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn sign.Batch) sealed.chain.Stop)
    × (sealed.chain.Preparing P))
  := do
  let opened ← sealed.chain.Opened.Insts.CoreDefaultDefault.default
  let b ← sealed.chain.Chain.encrypts self.chain
  if b
  then
    let g ← coordinator.Preparing.group prepareProgramInst self.inner
    let s := alloc.vec.Vec.deref self.inner.task.group.old
    let v ← sealed.chain.Preparing.leaving prepareProgramInst self
    let s1 := alloc.vec.Vec.deref v
    let r ← sealed.chain.Chain.open self.chain g s s1 messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val.messages
      let (turn, p) ←
        coordinator.Preparing.round prepareProgramInst self.inner s2
      let c ← coordinator.Preparing.channel prepareProgramInst p
      match turn with
      | core.result.Result.Ok t =>
        match t with
        | coordinator.Turn.Reply reply =>
          let (r1, c1) ← sealed.chain.Chain.wrap self.chain c.session val reply
          ok (core.result.Result.Ok (coordinator.Turn.Reply r1),
            { self with inner := p, chain := c1 })
        | coordinator.Turn.Done batch reply =>
          let (reply1, c1) ←
            sealed.chain.Chain.wrap self.chain c.session val reply
          if c1.on
          then
            ok (core.result.Result.Ok (coordinator.Turn.Done
              { batch with ch := { batch.ch with view := c1.view } } reply1),
              { self with inner := p, chain := c1 })
          else
            ok (core.result.Result.Ok (coordinator.Turn.Done batch reply1),
              { self with inner := p, chain := c1 })
      | core.result.Result.Err failure =>
        ok (core.result.Result.Err (sealed.chain.Stop.Failed failure),
          { self with inner := p })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Turn sign.Batch) (core.convert.FromSame
          sealed.chain.Stop) residual
      ok (r1, self)
  else
    let (turn, p) ←
      coordinator.Preparing.round prepareProgramInst self.inner messages
    let c ← coordinator.Preparing.channel prepareProgramInst p
    match turn with
    | core.result.Result.Ok t =>
      match t with
      | coordinator.Turn.Reply reply =>
        let (r, c1) ← sealed.chain.Chain.wrap self.chain c.session opened reply
        ok (core.result.Result.Ok (coordinator.Turn.Reply r),
          { self with inner := p, chain := c1 })
      | coordinator.Turn.Done batch reply =>
        let (reply1, c1) ←
          sealed.chain.Chain.wrap self.chain c.session opened reply
        if c1.on
        then
          ok (core.result.Result.Ok (coordinator.Turn.Done
            { batch with ch := { batch.ch with view := c1.view } } reply1),
            { self with inner := p, chain := c1 })
        else
          ok (core.result.Result.Ok (coordinator.Turn.Done batch reply1),
            { self with inner := p, chain := c1 })
    | core.result.Result.Err failure =>
      ok (core.result.Result.Err (sealed.chain.Stop.Failed failure),
        { self with inner := p })

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::round]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.round
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn sign.Batch) sealed.chain.Stop)
    × (sealed.chain.Preparing P))
  := do
  if self.ended
  then
    ok (core.result.Result.Err (sealed.chain.Stop.Failed
      (coordinator.Failure.Abort Abort.OutOfTurn)), self)
  else
    let (turn, self1) ←
      sealed.chain.Preparing.turn prepareProgramInst self messages
    let (self2, turn1, b) ←
      match turn with
      | core.result.Result.Ok t =>
        do
        let b1 : Bool ←
          match t with
          | coordinator.Turn.Reply _ => ok true
          | coordinator.Turn.Done _ _ => ok false
        ok (self1, turn, b1)
      | core.result.Result.Err _ => ok (self1, turn, false)
    ok (turn1, { self2 with ended := (¬ b) })

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::identify]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.identify
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result select.Findings
  := do
  let c ← coordinator.Preparing.channel prepareProgramInst self.inner
  let r ←
    sealed.chain.Chain.open_failed self.chain self.inner.task.group c.session
      disclosures
  match r with
  | core.result.Result.Ok shown =>
    let s := alloc.vec.Vec.deref shown
    identify.Preparing.identify prepareProgramInst self.inner s
  | core.result.Result.Err found => ok found

/-- [moulin_majority::sealed::chain::follow_keygen]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.follow_keygen
  (committee1 : committee.Committee) (sealed1 : Bool) :
  Result (keygen.KeyGen × (alloc.vec.Vec Std.U8))
  := do
  let follower ← keygen.KeyGen.follow committee1
  let follower1 ←
    if sealed1
    then
      do
      let t ← committee.Task.keygen committee1
      let t1 ← sealed.sealed_task t
      ok { follower with task := t1 }
    else ok follower
  let bytes ← committee.Task.write follower1.task
  ok (follower1, bytes)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Keying}::keygen]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Keying.keygen
  (committee1 : committee.Committee) (sealed1 : Bool) :
  Result (sealed.chain.Keying × (alloc.vec.Vec Std.U8))
  := do
  let (follower, bytes) ← sealed.chain.follow_keygen committee1 sealed1
  let group1 ← group.Group.Insts.CoreCloneClone.clone follower.ch.group
  let a := Array.repeat 64#usize 0#u8
  let c ← sealed.chain.Chain.new sealed1
  ok
    ({
       inner := (coordinator.Keying.KeyGen follower),
       group := group1,
       session := a,
       chain := c
     }, bytes)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Keying}::reshare]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Keying.reshare
  («from» : committee.Shared) (set : Slice Std.U8) («to» : committee.Committee)
  (sealed1 : Bool) :
  Result (Option (sealed.chain.Keying × (alloc.vec.Vec Std.U8)))
  := do
  let o ← committee.Task.reshare «from» set «to»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let task ← if sealed1
               then sealed.sealed_task val
               else ok val
    let r ← reshare.Reshare.follow task «from» «to»
    let g ← group.Group.Insts.CoreCloneClone.clone task.group
    let a := Array.repeat 64#usize 0#u8
    let c ← sealed.chain.Chain.new sealed1
    let v ← committee.Task.write task
    ok (some
      ({
         inner := (coordinator.Keying.Reshare r),
         group := g,
         session := a,
         chain := c
       }, v))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (sealed.chain.Keying × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Keying}::round]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Keying.round
  (self : sealed.chain.Keying)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (coordinator.Turn committee.Shared) Abort) ×
    sealed.chain.Keying)
  := do
  let opened ← sealed.chain.Opened.Insts.CoreDefaultDefault.default
  let b ← sealed.chain.Chain.encrypts self.chain
  if b
  then
    let (inner, inner1) := core.mem.replace self.inner coordinator.Keying.Ended
    let r ← sealed.chain.Chain.open_keying self.chain self.group messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val.messages
      let (r1, inner2) ← coordinator.Keying.round inner s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (k, a) ←
          match inner2 with
          | coordinator.Keying.KeyGen follower =>
            ok (inner2, follower.ch.session)
          | coordinator.Keying.Reshare follower =>
            ok (inner2, follower.ch.session)
          | coordinator.Keying.Stored _ _ => ok (inner2, self.session)
          | coordinator.Keying.Ended =>
            ok (coordinator.Keying.Ended, self.session)
        match val1 with
        | coordinator.Turn.Reply reply =>
          let (r2, c) ← sealed.chain.Chain.wrap self.chain a val reply
          ok (core.result.Result.Ok (coordinator.Turn.Reply r2),
            { self with inner := k, session := a, chain := c })
        | coordinator.Turn.Done shared reply =>
          let (b1, shared1) ←
            if self.chain.on
            then ok (true, { shared with «name» := self.chain.view })
            else ok (false, shared)
          let (r2, c) ←
            sealed.chain.Chain.wrap { self.chain with on := b1 } a val reply
          ok (core.result.Result.Ok (coordinator.Turn.Done shared1 r2),
            { self with inner := k, session := a, chain := c })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Turn committee.Shared) (core.convert.FromSame Abort)
            residual
        ok (r2, { self with inner := inner2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Turn committee.Shared) (core.convert.FromSame Abort)
          residual
      ok (r1, { self with inner := inner1 })
  else
    let (r, inner) ← coordinator.Keying.round self.inner messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (k, a) ←
        match inner with
        | coordinator.Keying.KeyGen follower => ok (inner, follower.ch.session)
        | coordinator.Keying.Reshare follower =>
          ok (inner, follower.ch.session)
        | coordinator.Keying.Stored _ _ => ok (inner, self.session)
        | coordinator.Keying.Ended =>
          ok (coordinator.Keying.Ended, self.session)
      match val with
      | coordinator.Turn.Reply reply =>
        let (r1, c) ← sealed.chain.Chain.wrap self.chain a opened reply
        ok (core.result.Result.Ok (coordinator.Turn.Reply r1),
          { self with inner := k, session := a, chain := c })
      | coordinator.Turn.Done shared reply =>
        let (b1, shared1) ←
          if self.chain.on
          then ok (true, { shared with «name» := self.chain.view })
          else ok (false, shared)
        let (r1, c) ←
          sealed.chain.Chain.wrap { self.chain with on := b1 } a opened reply
        ok (core.result.Result.Ok (coordinator.Turn.Done shared1 r1),
          { self with inner := k, session := a, chain := c })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Turn committee.Shared) (core.convert.FromSame Abort)
          residual
      ok (r1, { self with inner })

/-- [moulin_majority::sealed::inner_task]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.inner_task
  (bytes : Slice Std.U8) :
  Result (core.result.Result (Slice Std.U8) Abort)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ sealed.NAME ]))
  let last ← moulin_core.hash.encode s
  let i := Slice.len bytes
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) last
  let i1 := alloc.vec.Vec.len v
  let b : Bool ←
    if i >= i1
    then
      do
      let i2 := Slice.len bytes
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) last
      let i3 := alloc.vec.Vec.len v1
      let i4 ← i2 - i3
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
          { start := i4 }
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) last
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v2 ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    else ok false
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 := Slice.len bytes
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) last
    let i3 := alloc.vec.Vec.len v1
    let i4 ← i2 - i3
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i4 }
    ok (core.result.Result.Ok s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Slice Std.U8) (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::{moulin_majority::sealed::Source}::new]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.Source.new
  (seed : Array Std.U8 64#usize) (hedge : Array Std.U8 64#usize)
  (period : Std.U64) :
  Result sealed.Source
  := do
  let s ← lift (Array.to_slice seed)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let s2 ← lift (Array.to_slice hedge)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let s3 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  ok { seed := s1, hedge := s3, period }

/-- [moulin_majority::sealed::{moulin_majority::sealed::Source}::draw]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.Source.draw
  (self : sealed.Source) (kind : group.Kind) (joins : Bool)
  (key1 : Slice Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let kind1 := read_discriminant kind
  let i ← lift (IScalar.hcast .U8 kind1)
  let i1 ← lift (UScalar.cast_fromBool .U8 joins)
  let period ← lift (core.num.U64.to_le_bytes self.period)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.hedge
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v ()
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s2 ← lift (Array.to_slice period)
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
      ()
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let stream ← moulin_core.hash.prf s suite.SEALED_DRAW s4
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize stream
  let drawn ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i2 ← 2#usize * committee.KEY
  let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v2
  let a1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) drawn
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s6 ← lift (Array.to_slice period)
  let s7 ← lift (Array.to_slice (Array.make 2#usize [ key1, s6 ]))
  let s8 ← moulin_core.hash.prf s5 suite.SEALED_NONCE s7
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) out
  let (s9, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) v3 { «end» := committee.KEY }
  let (_, s10) ← moulin_core.hash.Stream.fill s8 s9
  let a2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) drawn
  let s11 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let s12 ← lift (Array.to_slice period)
  let s13 ← lift (Array.to_slice (Array.make 2#usize [ key1, s12 ]))
  let s14 ← moulin_core.hash.prf s11 suite.SEALED_SECRET s13
  let v4 := index_mut_back s10
  let out1 := deref_mut_back v4
  let (v5, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) out1
  let (s15, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) v5 { start := committee.KEY }
  let (_, s16) ← moulin_core.hash.Stream.fill s14 s15
  let v6 := index_mut_back1 s16
  ok (deref_mut_back1 v6)

/-- [moulin_majority::sealed::tag]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.tag
  (ch : channel.Channel) (label : Str) (on : Array Std.U8 64#usize)
  (i : Std.Usize) (j : Std.Usize) :
  Result (moulin_core.secret.Secret (Array Std.U8 48#usize))
  := do
  let other ← if i = ch.me
              then ok j
              else ok i
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) ch.pair_keys
  let i1 ← committee.KEY * other
  let i2 ← other + 1#usize
  let i3 ← committee.KEY * i2
  let key1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := i1, «end» := i3 }
  let a ← group.Group.number ch.group i
  let s ← lift (Array.to_slice a)
  let a1 ← group.Group.number ch.group j
  let s1 ← lift (Array.to_slice a1)
  let s2 ← lift (Array.to_slice on)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← moulin_core.hash.prf key1 label s3
  let (a2, _) ← moulin_core.hash.Stream.bytes 48#usize s4
  moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 48#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2

/-- [moulin_majority::sealed::expected]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.expected
  (ch : channel.Channel) (i : Std.Usize) :
  Result (moulin_core.secret.Secret (Array Std.U8 48#usize))
  := do
  sealed.tag ch suite.VIEW_TAG ch.view i ch.me

/-- [moulin_majority::sealed::close]: loop body 0:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.close_loop0.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (marks : Str) (on : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let s2 ←
      sealed.tag
        {
          group := g,
          me := i,
          session := a,
          view := a1,
          round := i1,
          pair_keys := s,
          tail := v,
          session_keys := s1,
          fields := v1,
          listed := v2
        } marks on i i2
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 48#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    ok (cont (iter1, out1))

/-- [moulin_majority::sealed::close]: loop 0:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.close_loop0
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (marks : Str) (on : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sealed.close_loop0.body g i a a1 i1 s v s1 v1 v2
      marks on others iter1 out1)
    (iter, out)

/-- [moulin_majority::sealed::close]: loop body 1:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.close_loop1.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (marks : Str) (on : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : Bool)
  (sum : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    Std.U8)) ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, out))
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let due ←
      sealed.tag
        {
          group := g,
          me := i,
          session := a,
          view := a1,
          round := i1,
          pair_keys := s,
          tail := v,
          session_keys := s1,
          fields := v1,
          listed := v2
        } marks on i2 i
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) sum
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 48#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) due
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s4 ← sealed.add s2 s3
    if last
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          others k
      let a3 ← group.Group.number g i3
      let a4 ← group.Group.number g i
      let a5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 48#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) due
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
      let a6 ← sealed.tag_hash on a3 a4 s5
      let s6 ← lift (Array.to_slice a6)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
      let v4 := deref_mut_back1 s4
      let sum1 := deref_mut_back v4
      ok (cont (iter1, true, sum1, out1))
    else
      let v4 := deref_mut_back1 s4
      let sum1 := deref_mut_back v4
      ok (cont (iter1, false, sum1, out))

/-- [moulin_majority::sealed::close]: loop 1:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.close_loop1
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (marks : Str) (on : Array Std.U8 64#usize) (last : Bool)
  (others : alloc.vec.Vec Std.Usize)
  (sum : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, last1, sum1, out1) => sealed.close_loop1.body g i a a1 i1 s v
      s1 v1 v2 marks on others iter1 last1 sum1 out1)
    (iter, last, sum, out)

/-- [moulin_majority::sealed::close]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.close
  (ch : channel.Channel) (marks : Str) (covers : Str)
  (on : Array Std.U8 64#usize) (among : Slice Std.Usize) (last : Bool)
  (message : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U8)))
  := do
  let others ← group.without among ch.me
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 sealed.MARK
  let sum ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i ← sealed.MARK + sealed.HASH
  let i1 := alloc.vec.Vec.len others
  let i2 ← i * i1
  let i3 ← i2 + sealed.ZEROS
  let i4 := Slice.len message
  let i5 ← i3 + i4
  let out := alloc.vec.Vec.with_capacity Std.U8 i5
  let i6 := alloc.vec.Vec.len others
  let out1 ←
    sealed.close_loop0 { start := 0#usize, «end» := i6 } ch.group ch.me
      ch.session ch.view ch.round ch.pair_keys ch.tail ch.session_keys
      ch.fields ch.listed marks on others out
  let i7 := alloc.vec.Vec.len others
  let (sum1, out2) ←
    sealed.close_loop1 { start := 0#usize, «end» := i7 } ch.group ch.me
      ch.session ch.view ch.round ch.pair_keys ch.tail ch.session_keys
      ch.fields ch.listed marks on last others sum out1
  let start := alloc.vec.Vec.len out2
  let a := Array.repeat 48#usize 0#u8
  let s ← lift (Array.to_slice a)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 message
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) sum1
  let s1 := alloc.vec.Vec.deref v1
  let a1 ← group.Group.number ch.group ch.me
  let (s2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out4 { start }
  let s3 ← sealed.stream covers s1 on a1 s2
  let out5 := index_mut_back s3
  ok (out5, sum1)

/-- [moulin_majority::sealed::unwrap]:
    Source: 'moulin/majority/src/sealed/mod.rs' -/
def _root_.moulin_majority.sealed.unwrap
  (ch : channel.Channel) (due : Slice Std.U8) (incoming : Slice Std.U8) :
  Result ((core.result.Result Std.Usize Abort) × channel.Channel)
  := do
  let i ← group.Group.size ch.group
  let list ← sealed.HASH * i
  let i1 := Slice.len incoming
  let i2 := Slice.len due
  let i3 ← list + i2
  let r ← require (i1 >= i3) Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i4 := Slice.len incoming
    let «end» ← i4 - list
    let i5 := Slice.len incoming
    let i6 ← i5 - list
    let i7 := Slice.len due
    let inner ← i6 - i7
    let i8 ← sealed.HASH * ch.me
    let i9 ← «end» + i8
    let i10 ← ch.me + 1#usize
    let i11 ← sealed.HASH * i10
    let i12 ← «end» + i11
    let own ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := i9, «end» := i12 }
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := inner }
    let a ← wire.parts s
    let i13 ← Array.index_usize a 1#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) incoming { start := i13, «end» }
    let a1 ← sealed.private_hash s1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 own
    let r1 ← require b Abort.OwnEntryChanged
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := inner, «end» }
      let b1 ← channel.same s3 due
      let r2 ← require b1 Abort.FalseTag
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) incoming
            { start := «end» }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        ok (core.result.Result.Ok inner, { ch with tail := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame Abort) residual
        ok (r3, ch)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame Abort) residual
      ok (r2, ch)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r1, ch)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::new]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.new (on : Bool) : Result sealed.party.Layer := do
  let s ← channel.empty
  let s1 ← channel.empty
  ok { on, due := s, secret := s1 }

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::off]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.off
  (seed : Array Std.U8 64#usize) : Result sealed.party.Layer := do
  let s ← channel.empty
  let s1 ← lift (Array.to_slice seed)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  ok { on := false, due := s, secret := s2 }

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::keygen_on]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.keygen_on
  (committee1 : committee.Committee) (kem_seed : Array Std.U8 64#usize)
  (task : committee.Task) (source : sealed.Source) :
  Result (core.result.Result (keygen.KeyGen × sealed.party.Layer ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let expected ← sealed.sealed_task task
  let v ← ext.kem_key kem_seed
  let s := alloc.vec.Vec.deref v
  let drawn ← sealed.Source.draw source expected.group.kind false s
  let s1 ← channel.empty
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) drawn
  let s2 := alloc.vec.Vec.deref v1
  let r ←
    pairs.Greeting.sealed expected committee1 committee1 false kem_seed s1 s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (ch, greeting, first) := val
    let (inner, message) ← keygen.KeyGen.new committee1 ch greeting first
    let s3 ← channel.empty
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) drawn
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := committee.KEY }
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let s5 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v3
    ok (core.result.Result.Ok ({ inner with task := expected },
      { on := true, due := s3, secret := s5 }, message))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × sealed.party.Layer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::keygen]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.keygen
  (committee1 : committee.Committee) (kem_seed : Array Std.U8 64#usize)
  (task : Slice Std.U8) (source : sealed.Source) :
  Result (core.result.Result (keygen.KeyGen × sealed.party.Layer ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let t ← committee.Task.keygen committee1
  let t1 ← sealed.sealed_task t
  let v ← committee.Task.write t1
  let b ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
      core.cmp.PartialEqU8 v task
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let t2 ← committee.Task.keygen committee1
    sealed.party.Layer.keygen_on committee1 kem_seed t2 source
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.KeyGen × sealed.party.Layer × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::is_on]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.is_on (self : sealed.party.Layer) : Result Bool := do
  ok self.on

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::take]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.take
  (self : sealed.party.Layer) (ch : channel.Channel) (incoming : Slice Std.U8)
  :
  Result ((core.result.Result Std.Usize Abort) × sealed.party.Layer ×
    channel.Channel)
  := do
  if self.on
  then
    let (s, s1) ←
      core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
        (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes)) self.due
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s2 := alloc.vec.Vec.deref v
    let (inner, ch1) ← sealed.unwrap ch s2 incoming
    let b ← core.result.Result.is_err inner
    if b
    then
      let ch2 ← channel.Channel.close ch1
      ok (inner, { self with due := s1 }, ch2)
    else ok (inner, { self with due := s1 }, ch1)
  else let i := Slice.len incoming
       ok (core.result.Result.Ok i, self, ch)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::wide_seed]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.wide_seed
  (self : sealed.party.Layer) (ch : channel.Channel) (inner : Slice Std.U8) :
  Result ((moulin_core.secret.Secret (Array Std.U8 64#usize)) ×
    sealed.party.Layer)
  := do
  let a := Array.repeat 64#usize 0#u8
  let seed ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  if ch.round = 23#usize
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.secret
    let i := alloc.vec.Vec.len v
    if i = 64#usize
    then
      let (secret, s) ←
        core.mem.take (moulin_core.secret.Secret.Insts.CoreDefaultDefault
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes)) self.secret
      let a1 ← wire.parts inner
      let start ← Array.index_usize a1 0#usize
      let «end» ← Array.index_usize a1 1#usize
      if self.on
      then
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) inner
            { start, «end» }
        let s2 := alloc.vec.Vec.deref ch.tail
        let view ← channel.chained ch.view s1 s2
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) secret
        let s3 := alloc.vec.Vec.deref v1
        let s4 ← lift (Array.to_slice view)
        let a2 ← group.Group.number ch.group ch.me
        let s5 ← lift (Array.to_slice a2)
        let s6 ← lift (Array.to_slice (Array.make 2#usize [ s4, s5 ]))
        let s7 ← moulin_core.hash.prf s3 suite.SEALED_SEED s6
        let (a3, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
        let (s8, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
        let (_, s9) ← moulin_core.hash.Stream.fill s7 s8
        let a4 := index_mut_back s9
        let seed1 := deref_mut_back a4
        ok (seed1, { self with secret := s })
      else
        let (a2, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) secret
        let s2 := alloc.vec.Vec.deref v1
        let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
        let a3 := to_slice_mut_back s3
        let seed1 := deref_mut_back a3
        ok (seed1, { self with secret := s })
    else ok (seed, self)
  else ok (seed, self)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::close]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.close
  (self : sealed.party.Layer) (ch : channel.Channel) (last : Bool)
  (message : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × sealed.party.Layer)
  := do
  let among ← sealed.taggers ch.group ch.round
  let s := alloc.vec.Vec.deref among
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) message
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v
  let (out, due) ←
    sealed.close ch suite.VIEW_TAG suite.VIEW_STREAM ch.view s last s2
  ok (out, { self with due })

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::send]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.send
  (self : sealed.party.Layer) (ch : channel.Channel) (last : Bool)
  (message : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × sealed.party.Layer)
  := do
  if self.on
  then
    if ch.round >= 3#usize
    then sealed.party.Layer.close self ch last message
    else ok (message, self)
  else ok (message, self)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::handed]: loop body 0:
    Source: 'moulin/majority/src/sealed/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.party.Layer.handed_loop.body
  (g : group.Group) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (tags : Slice Std.U8) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some k =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others k
    let due ←
      sealed.expected
        {
          group := g,
          me := i,
          session := a,
          view := a1,
          round := i1,
          pair_keys := s,
          tail := v,
          session_keys := s1,
          fields := v1,
          listed := v2
        } i2
    let a2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 48#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) due
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let i3 ← sealed.MARK * k
    let i4 ← k + 1#usize
    let i5 ← sealed.MARK * i4
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) tags { start := i3, «end» := i5 }
    let b ← channel.same s2 s3
    if b
    then ok (cont (iter1, first))
    else
      let i6 ← group.Group.size g
      if first = i6
      then
        let first1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            others k
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::handed]: loop 0:
    Source: 'moulin/majority/src/sealed/party.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.party.Layer.handed_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec wire.Field)
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  (tags : Slice Std.U8) (others : alloc.vec.Vec Std.Usize) (first : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, first1) => sealed.party.Layer.handed_loop.body g i a a1 i1 s v
      s1 v1 v2 tags others iter1 first1)
    (iter, first)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::handed]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.handed
  (self : sealed.party.Layer) (ch : channel.Channel) (tags : Slice Std.U8) :
  Result Abort
  := do
  let i ← group.Group.size ch.group
  let v ← group.span 0#usize i
  let s := alloc.vec.Vec.deref v
  let others ← group.without s ch.me
  let first ← group.Group.size ch.group
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.due
  let b ← alloc.vec.Vec.is_empty Global v1
  if b
  then ok Abort.OutOfTurn
  else
    let i1 := Slice.len tags
    let i2 := alloc.vec.Vec.len others
    let i3 ← sealed.MARK * i2
    if i1 != i3
    then ok Abort.OutOfTurn
    else
      let i4 := alloc.vec.Vec.len others
      let first1 ←
        sealed.party.Layer.handed_loop { start := 0#usize, «end» := i4 }
          ch.group ch.me ch.session ch.view ch.round ch.pair_keys ch.tail
          ch.session_keys ch.fields ch.listed tags others first
      let i5 ← group.Group.size ch.group
      if first1 < i5
      then let i6 ← group.Group.point ch.group first1
           ok (Abort.Complaint i6)
      else ok Abort.OutOfTurn

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Layer}::idle]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Layer.idle
  (self : sealed.party.Layer) (ch : channel.Channel) (last : Bool)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) ×
    sealed.party.Layer × channel.Channel)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.due
  let b ← alloc.vec.Vec.is_empty Global v
  let r ← require (¬ b) Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self1, ch1) ← sealed.party.Layer.take self ch incoming
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
          { «end» := val }
      let a ← wire.parts s
      let start ← Array.index_usize a 0#usize
      let «end» ← Array.index_usize a 1#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start, «end» }
      let s2 := alloc.vec.Vec.deref ch1.tail
      let a1 ← channel.chained ch1.view s1 s2
      let i ← ch1.round + 1#usize
      let (v1, self2) ←
        sealed.party.Layer.close self1 { ch1 with view := a1, round := i } last
          (alloc.vec.Vec.new Std.U8)
      ok (core.result.Result.Ok v1, self2, { ch1 with view := a1, round := i })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self1, ch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self, ch)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::start_on]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.start_on
  {P : Type} (prepareProgramInst : prepare.Program P) (share : committee.Share)
  (task : committee.Task) (source : sealed.Source) :
  Result (core.result.Result ((sealed.party.Prepare P) × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let s ← committee.Committee.key share.public.committee share.index
  let drawn ← sealed.Source.draw source task.group.kind false s
  let t ← sealed.sealed_task task
  let r ← prepare.Prepare.start_sealed prepareProgramInst share t drawn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (inner, message) := val
    let l ← sealed.party.Layer.new true
    ok (core.result.Result.Ok ({ inner, layer := l, failed := false },
      message))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((sealed.party.Prepare P) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<moulin_majority::prepare::Either>}::start]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.PrepareEither.start
  (share : committee.Share) (task : Slice Std.U8) (source : sealed.Source) :
  Result (core.result.Result ((sealed.party.Prepare prepare.Either) ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← committee.Committee.is_own share.public.committee
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sealed.inner_task task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← committee.Task.read_batch val share.public
      match o with
      | none => ok (core.result.Result.Err Abort.Task)
      | some task1 =>
        sealed.party.Prepare.start_on
          prepare.Either.Insts.Moulin_majorityPrepareProgram share task1 source
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((sealed.party.Prepare prepare.Either) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((sealed.party.Prepare prepare.Either) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::unsealed]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.unsealed
  {P : Type} (prepareProgramInst : prepare.Program P)
  (inner : prepare.Prepare P) :
  Result (sealed.party.Prepare P)
  := do
  let l ← sealed.party.Layer.new false
  ok { inner, layer := l, failed := false }

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::early]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.early
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.party.Prepare P) :
  Result prepare.Early
  := do
  prepare.Prepare.impl.early prepareProgramInst self.inner

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::round]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.round
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.party.Prepare P) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step (Option sign.Batch)) Abort) ×
    (sealed.party.Prepare P))
  := do
  let (b, b1) := core.mem.replace self.failed true
  let r ← require (¬ b) Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (c, channel_back) ←
      prepare.Prepare.channel prepareProgramInst self.inner
    let (taken, l, c1) ← sealed.party.Layer.take self.layer c incoming
    let b2 ← core.result.Result.is_err taken
    let p ←
      if b2
      then
        do
        let p1 := channel_back c1
        let (c2, channel_back1) ← prepare.Prepare.channel prepareProgramInst p1
        let c3 ← channel.Channel.close c2
        let p2 := channel_back1 c3
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let (_, p3) ← prepare.Prepare.round prepareProgramInst p2 s
        ok p3
      else ok (channel_back c1)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch taken
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
          { «end» := val }
      let (r1, p1) ← prepare.Prepare.round prepareProgramInst p s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | Step.Send message =>
          let e ← prepare.Prepare.impl.early prepareProgramInst p1
          let (v, l1) ← sealed.party.Layer.send l e.ch false message
          ok (core.result.Result.Ok (Step.Send v),
            { inner := p1, layer := l1, failed := false })
        | Step.Done o message =>
          match o with
          | none =>
            let e ← prepare.Prepare.impl.early prepareProgramInst p1
            let (v, l1) ← sealed.party.Layer.send l e.ch true message
            ok (core.result.Result.Ok (Step.Done none v),
              { inner := p1, layer := l1, failed := b1 })
          | some _ =>
            ok (core.result.Result.Ok val1,
              { inner := p1, layer := l, failed := b1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
        ok (r2, { inner := p1, layer := l, failed := b1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
      ok (r1, { inner := p, layer := l, failed := b1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step (Option sign.Batch)) (core.convert.FromSame Abort) residual
    ok (r1, { self with failed := b1 })

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::last]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.last
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.party.Prepare P) (ch : channel.Channel)
  (message : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (sealed.party.Prepare P))
  := do
  if self.layer.on
  then
    let (message1, l) ← sealed.party.Layer.close self.layer ch true message
    ok (message1, { self with layer := l })
  else ok (message, self)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::handed]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.handed
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.party.Prepare P) (tags : Slice Std.U8) :
  Result Abort
  := do
  if self.failed
  then ok Abort.OutOfTurn
  else
    let e ← prepare.Prepare.impl.early prepareProgramInst self.inner
    sealed.party.Layer.handed self.layer e.ch tags

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::is_early]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.is_early
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.party.Prepare P) :
  Result Bool
  := do
  prepare.Prepare.is_early prepareProgramInst self.inner

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Prepare<P>}::disclose]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Prepare.disclose
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.party.Prepare P) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  if self.layer.on
  then
    if self.failed
    then ok none
    else
      let e ← prepare.Prepare.impl.early prepareProgramInst self.inner
      let ch ← channel.Channel.rest e.ch
      let o ← prepare.Prepare.disclose prepareProgramInst self.inner
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let shown ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) val
        let i ← group.Group.size ch.group
        let v ← group.span 0#usize i
        let s := alloc.vec.Vec.deref v
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) shown
        let s1 := alloc.vec.Vec.deref v1
        let (v2, _) ←
          sealed.close ch suite.FAILED_TAG suite.FAILED_STREAM ch.session s
            true s1
        ok (some v2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
  else prepare.Prepare.disclose prepareProgramInst self.inner

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::KeyGen}::start]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.KeyGen.start
  (committee1 : committee.Committee) (kem_seed : Array Std.U8 64#usize)
  (task : Slice Std.U8) (source : sealed.Source) :
  Result (core.result.Result (sealed.party.KeyGen × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let b ← committee.Committee.is_own committee1
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sealed.party.Layer.keygen committee1 kem_seed task source
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (inner, layer, message) := val
      ok (core.result.Result.Ok ({ inner, layer }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.party.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.party.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::KeyGen}::unsealed]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.KeyGen.unsealed
  (inner : keygen.KeyGen) (seed : Array Std.U8 64#usize) :
  Result sealed.party.KeyGen
  := do
  let l ← sealed.party.Layer.off seed
  ok { inner, layer := l }

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::KeyGen}::round]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.KeyGen.round
  (self : sealed.party.KeyGen) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step committee.Share) Abort) ×
    sealed.party.KeyGen)
  := do
  let (r, l, c) ← sealed.party.Layer.take self.layer self.inner.ch incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let inner ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    let (seed, l1) ← sealed.party.Layer.wide_seed l c inner
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let (r1, kg) ← keygen.KeyGen.round { self.inner with ch := c } inner a
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | Step.Send message =>
        let (v, l2) ← sealed.party.Layer.send l1 kg.ch false message
        ok (core.result.Result.Ok (Step.Send v), { inner := kg, layer := l2 })
      | Step.Done share message =>
        let (v, l2) ← sealed.party.Layer.send l1 kg.ch false message
        ok (core.result.Result.Ok (Step.Done share v),
          { inner := kg, layer := l2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step committee.Share) (core.convert.FromSame Abort) residual
      ok (r2, { inner := kg, layer := l1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step committee.Share) (core.convert.FromSame Abort) residual
    ok (r1, { inner := { self.inner with ch := c }, layer := l })

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::KeyGen}::confirm]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.KeyGen.confirm
  (self : sealed.party.KeyGen) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let (r, _, c) ← sealed.party.Layer.take self.layer self.inner.ch incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    keygen.KeyGen.confirm { self.inner with ch := c } s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::task]: loop body 1:
    Source: 'moulin/majority/src/sealed/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.party.Reshare.task_loop0_loop0.body
  (c : committee.Committee) («to» : committee.Committee) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some j =>
    if apart
    then
      let i1 ← lift (UScalar.cast .U8 i)
      let s ← committee.Committee.key «to» i1
      let i2 ← lift (UScalar.cast .U8 j)
      let s1 ← committee.Committee.key c i2
      let apart1 ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      ok (cont (iter1, apart1))
    else ok (cont (iter1, false))

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::task]: loop 1:
    Source: 'moulin/majority/src/sealed/party.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.party.Reshare.task_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (c : committee.Committee)
  («to» : committee.Committee) (apart : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => sealed.party.Reshare.task_loop0_loop0.body c «to» i
      iter1 apart1)
    (iter, apart)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::task]: loop body 0:
    Source: 'moulin/majority/src/sealed/party.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.sealed.party.Reshare.task_loop0.body
  (c : committee.Committee) («to» : committee.Committee)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some i =>
    let i1 ← committee.Committee.n c
    let i2 ← i1 + 1#usize
    let apart1 ←
      sealed.party.Reshare.task_loop0_loop0 { start := 1#usize, «end» := i2 } c
        «to» apart i
    ok (cont (iter1, apart1))

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::task]: loop 0:
    Source: 'moulin/majority/src/sealed/party.rs' -/
@[rust_loop]
def _root_.moulin_majority.sealed.party.Reshare.task_loop0
  (iter : core.ops.range.Range Std.Usize) (c : committee.Committee)
  («to» : committee.Committee) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => sealed.party.Reshare.task_loop0.body c «to» iter1
      apart1)
    (iter, apart)

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::task]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Reshare.task
  (bytes : Slice Std.U8) («from» : committee.Shared)
  («to» : committee.Committee) :
  Result (core.result.Result committee.Task Abort)
  := do
  let b ← committee.Committee.is_own «from».committee
  let apart ← if b
              then committee.Committee.is_own «to»
              else ok false
  let i ← committee.Committee.n «to»
  let i1 ← i + 1#usize
  let apart1 ←
    sealed.party.Reshare.task_loop0 { start := 1#usize, «end» := i1 }
      «from».committee «to» apart
  let r ← require apart1 Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sealed.inner_task bytes
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← committee.Task.read_reshare val «from» «to»
      match o with
      | none => ok (core.result.Result.Err Abort.Task)
      | some task =>
        let t ← sealed.sealed_task task
        ok (core.result.Result.Ok t)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        committee.Task (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      committee.Task (core.convert.FromSame Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::give]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Reshare.give
  (share : committee.Share) («to» : committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (source : sealed.Source) :
  Result (core.result.Result (sealed.party.Reshare × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← sealed.party.Reshare.task task share.public «to»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let keys ← prepare.placed share val.group
    let v ← ext.kem_key kem_seed
    let s := alloc.vec.Vec.deref v
    let drawn ← sealed.Source.draw source val.group.kind false s
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) drawn
    let s1 := alloc.vec.Vec.deref v1
    let r1 ←
      pairs.Greeting.sealed val share.public.committee «to» false kem_seed keys
        s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (c, _, _) := val1
      let i ← group.Group.point val.group c.me
      let r2 ← require (i = share.index) Abort.Task
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (inner, message) ← reshare.Reshare.new val share.public «to» val1
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
        let s2 := alloc.vec.Vec.deref v2
        let v3 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s2
        let s3 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
        let s4 := alloc.vec.Vec.deref v4
        let v5 ←
          alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone s4
        let s5 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
        let l ← sealed.party.Layer.new true
        ok (core.result.Result.Ok
          ({ inner := { inner with held := (s3, s5) }, layer := l }, message))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sealed.party.Reshare × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.party.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.party.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::take]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Reshare.take
  («from» : committee.Shared) («to» : committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (source : sealed.Source) :
  Result (core.result.Result (sealed.party.Reshare × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← sealed.party.Reshare.task task «from» «to»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← ext.kem_key kem_seed
    let s := alloc.vec.Vec.deref v
    let drawn ← sealed.Source.draw source val.group.kind true s
    let s1 ← channel.empty
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) drawn
    let s2 := alloc.vec.Vec.deref v1
    let r1 ←
      pairs.Greeting.sealed val «from».committee «to» true kem_seed s1 s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (inner, message) ← reshare.Reshare.new val «from» «to» val1
      let l ← sealed.party.Layer.new true
      ok (core.result.Result.Ok ({ inner, layer := l }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.party.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.party.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::unsealed]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Reshare.unsealed
  (inner : reshare.Reshare) : Result sealed.party.Reshare := do
  let l ← sealed.party.Layer.new false
  ok { inner, layer := l }

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::round]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Reshare.round
  (self : sealed.party.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Step (Option committee.Share)) Abort) ×
    sealed.party.Reshare)
  := do
  let (r, l, c) ← sealed.party.Layer.take self.layer self.inner.ch incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    let (r1, r2) ← reshare.Reshare.step { self.inner with ch := c } s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | Step.Send message =>
        let (v, l1) ← sealed.party.Layer.send l r2.ch false message
        ok (core.result.Result.Ok (Step.Send v), { inner := r2, layer := l1 })
      | Step.Done share message =>
        let b := core.option.Option.is_none share
        let (message1, l1) ← sealed.party.Layer.send l r2.ch b message
        let b1 := core.option.Option.is_none share
        if b1
        then
          let s1 ← channel.empty
          let s2 ← channel.empty
          ok (core.result.Result.Ok (Step.Done share message1),
            {
              inner := { r2 with ch := { r2.ch with pair_keys := s1 } },
              layer := { l1 with due := s2 }
            })
        else
          ok (core.result.Result.Ok (Step.Done share message1),
            { inner := r2, layer := l1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Step (Option committee.Share)) (core.convert.FromSame Abort)
          residual
      ok (r3, { inner := r2, layer := l })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Step (Option committee.Share)) (core.convert.FromSame Abort) residual
    ok (r1, { inner := { self.inner with ch := c }, layer := l })

/-- [moulin_majority::sealed::party::{moulin_majority::sealed::party::Reshare}::confirm]:
    Source: 'moulin/majority/src/sealed/party.rs' -/
def _root_.moulin_majority.sealed.party.Reshare.confirm
  (self : sealed.party.Reshare) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let (r, _, c) ← sealed.party.Layer.take self.layer self.inner.ch incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    reshare.Reshare.confirm { self.inner with ch := c } s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

end moulin_majority
