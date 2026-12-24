-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingStreams.Types
import Rust.GlazeLastingStreams.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::tested]: loop body 0:
    Source: 'glaze/lasting/src/member.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.member.Member.tested_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j => let all1 ← alloc.vec.Vec.push all j
              ok (cont (iter1, all1))

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::tested]: loop 0:
    Source: 'glaze/lasting/src/member.rs' -/
@[rust_loop]
def _root_.glaze_lasting.member.Member.tested_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => member.Member.tested_loop.body iter1 all1)
    (iter, all)

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::tested]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.tested
  (key : Array Std.U8 64#usize) (party : Std.Usize) (threshold : Std.Usize)
  (pairs1 : Slice (Array Std.U8 32#usize)) :
  Result (core.result.Result member.Member error.Abort)
  := do
  let n := Slice.len pairs1
  let b : Bool ←
    if 2#usize <= threshold
    then
      if threshold <= n
      then
        if 4#usize <= n
        then if n <= params.MOST_PARTIES
             then ok (party < n)
             else ok false
        else ok false
      else ok false
    else ok false
  let r ← error.check error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let all := alloc.vec.Vec.with_capacity Std.Usize n
    let all1 ← member.Member.tested_loop { start := 0#usize, «end» := n } all
    let s := alloc.vec.Vec.deref all1
    let b1 ← glaze.session.pairs_apart pairs1 s core.num.Usize.MAX
    let r1 ← error.check error.Abort.Task b1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 32#usize
          core.clone.CloneU8) pairs1
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) v
      ok (core.result.Result.Ok { key, party, threshold, pairs := z })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        member.Member (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      member.Member (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::of]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.of
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key) :
  Result (core.result.Result member.Member error.Abort)
  := do
  let b ← glaze_joined.keys.Key.serves key group
  let b1 : Bool ←
    if b
    then
      do
      let gp ←
        glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
      let b2 ← glaze_joined.form.Form.bare gp.row.form
      if b2
      then
        let gp1 ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
        ok (gp1.row.form.level = 192#u8)
      else ok false
    else ok false
  let r ← error.check error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let gp ←
      glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
    let kp2 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let s := alloc.vec.Vec.deref kp2.pairs
    member.Member.tested kp.group kp1.id gp.row.core.t s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      member.Member (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::key]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.impl.key
  (self : member.Member) : Result (Array Std.U8 64#usize) := do
  ok self.key

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::party]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.impl.party (self : member.Member) : Result Std.Usize := do
  ok self.party

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::threshold]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.impl.threshold
  (self : member.Member) : Result Std.Usize := do
  ok self.threshold

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::parties]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.parties (self : member.Member) : Result Std.Usize := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.pairs
  ok (alloc.vec.Vec.len v)

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::digest]: loop body 0:
    Source: 'glaze/lasting/src/member.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.member.Member.digest_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) all
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 j
    let s ← lift (Array.to_slice a)
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let all1 := deref_mut_back v2
    ok (cont (iter1, all1))

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::digest]: loop 0:
    Source: 'glaze/lasting/src/member.rs' -/
@[rust_loop]
def _root_.glaze_lasting.member.Member.digest_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, all1) => member.Member.digest_loop.body z iter1 all1)
    (iter, all)

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::digest]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.digest
  (self : member.Member) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.pairs
  let i := alloc.vec.Vec.len v
  let i1 ← 32#usize * i
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
  let all ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.pairs
  let i2 := alloc.vec.Vec.len v2
  let all1 ←
    member.Member.digest_loop { start := 0#usize, «end» := i2 } self.pairs all
  let s ← lift (Array.to_slice self.key)
  let i3 ← lift (UScalar.cast .U8 self.party)
  let i4 ← lift (UScalar.cast .U8 self.threshold)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i3, i4 ]))
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) all1
  let s2 := alloc.vec.Vec.deref v3
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/member") s3
  let (a, _) ← glaze.draw.Draw.key d
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [glaze_lasting::member::{glaze_lasting::member::Member}::pair]:
    Source: 'glaze/lasting/src/member.rs' -/
def _root_.glaze_lasting.member.Member.pair
  (self : member.Member) (j : Std.Usize) : Result (Array Std.U8 32#usize) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.pairs
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
    32#usize)) v j

end glaze_lasting
