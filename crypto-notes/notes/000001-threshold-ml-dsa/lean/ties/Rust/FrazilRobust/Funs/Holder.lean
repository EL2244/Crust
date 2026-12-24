-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Rule
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::holder::{frazil_robust::holder::Holder}::group]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holder.group (self : holder.Holder) : Result frazil.key.Group := do
  frazil.key.Share.impl.group self.share

/-- [frazil_robust::holder::{frazil_robust::holder::Holder}::holds]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holder.holds
  (self : holder.Holder) (rule1 : Std.U64) : Result Bool := do
  let (i, _) := self.without
  rule.holds i rule1

/-- [frazil_robust::holder::{frazil_robust::holder::Holder}::me]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holder.me (self : holder.Holder) : Result Std.Usize := do
  ok self.keys.me

/-- [frazil_robust::holder::fits]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.fits
  (group : frazil.key.Group) (terms : seed_engine.keys.Terms) :
  Result Bool
  := do
  if group.profile.firm
  then
    let b ← frazil.profile.Profile.valid group.profile
    if b
    then
      let b1 ← frazil.profile.Profile.fits group.profile terms
      if b1
      then
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          terms.holders group.holders
      else ok false
    else ok false
  else ok false

/-- [frazil_robust::holder::context]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.context
  (group : frazil.key.Group) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        102#u8, 114#u8, 97#u8, 122#u8, 105#u8, 108#u8, 45#u8, 114#u8, 111#u8,
        98#u8, 117#u8, 115#u8, 116#u8, 47#u8, 99#u8, 108#u8, 97#u8, 105#u8,
        109#u8
        ]))
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice group.setup)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::claimed]: loop body 0:
    Source: 'frazil-robust/src/holder.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.holder.Holders.claimed_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let i1 := alloc.vec.Vec.len v1
    let i2 ← lift (UScalar.cast .U32 i1)
    let a ← lift (core.num.U32.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s1 := alloc.vec.Vec.deref v2
    let all2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all1 s1
    ok (cont (iter1, all2))

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::claimed]: loop 0:
    Source: 'frazil-robust/src/holder.rs' -/
@[rust_loop]
def _root_.frazil_robust.holder.Holders.claimed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => holder.Holders.claimed_loop.body v iter1 all1)
    (iter, all)

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::claimed]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.claimed
  (self : holder.Holders) : Result (Array Std.U8 64#usize) := do
  let i := alloc.vec.Vec.len self.claims
  let all ←
    holder.Holders.claimed_loop { start := 0#usize, «end» := i } self.claims
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref all
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  seed_engine.hash.digest (Rust.toStr "frazil-robust/claims") s1

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::digest]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.digest
  (self : holder.Holders) : Result (Array Std.U8 64#usize) := do
  let a ← holder.Holders.claimed self
  seed_engine.firm.claims.holders self.kems a

/-- [frazil_robust::holder::roster]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.roster
  (group : frazil.key.Group) (terms : seed_engine.keys.Terms)
  (holders : holder.Holders) :
  Result (core.result.Result seed_engine.firm.claims.Roster seed_engine.Abort)
  := do
  let fits ← holder.fits group terms
  let s := alloc.vec.Vec.deref holders.claims
  let o ← seed_engine.firm.claims.Roster.new group.kid s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some out =>
    if fits
    then
      let i := alloc.vec.Vec.len holders.claims
      if i = group.profile.n
      then
        let a ← holder.Holders.digest holders
        let b ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
            group.holders
        if b
        then
          let v ← holder.context group
          let s1 := alloc.vec.Vec.deref v
          let r ← seed_engine.firm.claims.Roster.under out s1
          ok (core.result.Result.Ok r)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::holder::STACK]
    Source: 'frazil-robust/src/holder.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.holder.STACK : Result Std.Usize := 1#usize <<< 16#i32

/-- [frazil_robust::holder::{impl core::clone::Clone for frazil_robust::holder::Holders}::clone]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.Insts.CoreCloneClone.clone
  (self : holder.Holders) : Result holder.Holders := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kems
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.claims
  ok { kems := a, claims := v }

/-- Trait implementation: [frazil_robust::holder::{impl core::clone::Clone for frazil_robust::holder::Holders}]
    Source: 'frazil-robust/src/holder.rs' -/
@[reducible]
def _root_.frazil_robust.holder.Holders.Insts.CoreCloneClone : core.clone.Clone holder.Holders := {
  clone := holder.Holders.Insts.CoreCloneClone.clone
}

/-- [frazil_robust::holder::key_for_claims]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.key_for_claims
  (seed : Array Std.U8 32#usize) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let a := Array.repeat 64#usize 1#u8
  let o ← seed_engine.firm.claims.Signer.new seed 0#usize a
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, v) := val
    ok (some v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [frazil_robust::holder::gives]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.gives
  (seed : Array Std.U8 32#usize) (key : Slice Std.U8) : Result Bool := do
  let o ← holder.key_for_claims seed
  match o with
  | none => ok false
  | some own =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        own ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s key

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::new]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.new
  (kems : Array Std.U8 64#usize) (claims : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option holder.Holders)
  := do
  let a := Array.repeat 64#usize 0#u8
  let o ← seed_engine.firm.claims.Roster.new a claims
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ←
      alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU8)
        claims
    ok (some { kems, claims := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      holder.Holders residual

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::hold]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.hold
  (self : holder.Holders) (n : Std.Usize) (me : Std.Usize)
  (seed : Array Std.U8 32#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.claims
  if i = n
  then
    if me < n
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.claims me
      let s := alloc.vec.Vec.deref v
      holder.gives seed s
    else ok false
  else ok false

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::set_up]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.set_up
  (self : holder.Holders) (p : (seed_engine.keys.Terms × Std.Usize))
  (kems : Slice (alloc.vec.Vec Std.U8))
  (p1 : ((Array Std.U8 64#usize) × (Array Std.U8 32#usize)))
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (seed_engine.setup.Setup × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (terms, me) := p
  let (kem, claims) := p1
  let o ← frazil.profile.Profile.robust terms.f
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some p2 =>
    let b ← frazil.profile.Profile.fits p2 terms
    if b
    then
      let b1 ← holder.Holders.hold self terms.n me claims
      if b1
      then
        let a ← holder.Holders.claimed self
        seed_engine.setup.Setup.firm terms me (kems, a) kem fresh
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::holder::{frazil_robust::holder::Holders}::generate]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holders.generate
  (self : holder.Holders) (keys : seed_engine.keys.Keys)
  (claims : Array Std.U8 32#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let a ← holder.Holders.digest self
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      keys.terms.holders a
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let b1 ← holder.Holders.hold self keys.terms.n keys.me claims
    if b1
    then
      let r ← frazil.keygen.Keygen.firm keys fresh
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (run, salt) := val
        ok (core.result.Result.Ok (run, salt))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::holder::signer]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.signer
  (group : frazil.key.Group) (me : Std.Usize) (seed : Array Std.U8 32#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (Option (seed_engine.firm.claims.Signer × (alloc.vec.Vec Std.U8)))
  := do
  let a := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice a)
  let b ← seed_engine.hash.same s s1
  if b
  then ok none
  else
    let s2 ← lift (Array.to_slice fresh)
    let s3 ← lift (Array.to_slice group.kid)
    let s4 ← lift (Array.to_slice (Array.make 2#usize [ s2, s3 ]))
    let a1 ← seed_engine.hash.digest (Rust.toStr "frazil-robust/start") s4
    let start ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) start
    let o ← seed_engine.firm.claims.Signer.new seed me a2
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (signer, own) := val
      let v ← holder.context group
      let s5 := alloc.vec.Vec.deref v
      let s6 ← seed_engine.firm.claims.Signer.under signer s5
      ok (some (s6, own))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (seed_engine.firm.claims.Signer × (alloc.vec.Vec Std.U8)) residual

/-- [frazil_robust::holder::{frazil_robust::holder::Holder}::new]:
    Source: 'frazil-robust/src/holder.rs' -/
def _root_.frazil_robust.holder.Holder.new
  (share : frazil.key.Share) (keys : seed_engine.keys.Keys)
  (p : ((Array Std.U8 32#usize) × holder.Holders))
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result holder.Holder seed_engine.Abort)
  := do
  let (seed, all) := p
  let g ← frazil.key.Share.impl.group share
  let r ← holder.roster g keys.terms all
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let g1 ← frazil.key.Share.impl.group share
    let o ← holder.signer g1 keys.me seed fresh
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some p1 =>
      let (signer, own) := p1
      let b ← frazil.key.Share.fits share keys
      if b
      then
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) all.claims keys.me
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v own
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let g2 ← frazil.key.Share.impl.group share
          let g3 ← frazil.key.Share.impl.group share
          let i ← frazil.profile.Profile.all g3.profile
          let r1 ← seed_engine.firm.crew.Crew.new keys g2.kid i
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let g4 ← frazil.key.Share.impl.group share
            let layer ← seed_engine.firm.crew.layers keys g4.kid
            let g5 ← frazil.key.Share.impl.group share
            let table ← frazil.view.offsets g5
            ok (core.result.Result.Ok
              {
                share,
                keys,
                signer,
                roster := val,
                crew := val1,
                layer,
                table,
                without := (0#u64, 0#u64)
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              holder.Holder (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      holder.Holder (core.convert.FromSame seed_engine.Abort) residual

end frazil_robust
