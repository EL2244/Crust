-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Dealt
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.EngineDeal
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Key
import Rust.MoulinMajorityFull.Funs.KeyKemExchange
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.Moved
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Resharing
import Rust.MoulinMajorityFull.Types.ResharingApproval
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::resharing::gap]: loop body 0:
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.resharing.gap_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (old : Slice F) (new : Slice F)
  (iter : core.ops.range.Range Std.Usize) (gap : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some i =>
    let t ← Slice.index_usize old i
    let t1 ← Slice.index_usize new i
    let t2 ← fieldScalarInst.coreopsarithSubInst.sub t t1
    let gap1 ← alloc.vec.Vec.push gap t2
    ok (cont (iter1, gap1))

/-- [moulin_majority_full::resharing::gap]: loop 0:
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.resharing.gap_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (old : Slice F) (new : Slice F)
  (gap : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, gap1) => resharing.gap_loop.body fieldScalarInst old new iter1
      gap1)
    (iter, gap)

/-- [moulin_majority_full::resharing::gap]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.gap
  {F : Type} (fieldScalarInst : field.Scalar F) (old : Slice F) (new : Slice F)
  :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len old
  let i1 := Slice.len new
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let gap := alloc.vec.Vec.with_capacity F count
  resharing.gap_loop fieldScalarInst { start := 0#usize, «end» := count } old
    new gap

/-- [moulin_majority_full::resharing::differ]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.differ
  {F : Type} {W : Type} (fieldScalarInst : field.Scalar F) (fieldElementInst :
  field.Element W F) (received : link.received.Received) (vector : Std.Usize)
  (r : W) (d : Slice F) :
  Result (Array Bool 2#usize)
  := do
  let (old, old_fits) ←
    key.at_zero fieldScalarInst received 0#usize quorum.Side.Old vector
  let (new, new_fits) ←
    key.at_zero fieldScalarInst received 0#usize quorum.Side.New vector
  let s := alloc.vec.Vec.deref old
  let s1 := alloc.vec.Vec.deref new
  let v ← resharing.gap fieldScalarInst s s1
  let s2 := alloc.vec.Vec.deref v
  let v1 ← wire.write_values fieldScalarInst s2
  let s3 ← lift (Array.to_slice (Std.Array.empty F))
  let s4 ← engine.check.fit_sum fieldScalarInst fieldElementInst r s3 d
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s4
  let b ← alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v1 v2
  ok (Array.make 2#usize [ old_fits && new_fits, b ])

/-- [moulin_majority_full::resharing::ELEMENTS]
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.resharing.ELEMENTS : Result (Array wire.Vector 2#usize) := do
  let v ←
    wire.Vector.values
      (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
        16#usize
        7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)
  let v1 ←
    wire.Vector.values_q
      (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
        32#usize
        5#usize
        field.Fq.Insts.Moulin_majority_fullFieldScalar)
  ok (Array.make 2#usize [ v, v1 ])

/-- [moulin_majority_full::resharing::rows]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.rows : Result (alloc.vec.Vec wire.Field) := do
  let a ← resharing.ELEMENTS
  let f ← wire.Field.new (wire.Route.Echo wire.Name.Rows) a
  let f1 ← wire.Field.between f quorum.Side.All quorum.Side.New
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::resharing::{moulin_majority_full::resharing::Opened}::test]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.Opened.test
  {R : Type} (prepRunningInst : prep.Running R) (self : resharing.Opened)
  (role : R) (entry : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit End) × R)
  := do
  let v ← resharing.rows
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ entry ] : Array
      (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (r, role1) ← prepRunningInst.carry role v ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (e, e1) := self.r
    let (v1, v2) := self.d
    let s := alloc.vec.Vec.deref v1
    let a ←
      resharing.differ field.Fp.Insts.Moulin_majority_fullFieldScalar
        (field.Ext.Insts.Moulin_majority_fullFieldElement 16#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar) val 0#usize e s
    let s1 := alloc.vec.Vec.deref v2
    let a1 ←
      resharing.differ field.Fq.Insts.Moulin_majority_fullFieldScalar
        (field.Ext.Insts.Moulin_majority_fullFieldElement 32#usize 5#usize
        field.Fq.Insts.Moulin_majority_fullFieldScalar) val 1#usize e1 s1
    let fits ← Array.index_usize a 0#usize
    let ties ← Array.index_usize a 1#usize
    let fits_q ← Array.index_usize a1 0#usize
    let ties_q ← Array.index_usize a1 1#usize
    if fits
    then
      let r1 ← check Test.OpenedDegree fits_q
      let (r2, role2) ← prepRunningInst.noted role1 key.LISTS r1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if ties
        then
          let r3 ← check Test.ResharedRows ties_q
          prepRunningInst.noted role2 key.TIES r3
        else
          let r3 ← check Test.ResharedRows false
          prepRunningInst.noted role2 key.TIES r3
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame End) residual
        ok (r3, role2)
    else
      let r1 ← check Test.OpenedDegree false
      let (r2, role2) ← prepRunningInst.noted role1 key.LISTS r1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if ties
        then
          let r3 ← check Test.ResharedRows ties_q
          prepRunningInst.noted role2 key.TIES r3
        else
          let r3 ← check Test.ResharedRows false
          prepRunningInst.noted role2 key.TIES r3
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame End) residual
        ok (r3, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::resharing::MOVED]
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.resharing.MOVED : Result (Array Std.Usize 2#usize) := do
  let i ←
    key_share.SHARE +
      (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
        16#usize
        7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)
  let i1 ← key_share.SHARE_Q
  let i2 ←
    i1 +
      (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
        32#usize
        5#usize
        field.Fq.Insts.Moulin_majority_fullFieldScalar)
  ok (Array.make 2#usize [ i, i2 ])

/-- [moulin_majority_full::resharing::open]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.open
  {R : Type} (prepRunningInst : prep.Running R) (role : R)
  (sent : alloc.vec.Vec Std.U8) (coins : secret.Secret (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result resharing.Opened End) × R)
  := do
  let a ← resharing.MOVED
  let (r, role1) ← moved.sums prepRunningInst role a sent
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 ← resharing.ELEMENTS
    let f ← wire.Field.new (wire.Route.Echo wire.Name.Coin) a1
    let field1 ← wire.Field.between f quorum.Side.Old quorum.Side.All
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ field1 ] : Array
        wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (v, _) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) coins
    let (v1, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    let (r1, role2) ← prepRunningInst.carry role1 ret ret1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ←
        key.coin field.Fp.Insts.Moulin_majority_fullFieldScalar val1 0#usize
          0#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          key.coin field.Fq.Insts.Moulin_majority_fullFieldScalar val1 0#usize
            1#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, fits) := val2
          let (r_q, fits_q) := val3
          if fits
          then
            let r5 ← check Test.OpenedDegree fits_q
            let (r6, role3) ← prepRunningInst.noted role2 key.COINS r5
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s := alloc.vec.Vec.deref r4
              let e ←
                field.Ext.Insts.Moulin_majority_fullFieldElement.read 16#usize
                  7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar s
                  0#usize
              let s1 := alloc.vec.Vec.deref r_q
              let e1 ←
                field.Ext.Insts.Moulin_majority_fullFieldElement.read 32#usize
                  5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar s1
                  0#usize
              ok (core.result.Result.Ok { d := val, r := (e, e1) }, role3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  resharing.Opened (core.convert.FromSame End) residual
              ok (r7, role3)
          else
            let r5 ← check Test.OpenedDegree false
            let (r6, role3) ← prepRunningInst.noted role2 key.COINS r5
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s := alloc.vec.Vec.deref r4
              let e ←
                field.Ext.Insts.Moulin_majority_fullFieldElement.read 16#usize
                  7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar s
                  0#usize
              let s1 := alloc.vec.Vec.deref r_q
              let e1 ←
                field.Ext.Insts.Moulin_majority_fullFieldElement.read 32#usize
                  5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar s1
                  0#usize
              ok (core.result.Result.Ok { d := val, r := (e, e1) }, role3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  resharing.Opened (core.convert.FromSame End) residual
              ok (r7, role3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              resharing.Opened (core.convert.FromSame End) residual
          ok (r4, role2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            resharing.Opened (core.convert.FromSame End) residual
        ok (r3, role2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          resharing.Opened (core.convert.FromSame End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        resharing.Opened (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::resharing::stored]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.stored : Result (alloc.vec.Vec wire.Field) := do
  rounds.between wire.Name.Stored quorum.Side.New quorum.Side.New

/-- [moulin_majority_full::resharing::dealt]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.dealt : Result (alloc.vec.Vec wire.Field) := do
  rounds.between wire.Name.Dealt quorum.Side.All quorum.Side.All

/-- [moulin_majority_full::resharing::deals]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.deals : Result dealt.Deals := do
  let i ← key_share.SHARE_Q
  dealt.Deals.resharing (Array.make 2#usize [ key_share.SHARE, i ])

/-- [moulin_majority_full::resharing::ciphertext]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.ciphertext
  («from» : quorum.Side) («to» : quorum.Side) : Result wire.Field := do
  let v ← wire.Vector.bytes rounds.CIPHERTEXT
  let f ← wire.Field.new wire.Route.Direct (Array.make 1#usize [ v ])
  wire.Field.between f «from» «to»

/-- [moulin_majority_full::resharing::first]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.first : Result (alloc.vec.Vec wire.Field) := do
  let f ← rounds.nonces
  let f1 ← resharing.ciphertext quorum.Side.Old quorum.Side.New
  let f2 ← resharing.ciphertext quorum.Side.New quorum.Side.All
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, f2 ] : Array
      wire.Field 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_majority_full::resharing::task]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.task
  (committee : Array Std.U8 64#usize) (parties : Slice Std.U8)
  (key_share1 : Array Std.U8 64#usize) (key1 : fips.PublicKey)
  (new : key_share.Committee) :
  Result task.Task
  := do
  let parties1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 parties
  let a ← key_share.Committee.hash new
  let a1 ← key_share.key_hash key1
  let i := alloc.vec.Vec.len parties1
  let w ← lift (UScalar.cast .U8 i)
  ok
    {
      kind := task.Kind.Resharing,
      attempts := 0#u8,
      committee,
      parties := parties1,
      key_share := (some key_share1),
      new := (some a),
      key := (some a1),
      k := 1#u8,
      w
    }

/-- [moulin_majority_full::resharing::plus]: loop body 0:
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.resharing.plus_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (masks : Slice F)
  (sums : Slice F) (iter : core.ops.range.Range Std.Usize)
  (share : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some i =>
    let t ← Slice.index_usize masks i
    let t1 ← Slice.index_usize sums i
    let t2 ← fieldScalarInst.coreopsarithAddInst.add t t1
    let share1 ←
      secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst share t2
    ok (cont (iter1, share1))

/-- [moulin_majority_full::resharing::plus]: loop 0:
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.resharing.plus_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (masks : Slice F) (sums : Slice F)
  (share : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, share1) => resharing.plus_loop.body fieldScalarInst masks sums
      iter1 share1)
    (iter, share)

/-- [moulin_majority_full::resharing::plus]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.plus
  {F : Type} (fieldScalarInst : field.Scalar F) (masks : Slice F)
  (sums : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len masks
  let i1 := Slice.len sums
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let v := alloc.vec.Vec.with_capacity F count
  let share ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  resharing.plus_loop fieldScalarInst { start := 0#usize, «end» := count }
    masks sums share

/-- [moulin_majority_full::resharing::shifted]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.shifted
  {F : Type} (fieldScalarInst : field.Scalar F) (masks : Slice F)
  (sums : Slice F) (degree : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len masks
  let i1 ← i - degree
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) masks { «end» := i1 }
  resharing.plus fieldScalarInst s sums

/-- [moulin_majority_full::resharing::deal]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.deal
  (link1 : link.Link) :
  Result ((core.result.Result (dealt.Points × ((secret.Secret (alloc.vec.Vec
    field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)))) End) × link.Link)
  := do
  let deals ← resharing.deals
  let (own, data) ← dealt.Deals.send deals link1
  let d ← Array.index_usize deals 1#usize
  let (_, (s, s1)) := own
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let s2 := alloc.vec.Vec.deref v
  let s3 ←
    engine.deal.Deal.totals field.Fp.Insts.Moulin_majority_fullFieldScalar d
      link1 s2
  let d1 ← Array.index_usize deals 1#usize
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
  let s4 := alloc.vec.Vec.deref v1
  let s5 ←
    engine.deal.Deal.totals field.Fq.Insts.Moulin_majority_fullFieldScalar d1
      link1 s4
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let v2 ← dealt.Deals.fields deals q
  let (r, link2) ← link.Link.exchange link1 v2 data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let points ← dealt.Deals.take_at deals link2 own val 0#usize
    core.mem.drop val
    let link3 ← link.Link.drop_run_keys link2
    let v3 ← resharing.dealt
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ]
        : Array (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (r1, link4) ← link.Link.exchange link3 v3 ret
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (points, (s3, s5)), link4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (dealt.Points × ((secret.Secret (alloc.vec.Vec field.Fp)) ×
          (secret.Secret (alloc.vec.Vec field.Fq)))) (core.convert.FromSame
          End) residual
      ok (r2, link4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (dealt.Points × ((secret.Secret (alloc.vec.Vec field.Fp)) ×
        (secret.Secret (alloc.vec.Vec field.Fq)))) (core.convert.FromSame End)
        residual
    ok (r1, link2)

/-- [moulin_majority_full::resharing::{moulin_majority_full::resharing::Opened}::formed]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.Opened.formed
  (self : resharing.Opened)
  (held : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
  (alloc.vec.Vec field.Fq)))) :
  Result (secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let entry ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
  let (e, e1) := self.r
  let s ← lift (Array.to_slice (Std.Array.empty field.Fp))
  let (s1, s2) := held
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let s3 := alloc.vec.Vec.deref v
  let s4 ←
    engine.check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar
      (field.Ext.Insts.Moulin_majority_fullFieldElement 16#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar) e s s3
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v1
  let entry1 ←
    secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes entry s5
  let s6 ← lift (Array.to_slice (Std.Array.empty field.Fq))
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
  let s7 := alloc.vec.Vec.deref v2
  let s8 ←
    engine.check.fit_sum field.Fq.Insts.Moulin_majority_fullFieldScalar
      (field.Ext.Insts.Moulin_majority_fullFieldElement 32#usize 5#usize
      field.Fq.Insts.Moulin_majority_fullFieldScalar) e1 s6 s7
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s8
  let s9 := alloc.vec.Vec.deref v3
  secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes entry1 s9

/-- [moulin_majority_full::resharing::{moulin_majority_full::resharing::Opened}::entry]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.Opened.entry
  (self : resharing.Opened)
  (held : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
  (alloc.vec.Vec field.Fq)))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let formed ← resharing.Opened.formed self held
  let (v, _) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) formed
  let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
  ok v1

/-- [moulin_majority_full::resharing::join_on]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.join_on
  (link1 : link.Link) (task1 : task.Task)
  (joining : resharing.approval.Joining) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) × link.Link)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let i ← quorum.Quorum.len q
  let i1 ← link.PAIR_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let participants := alloc.vec.Vec.len q1.old
  let a ← task.Task.hash task1
  let v1 ← resharing.first
  let (r, link2) ←
    key.kem_exchange.exchange_keys link1 task1
      (Array.make 2#usize [ joining.old, joining.new ], a) v1 keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, link3) ← resharing.deal link2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (p, _) := val
      let s ←
        secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes)
      let (r2, link4) ←
        resharing.open link.Link.Insts.Moulin_majority_fullPrepRunning link3
          (alloc.vec.Vec.new Std.U8) s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let entry ← resharing.Opened.entry val1 (p.kept, p.kept_q)
        let (r3, link5) ←
          resharing.Opened.test link.Link.Insts.Moulin_majority_fullPrepRunning
            val1 link4 entry
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i2 ← link.Link.party link5
          let pk ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global joining.key
          let pk1 ← fips.PublicKey.Insts.CoreCloneClone.clone pk
          let v2 ←
            match task1.key_share with
            | none => ok (alloc.vec.Vec.new Std.U8)
            | some key_share1 =>
              do
              let s1 ← lift (Array.to_slice key_share1)
              alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          let v3 ←
            secret.Secret.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              field.Fp.Insts.ZeroizeDefaultIsZeroes) p.kept
          let s1 := alloc.vec.Vec.deref v3
          let (v4, v5) := val1.d
          let s2 := alloc.vec.Vec.deref v4
          let s3 ←
            resharing.shifted field.Fp.Insts.Moulin_majority_fullFieldScalar s1
              s2
              (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
                16#usize
                7#usize
                field.Fp.Insts.Moulin_majority_fullFieldScalar)
          let v6 ←
            secret.Secret.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              field.Fq.Insts.ZeroizeDefaultIsZeroes) p.kept_q
          let s4 := alloc.vec.Vec.deref v6
          let s5 := alloc.vec.Vec.deref v5
          let s6 ←
            resharing.shifted field.Fq.Insts.Moulin_majority_fullFieldScalar s4
              s5
              (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
                32#usize
                5#usize
                field.Fq.Insts.Moulin_majority_fullFieldScalar)
          let s7 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link5.keys
          let v7 ←
            secret.Secret.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes) s7
          let i3 ← link.PAIR_KEY * participants
          let s8 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) v7 { start := i3 }
          let v8 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
          let s9 ←
            core.convert.IntoFrom.into (secret.Secret.Insts.CoreConvertFrom
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              U8.Insts.ZeroizeDefaultIsZeroes)) v8
          let a1 ← alloc.sync.Arc.new s9
          core.mem.drop (p.kept, p.kept_q)
          let s10 ←
            lift (Array.to_slice
              (Array.make 3#usize [ key.COINS, key.LISTS, key.TIES ]))
          let r4 ← link.Link.owes link5 s10
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r5, l) ←
              key.store link5.line
                {
                  «name» := link5.digest,
                  committee := joining.new,
                  party := i2,
                  key := pk1,
                  origin := v2,
                  share := s3,
                  share_q := s6,
                  keys := a1
                }
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let v9 ← resharing.stored
              let y ←
                lift (Std.Array.to_slice
                  (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
                  (alloc.vec.Vec Std.U8) 1#usize))
              let ret := alloc.slice.Slice.into_vec y
              let (r6, link6) ←
                link.Link.exchange { link5 with line := l } v9 ret
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let v10 ←
                  key_share.KeyShare.reported
                    {
                      «name» := link5.digest,
                      committee := joining.new,
                      party := i2,
                      key := pk1,
                      origin := v2,
                      share := s3,
                      share_q := s6,
                      keys := a1
                    }
                ok (core.result.Result.Ok v10, link6)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
                ok (r7, link6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
              ok (r6, { link5 with line := l })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
            ok (r5, link5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
          ok (r4, link5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
        ok (r3, link4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
      ok (r2, link3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, link2)

/-- [moulin_majority_full::resharing::given]: loop body 0:
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.resharing.given_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (held : Slice F)
  (parts : Slice F) (weight : F) (iter : core.ops.range.Range Std.Usize)
  (given : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done given)
  | some i =>
    let t ← Slice.index_usize held i
    let t1 ← fieldScalarInst.coreopsarithMulInst.mul weight t
    let t2 ← Slice.index_usize parts i
    let t3 ← fieldScalarInst.coreopsarithSubInst.sub t1 t2
    let given1 ←
      secret.SecretVec.push fieldScalarInst.zeroizeDefaultIsZeroesInst given t3
    ok (cont (iter1, given1))

/-- [moulin_majority_full::resharing::given]: loop 0:
    Source: 'moulin/majority-full/src/resharing.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.resharing.given_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (held : Slice F) (parts : Slice F)
  (weight : F) (given : secret.Secret (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, given1) => resharing.given_loop.body fieldScalarInst held
      parts weight iter1 given1)
    (iter, given)

/-- [moulin_majority_full::resharing::given]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.given
  {F : Type} (fieldScalarInst : field.Scalar F) (link1 : link.Link)
  (held : Slice F) (parts : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let weight ←
    quorum.Quorum.weight fieldScalarInst q quorum.Side.Old link1.place
  let i := Slice.len held
  let i1 := Slice.len parts
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let v := alloc.vec.Vec.with_capacity F count
  let given ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  resharing.given_loop fieldScalarInst { start := 0#usize, «end» := count }
    held parts weight given

/-- [moulin_majority_full::resharing::blinded]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.blinded
  {F : Type} (fieldScalarInst : field.Scalar F) (share : Slice F)
  (plain : Slice F) (degree : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let blind ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice F) plain
      { start := degree }
  let i := Slice.len share
  let i1 := Slice.len blind
  let i2 ← i + i1
  let v := alloc.vec.Vec.with_capacity F i2
  let blinded ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let blinded1 ←
    secret.SecretVec.extend_from_slice
      fieldScalarInst.zeroizeDefaultIsZeroesInst blinded share
  secret.SecretVec.extend_from_slice fieldScalarInst.zeroizeDefaultIsZeroesInst
    blinded1 blind

/-- [moulin_majority_full::resharing::reshare_old]:
    Source: 'moulin/majority-full/src/resharing.rs' -/
def _root_.moulin_majority_full.resharing.reshare_old
  (link1 : link.Link) (task1 : task.Task) (key_share1 : key_share.KeyShare)
  (new : key_share.Committee) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) End) × link.Link)
  := do
  let (a, a1) ←
    core.mem.take (alloc.sync.Arc.Insts.CoreDefaultDefault
      (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes))) key_share1.keys
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let keys ← link.placed a q
  let a2 ← task.Task.hash task1
  let v ← resharing.first
  let (r, link2) ←
    key.kem_exchange.exchange_keys link1 task1
      (Array.make 2#usize [ key_share1.committee, new ], a2) v keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← core.option.Option.ok_or task1.new End.NoRun
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link2.quorum
      key.degree_holds (new, val) q1.new_f
      let (r2, link3) ← resharing.deal link2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (points, parts) := val1
        let v1 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) key_share1.share
        let s := alloc.vec.Vec.deref v1
        let v2 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) points.plain
        let s1 := alloc.vec.Vec.deref v2
        let p ←
          resharing.blinded field.Fp.Insts.Moulin_majority_fullFieldScalar s s1
            (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
              16#usize
              7#usize
              field.Fp.Insts.Moulin_majority_fullFieldScalar)
        let v3 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) key_share1.share_q
        let s2 := alloc.vec.Vec.deref v3
        let v4 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) points.plain_q
        let s3 := alloc.vec.Vec.deref v4
        let q2 ←
          resharing.blinded field.Fq.Insts.Moulin_majority_fullFieldScalar s2
            s3
            (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
              32#usize
              5#usize
              field.Fq.Insts.Moulin_majority_fullFieldScalar)
        let v5 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) p
        let s4 := alloc.vec.Vec.deref v5
        let (s5, s6) := parts
        let v6 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) s5
        let s7 := alloc.vec.Vec.deref v6
        let s8 ←
          resharing.given field.Fp.Insts.Moulin_majority_fullFieldScalar link3
            s4 s7
        let v7 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) q2
        let s9 := alloc.vec.Vec.deref v7
        let v8 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) s6
        let s10 := alloc.vec.Vec.deref v8
        let s11 ←
          resharing.given field.Fq.Insts.Moulin_majority_fullFieldScalar link3
            s9 s10
        let formed ← moved.entry link3 s8 s11
        let (v9, _) ←
          secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) formed
        let (sent, _) ←
          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v9
        let v10 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) points.plain
        let s12 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            field.Fp) v10
            {
              «end» :=
                (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
                  16#usize
                  7#usize
                  field.Fp.Insts.Moulin_majority_fullFieldScalar)
            }
        let v11 ←
          wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s12
        let coins ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) v11
        let v12 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) points.plain_q
        let s13 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            field.Fq) v12
            {
              «end» :=
                (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
                  32#usize
                  5#usize
                  field.Fq.Insts.Moulin_majority_fullFieldScalar)
            }
        let v13 ←
          wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s13
        let s14 ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) v13
        let v14 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s14
        let s15 := alloc.vec.Vec.deref v14
        let coins1 ←
          secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes
            coins s15
        core.mem.drop ({ key_share1 with keys := a1 }, points, parts)
        let (r3, link4) ←
          resharing.open link.Link.Insts.Moulin_majority_fullPrepRunning link3
            sent coins1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s16 ← lift (Array.to_slice (Array.make 1#usize [ key.COINS ]))
          let r4 ← link.Link.owes link4 s16
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v15 ← resharing.rows
            let s17 := alloc.vec.Vec.deref v15
            let v16 ← resharing.Opened.entry val2 (p, q2)
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ v16 ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let v17 ← link.Link.last link4 s17 ret
            ok (core.result.Result.Ok v17, link4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
            ok (r5, link4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
          ok (r4, link4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
        ok (r3, link3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
      ok (r2, link2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame End) residual
    ok (r1, link2)

end moulin_majority_full
