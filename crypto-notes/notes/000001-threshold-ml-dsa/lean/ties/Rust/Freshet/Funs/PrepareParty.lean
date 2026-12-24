-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Card
import Rust.Freshet.Funs.Decode
import Rust.Freshet.Funs.Holding
import Rust.Freshet.Funs.Members
import Rust.Freshet.Funs.PrepareDeal
import Rust.Freshet.Funs.PrepareEcho
import Rust.Freshet.Funs.PrepareLabel
import Rust.Freshet.Funs.PrepareLot
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.PrepareSpares
import Rust.Freshet.Funs.PrepareValues
import Rust.Freshet.Funs.Setting
import Rust.Freshet.Funs.Table
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::party::join_body]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.join_body
  (sid : Array Std.U8 64#usize) (party : Std.Usize) (keys : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) members.JOIN
  let i ← lift (UScalar.cast .U8 party)
  let a ← prepare.label.join sid i keys
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [freshet::prepare::party::COMPLAINT]
    Source: 'freshet/src/prepare/party.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.party.COMPLAINT : Std.U8 := 2#u8

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::keys]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Plan.keys_loop0.body
  (v : alloc.vec.Vec Std.U8) (sid : Array Std.U8 64#usize)
  (sorted : Slice prepare.lot.Sorted) (digests : Slice (alloc.vec.Vec Std.U8))
  (openings : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (bad : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize)) × Std.U8) ((alloc.vec.Vec (Array (Array
    Std.U32 256#usize) 6#usize)) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, bad))
  | some x =>
    let i := alloc.vec.Vec.len v
    let k ← x / i
    let i1 := alloc.vec.Vec.len v
    let i2 ← x % i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← i4 - 1#usize
    let s ← Slice.index_usize sorted i5
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        s.keys k
    let i6 ← lift (UScalar.cast .Usize i3)
    let i7 ← i6 - 1#usize
    let listed ← Slice.index_usize digests i7
    let s1 := alloc.vec.Vec.deref listed
    let i8 ← prepare.shape.SEED_LEN
    let i9 ← i8 * x
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) openings
        { start := i9 }
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U32 256#usize) 6#usize)) sums k
    let (r, a2) ← prepare.lot.open_key sid i3 a s1 s2 a1
    let b ← core.result.Result.is_err r
    if b
    then let sums1 := index_mut_back a2
         ok (cont (iter1, sums1, i3))
    else let sums1 := index_mut_back a2
         ok (cont (iter1, sums1, bad))

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::keys]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Plan.keys_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (sid : Array Std.U8 64#usize) (sorted : Slice prepare.lot.Sorted)
  (digests : Slice (alloc.vec.Vec Std.U8)) (openings : Slice Std.U8)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (bad : Std.U8) :
  Result ((alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) × Std.U8)
  := do
  loop
    (fun (iter1, sums1, bad1) => prepare.party.Plan.keys_loop0.body v sid
      sorted digests openings iter1 sums1 bad1)
    (iter, sums, bad)

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::keys]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Plan.keys_loop1.body
  (group : prepare.shape.Group) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U32 256#usize) 6#usize)) sums k
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← nilas.suite.PK_LEN * k
    let i1 ← k + 1#usize
    let i2 ← nilas.suite.PK_LEN * i1
    let (s1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) out { start := i, «end» := i2 }
    let (s2, s3) ←
      mldsa.sign.split_public mldsa.params.Set.MlDsa65 group.basis.rho s s1
    let out1 := index_mut_back1 s3
    let a1 := to_slice_mut_back s2
    let sums1 := index_mut_back a1
    ok (cont (iter1, out1, sums1))

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::keys]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Plan.keys_loop1
  (iter : core.ops.range.Range Std.Usize) (group : prepare.shape.Group)
  (out : alloc.vec.Vec Std.U8)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, sums1) => prepare.party.Plan.keys_loop1.body group iter1
      out1 sums1)
    (iter, out, sums)

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::keys]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Plan.keys
  (self : prepare.party.Plan) (group : prepare.shape.Group)
  (sid : Array Std.U8 64#usize) (sorted : Slice prepare.lot.Sorted)
  (digests : Slice (alloc.vec.Vec Std.U8)) (openings : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Std.U8)
  := do
  let i := alloc.vec.Vec.len self.sums
  let i1 ← nilas.suite.PK_LEN * i
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let sums ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 6#usize
      (core.clone.CloneArray 256#usize core.clone.CloneU32)) self.sums
  let i2 := alloc.vec.Vec.len sums
  let i3 := alloc.vec.Vec.len self.makers
  let i4 ← i2 * i3
  let (sums1, bad) ←
    prepare.party.Plan.keys_loop0 { start := 0#usize, «end» := i4 } self.makers
      sid sorted digests openings sums 0#u8
  let i5 := alloc.vec.Vec.len sums1
  let out1 ←
    prepare.party.Plan.keys_loop1 { start := 0#usize, «end» := i5 } group out
      sums1
  if bad = 0#u8
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err bad)

/-- [freshet::prepare::party::table]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.table_loop.body
  (base : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some b =>
    let i ← Slice.index_usize base b
    let i1 ← lift (UScalar.cast .U8 i)
    let parties1 ← alloc.vec.Vec.push parties i1
    ok (cont (iter1, parties1))

/-- [freshet::prepare::party::table]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.table_loop
  (iter : core.ops.range.Range Std.Usize) (base : Slice Std.U32)
  (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) => prepare.party.table_loop.body base iter1
      parties1)
    (iter, parties)

/-- [freshet::prepare::party::table]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.table
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (plan : Array Std.U8 64#usize) (keys : alloc.vec.Vec Std.U8)
  (base : Slice Std.U32) (entries : Slice Std.U8) :
  Result (core.result.Result table.Table Abort)
  := do
  let i := Slice.len base
  let parties ←
    prepare.party.table_loop { start := 0#usize, «end» := i } base
      (alloc.vec.Vec.new Std.U8)
  let t ← prepare.shape.Shape.terms shape keys
  let s := alloc.vec.Vec.deref parties
  let v ← table.Table.encode plan t s entries
  let s1 := alloc.vec.Vec.deref v
  table.Table.decode group.setting s1

/-- [freshet::prepare::party::GOOD]
    Source: 'freshet/src/prepare/party.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.party.GOOD : Std.U8 := 0#u8

/-- [freshet::prepare::party::MISSING]
    Source: 'freshet/src/prepare/party.rs' -/
@[global_simps, irreducible] def _root_.freshet.prepare.party.MISSING : Std.U8 := 1#u8

/-- [freshet::prepare::party::one_time]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.one_time
  (seed : Slice Std.U8) :
  Result (core.result.Result nilas.certificate.Identity Abort)
  := do
  let a ← nilas.commit.salt_from seed 0#usize
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let o ← nilas.certificate.Identity.from_seed mldsa.params.Set.MlDsa87 a1
  match o with
  | none => ok (core.result.Result.Err Abort.Signature)
  | some key => ok (core.result.Result.Ok key)

/-- [freshet::prepare::party::hello]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.hello
  (group : prepare.shape.Group) (me : Std.Usize) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result (prepare.party.Greeted × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  if me < 1#usize
  then ok (core.result.Result.Err Abort.Members)
  else
    if me > group.setting.n
    then ok (core.result.Result.Err Abort.Members)
    else
      let i ← lift (UScalar.cast .U8 me)
      let a ← prepare.label.once_seed seed lasting group.members.hash i
      let drawn ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) drawn
      let s ← lift (Array.to_slice a1)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let once ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) once
      let s1 := alloc.vec.Vec.deref v1
      let r ← prepare.party.one_time s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 ← nilas.certificate.Identity.public_key val
        let a2 ← prepare.label.key s2
        let life ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a2
        let a3 ← prepare.shape.Group.name group
        let s3 ← lift (Array.to_slice life)
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
        ok (core.result.Result.Ok ({ group := a3, me, life, once }, v2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (prepare.party.Greeted × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::{freshet::prepare::party::Session}::on]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Session.on
  (self : prepare.party.Session) (group : prepare.shape.Group) :
  Result (core.result.Result Unit Abort)
  := do
  let a ← prepare.shape.Group.name group
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.group a
  if b
  then
    let b1 ← members.Members.fit group.members group.setting
    if b1
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Session)
  else ok (core.result.Result.Err Abort.Session)

/-- [freshet::prepare::party::{freshet::prepare::party::Greeted}::join]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Greeted.join_loop.body
  (me : Std.Usize) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (reply : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize))) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8)) ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    64#usize))) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seeds, reply, keys))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        seeds
    let i1 ← lift (UScalar.cast .U8 me)
    let i2 ← lift (UScalar.cast .U8 i)
    let a ← prepare.label.kem_seed seed lasting sid i1 i2
    let v1 ← alloc.vec.Vec.push v a
    if i = me
    then
      let a1 := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice a1)
      let keys1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s
      let seeds1 := deref_mut_back v1
      ok (cont (iter1, seeds1, reply, keys1))
    else
      let seeds1 := deref_mut_back v1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          seeds1
      let i3 ← i - 1#usize
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v2 i3
      let key ← ext.public_key a1
      let s := alloc.vec.Vec.deref key
      let a2 ← prepare.label.key s
      let s1 ← lift (Array.to_slice a2)
      let keys1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s1
      let s2 := alloc.vec.Vec.deref key
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s2
      ok (cont (iter1, seeds1, reply1, keys1))

/-- [freshet::prepare::party::{freshet::prepare::party::Greeted}::join]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Greeted.join_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize)
  (seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (reply : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, seeds1, reply1, keys1) => prepare.party.Greeted.join_loop.body
      me seed lasting sid iter1 seeds1 reply1 keys1)
    (iter, seeds, reply, keys)

/-- [freshet::prepare::party::{freshet::prepare::party::Greeted}::join]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Greeted.join
  (self : prepare.party.Greeted) (group : prepare.shape.Group)
  (shape : prepare.shape.Shape) (lives : Slice Std.U8)
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result (prepare.party.Joined × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← prepare.shape.Shape.fits shape group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len lives
    let i1 ← 64#usize * group.setting.n
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let a ← prepare.shape.Group.name group
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.group a
      if b
      then ok (core.result.Result.Err Abort.Session)
      else
        let i2 ← self.me - 1#usize
        let i3 ← 64#usize * i2
        let i4 ← 64#usize * self.me
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) lives
            { start := i3, «end» := i4 }
        let s1 ← lift (Array.to_slice self.life)
        let b1 ← range_keys.wire.equal s s1
        if b1
        then
          let v ← prepare.shape.Shape.encode shape
          let s2 := alloc.vec.Vec.deref v
          let sid ← prepare.label.session self.group lives s2
          let v1 :=
            alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) group.setting.n
          let seeds ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) v1
          let i5 ← group.setting.n + 1#usize
          let (seeds1, reply, keys) ←
            prepare.party.Greeted.join_loop { start := 1#usize, «end» := i5 }
              self.me seed lasting sid seeds (alloc.vec.Vec.new Std.U8)
              (alloc.vec.Vec.new Std.U8)
          let s3 := alloc.vec.Vec.deref keys
          let body ← prepare.party.join_body sid self.me s3
          let s4 ← prepare.shape.Shape.Insts.CoreCloneClone.clone shape
          let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 lives
          ok (core.result.Result.Ok
            ({
               session :=
                 { group := self.group, me := self.me, shape := s4, sid },
               lives := v2,
               once := self.once,
               seeds := seeds1,
               keys
             }, reply, body))
        else ok (core.result.Result.Err Abort.Session)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.Joined × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::flagged]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.flagged_loop.body
  (me : Std.Usize) (request : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (present : alloc.vec.Vec Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (present, good))
  | some l =>
    let i ← l - 1#usize
    let i1 ← Slice.index_usize request i
    let good1 ← if i1 > 1#u8
                then ok false
                else ok good
    if l != me
    then
      let i2 ← l - 1#usize
      let i3 ← Slice.index_usize request i2
      if i3 = 1#u8
      then
        let present1 ← alloc.vec.Vec.push present l
        ok (cont (iter1, present1, good1))
      else ok (cont (iter1, present, good1))
    else ok (cont (iter1, present, good1))

/-- [freshet::prepare::party::flagged]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.flagged_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (request : Slice Std.U8) (present : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, present1, good1) => prepare.party.flagged_loop.body me request
      iter1 present1 good1)
    (iter, present, good)

/-- [freshet::prepare::party::flagged]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.flagged
  (group : prepare.shape.Group) (me : Std.Usize) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let i := Slice.len request
  if i < group.setting.n
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← group.setting.n + 1#usize
    let (present, good) ←
      prepare.party.flagged_loop { start := 1#usize, «end» := i1 } me request
        (alloc.vec.Vec.new Std.Usize) true
    if good
    then ok (core.result.Result.Ok present)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::prepare::party::encapsulate_all]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.encapsulate_all_loop0.body
  (coins : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i ← 32#usize * l
    let a ← nilas.commit.salt_from coins i
    let v1 ← alloc.vec.Vec.push v a
    let z1 := deref_mut_back v1
    ok (cont (iter1, z1))

/-- [freshet::prepare::party::encapsulate_all]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.encapsulate_all_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : Slice Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, z1) => prepare.party.encapsulate_all_loop0.body coins iter1
      z1)
    (iter, z)

/-- [freshet::prepare::party::encapsulate_all]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.encapsulate_all_loop1.body
  (group : prepare.shape.Group) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (present : Slice Std.Usize) (parts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) × Bool)
    ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, z, good))
  | some j =>
    let i8 ←
      prepare.shape.Group.shown_join_len
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        }
    let i9 ← i8 * j
    let i10 ← 64#usize * group.setting.n
    let «at» ← i9 + i10
    let i11 ← «at» + prepare.shape.KEM_LEN
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) parts { start := «at», «end» := i11 }
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i12 ← Slice.index_usize present j
    let i13 ← i12 - 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v3 i13
    let o1 ← ext.seal s a1
    match o1 with
    | none => ok (cont (iter1, v1, v2, z, false))
    | some p =>
      let (ciphertext, secret) := p
      let i14 ← «at» + prepare.shape.KEM_LEN
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parts
          { start := «at», «end» := i14 }
      let a2 ← prepare.label.key s1
      let i15 ← Slice.index_usize present j
      let i16 ← i15 - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v1 i16
      let i17 ← Slice.index_usize present j
      let i18 ← i17 - 1#usize
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v2 i18
      let (v4, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          z
      let i19 ← Slice.index_usize present j
      let i20 ← i19 - 1#usize
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v4 i20
      let v5 := index_mut_back2 secret
      let z1 := deref_mut_back v5
      let v6 := index_mut_back1 ciphertext
      let v7 := index_mut_back a2
      ok (cont (iter1, v7, v6, z1, good))

/-- [freshet::prepare::party::encapsulate_all]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.encapsulate_all_loop1
  (group : prepare.shape.Group) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (present : Slice Std.Usize) (parts : Slice Std.U8)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) (good : Bool)
  :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8
    32#usize))) × Bool)
  := do
  loop
    (fun (iter1, v3, v4, z1, good1) => prepare.party.encapsulate_all_loop1.body
      group i i1 i2 i3 i4 i5 i6 i7 a v m b present parts iter1 v3 v4 z1 good1)
    (iter, v1, v2, z, good)

/-- [freshet::prepare::party::encapsulate_all]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.encapsulate_all
  (group : prepare.shape.Group) (present : Slice Std.Usize)
  (parts : Slice Std.U8) (coins : Slice Std.U8) :
  Result (core.result.Result prepare.party.Keys Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      group.setting.n
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) group.setting.n
  let v2 := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) group.setting.n
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v2
  let z1 ←
    prepare.party.encapsulate_all_loop0
      { start := 0#usize, «end» := group.setting.n } coins z
  let i := Slice.len present
  let (v3, v4, z2, good) ←
    prepare.party.encapsulate_all_loop1 group { start := 0#usize, «end» := i }
      group.setting.n group.setting.f group.setting.t group.setting.slots
      group.setting.degree group.setting.groups group.setting.bits
      group.setting.span group.setting.nonce_second group.setting.inverses
      group.members group.basis present parts v v1 z1 true
  if good
  then
    ok (core.result.Result.Ok
      { digests := v3, ciphertexts := v4, secrets := z2 })
  else ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::prepare::party::coefficients]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.coefficients_loop.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (places : Slice Std.U32)
  («at» : Std.Usize) (n : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) out
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) weights e
    let s := alloc.vec.Vec.deref v1
    let v2 ← prepare.values.blend_of rows places s «at» n
    let v3 ← alloc.vec.Vec.push v v2
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [freshet::prepare::party::coefficients]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.coefficients_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (places : Slice Std.U32)
  («at» : Std.Usize) (n : Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, out1) => prepare.party.coefficients_loop.body rows places «at»
      n weights iter1 out1)
    (iter, out)

/-- [freshet::prepare::party::coefficients]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.coefficients
  (rows : Slice (alloc.vec.Vec Std.U32)) (places : Slice Std.U32)
  (points : Slice Std.U32) («at» : Std.Usize) (n : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let weights ← prepare.values.to_coefficients points
  let i := Slice.len points
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len points
  prepare.party.coefficients_loop { start := 0#usize, «end» := i1 } rows places
    «at» n weights out

/-- [freshet::prepare::party::count_to]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.count_to_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let i1 ← i + 1#u32
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [freshet::prepare::party::count_to]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.count_to_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.party.count_to_loop.body iter1 out1)
    (iter, out)

/-- [freshet::prepare::party::count_to]:
    Source: 'freshet/src/prepare/party.rs' -/
@[reducible]
def _root_.freshet.prepare.party.count_to
  (n : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  prepare.party.count_to_loop { start := 0#usize, «end» := n }
    (alloc.vec.Vec.new Std.U32)

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::shows]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Joined.shows
  (self : prepare.party.Joined) (group : prepare.shape.Group) (l : Std.Usize)
  (part : Slice Std.U8) :
  Result Bool
  := do
  let keys ← 64#usize * group.setting.n
  let i ← self.session.me - 1#usize
  let i1 ← 64#usize * i
  let i2 ← 64#usize * self.session.me
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) part { start := i1, «end» := i2 }
  let i3 ← keys + prepare.shape.KEM_LEN
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) part { start := keys, «end» := i3 }
  let a ← prepare.label.key s1
  let s2 ← lift (Array.to_slice a)
  let b ← range_keys.wire.equal s s2
  if b
  then
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) part
        { «end» := keys }
    let v ← prepare.party.join_body self.session.sid l s3
    let s4 := alloc.vec.Vec.deref v
    let i4 ← keys + prepare.shape.KEM_LEN
    let s5 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := i4 }
    members.Members.verify group.members l s4 s5
  else ok false

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::admit]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Joined.admit_loop.body
  (a : Array Std.U8 96#usize) (i : Std.Usize) (s : prepare.shape.Shape)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v1 : alloc.vec.Vec Std.U8) (head : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a2 : Array Std.I32 6#usize)
  (v2 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (request : Slice Std.U8) (present : alloc.vec.Vec Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    if good
    then
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          present j
      let i9 ← len * j
      let i10 ← head + i9
      let i11 ← j + 1#usize
      let i12 ← len * i11
      let i13 ← head + i12
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := i10, «end» := i13 }
      let good1 ←
        prepare.party.Joined.shows
          {
            session := { group := a, me := i, shape := s, sid := a1 },
            lives := v,
            once := z,
            seeds := z1,
            keys := v1
          }
          {
            setting :=
              {
                n := head,
                f := i1,
                t := i2,
                slots := i3,
                degree := i4,
                groups := i5,
                bits := i6,
                span := i7,
                nonce_second := a2,
                inverses := v2
              },
            members := m,
            basis := b
          } i8 s1
      ok (cont (iter1, good1))
    else ok (cont (iter1, false))

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::admit]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Joined.admit_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (i : Std.Usize) (s : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v1 : alloc.vec.Vec Std.U8) (head : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a2 : Array Std.I32 6#usize)
  (v2 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (request : Slice Std.U8) (present : alloc.vec.Vec Std.Usize)
  (len : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => prepare.party.Joined.admit_loop.body a i s a1 v z z1
      v1 head i1 i2 i3 i4 i5 i6 i7 a2 v2 m b request present len iter1 good1)
    (iter, good)

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::admit]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Joined.admit
  (self : prepare.party.Joined) (group : prepare.shape.Group)
  (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let r ← prepare.party.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← prepare.party.flagged group self.session.me request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let len ← prepare.shape.Group.shown_join_len group
      let i := alloc.vec.Vec.len val
      let i1 ← i + 1#usize
      if i1 < group.setting.t
      then ok (core.result.Result.Err Abort.Session)
      else
        let i2 := Slice.len request
        let i3 := alloc.vec.Vec.len val
        let i4 ← len * i3
        let i5 ← group.setting.n + i4
        if i2 != i5
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i6 := alloc.vec.Vec.len val
          let good ←
            prepare.party.Joined.admit_loop { start := 0#usize, «end» := i6 }
              self.session.group self.session.me self.session.shape
              self.session.sid self.lives self.once self.seeds self.keys
              group.setting.n group.setting.f group.setting.t
              group.setting.slots group.setting.degree group.setting.groups
              group.setting.bits group.setting.span group.setting.nonce_second
              group.setting.inverses group.members group.basis request val len
              true
          if good
          then ok (core.result.Result.Ok val)
          else ok (core.result.Result.Err Abort.Signature)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.Usize) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::{freshet::prepare::party::Drawn}::serve]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Drawn.serve
  (self : prepare.party.Drawn) (group : prepare.shape.Group) (l : Std.Usize)
  (roots : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let i ← l - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys.ciphertexts i
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then
    if l != self.joined.session.me
    then
      let a := Array.repeat 48#usize 0#u8
      let s ← lift (Array.to_slice a)
      let roots1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 roots s
      ok (alloc.vec.Vec.new Std.U8, roots1)
    else
      let points ←
        prepare.deal.Dealing.points self.dealing group self.joined.session.me l
      let i1 ← lift (UScalar.cast .U8 self.joined.session.me)
      let i2 ← lift (UScalar.cast .U8 l)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self.keys.secrets
      let i3 ← l - 1#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 i3
      let a1 ← prepare.label.sieve self.joined.session.sid i1 i2 a
      let sieve ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 98#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) sieve
      let s := alloc.vec.Vec.deref points.high
      let v2 ← prepare.deal.leaves group self.joined.session.shape a2 s
      let s1 := alloc.vec.Vec.deref v2
      let a3 ← prepare.label.root s1
      let s2 ← lift (Array.to_slice a3)
      let roots1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 roots s2
      let out ←
        if l != self.joined.session.me
        then
          do
          let streams ←
            prepare.shape.Group.streams group self.joined.session.me l
          let count ←
            if streams
            then ok 0#usize
            else
              let i4 := alloc.vec.Vec.len points.low
              let i5 := alloc.vec.Vec.len points.high
              i4 + i5
          let i4 ← lift (UScalar.cast .U8 self.joined.session.me)
          let i5 ← lift (UScalar.cast .U8 l)
          let v3 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
              32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes))) self.keys.secrets
          let i6 ← l - 1#usize
          let a4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) v3 i6
          let stream ←
            prepare.label.stream self.joined.session.sid i4 i5 a4 count
          let i7 ← l - 1#usize
          let v4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) self.keys.ciphertexts i7
          let s3 := alloc.vec.Vec.deref v4
          prepare.deal.parcel s3 points stream streams
        else ok (alloc.vec.Vec.new Std.U8)
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) points.low
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) points.high
      ok (out, roots1)
  else
    let points ←
      prepare.deal.Dealing.points self.dealing group self.joined.session.me l
    let i1 ← lift (UScalar.cast .U8 self.joined.session.me)
    let i2 ← lift (UScalar.cast .U8 l)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.keys.secrets
    let i3 ← l - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 i3
    let a1 ← prepare.label.sieve self.joined.session.sid i1 i2 a
    let sieve ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 98#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sieve
    let s := alloc.vec.Vec.deref points.high
    let v2 ← prepare.deal.leaves group self.joined.session.shape a2 s
    let s1 := alloc.vec.Vec.deref v2
    let a3 ← prepare.label.root s1
    let s2 ← lift (Array.to_slice a3)
    let roots1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 roots s2
    let out ←
      if l != self.joined.session.me
      then
        do
        let streams ←
          prepare.shape.Group.streams group self.joined.session.me l
        let count ←
          if streams
          then ok 0#usize
          else
            let i4 := alloc.vec.Vec.len points.low
            let i5 := alloc.vec.Vec.len points.high
            i4 + i5
        let i4 ← lift (UScalar.cast .U8 self.joined.session.me)
        let i5 ← lift (UScalar.cast .U8 l)
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.keys.secrets
        let i6 ← l - 1#usize
        let a4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v3 i6
        let stream ←
          prepare.label.stream self.joined.session.sid i4 i5 a4 count
        let i7 ← l - 1#usize
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.keys.ciphertexts i7
        let s3 := alloc.vec.Vec.deref v4
        prepare.deal.parcel s3 points stream streams
      else ok (alloc.vec.Vec.new Std.U8)
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) points.low
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) points.high
    ok (out, roots1)

/-- [freshet::prepare::party::{freshet::prepare::party::Drawn}::seal]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Drawn.seal_loop0.body
  (a : Array Std.U8 96#usize) (me : Std.Usize) (s : prepare.shape.Shape)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.Usize)
  (k : prepare.party.Keys) (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U8) (n : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize) (a2 : Array Std.I32 6#usize)
  (v5 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (iter : core.ops.range.Range Std.Usize)
  (v6 : alloc.vec.Vec (Array Std.U8 98#usize)) (front : alloc.vec.Vec Std.U8)
  (roots : alloc.vec.Vec Std.U8)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 98#usize)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (prepare.party.Keys ×
    (alloc.vec.Vec (Array Std.U8 98#usize)) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, v6, front, roots, parcels))
  | some l =>
    let i7 ← lift (UScalar.cast .U8 me)
    let i8 ← lift (UScalar.cast .U8 l)
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        k.secrets
    let i9 ← l - 1#usize
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v7 i9
    let a4 ← prepare.label.link a1 i7 i8 a3
    let v8 ← alloc.vec.Vec.push v6 a4
    let (v9, roots1) ←
      prepare.party.Drawn.serve
        {
          joined :=
            {
              session := { group := a, me, shape := s, sid := a1 },
              lives := v,
              once := z,
              seeds := z1,
              keys := v1
            },
          present := v2,
          keys := k,
          rnd := z2,
          dealing := { low := z3, high := z4, digests := v3, back := v4 }
        }
        {
          setting :=
            {
              n,
              f := i,
              t := i1,
              slots := i2,
              degree := i3,
              groups := i4,
              bits := i5,
              span := i6,
              nonce_second := a2,
              inverses := v5
            },
          members := m,
          basis := b
        } l roots
    let parcels1 ← alloc.vec.Vec.push parcels v9
    let i10 ← l - 1#usize
    let v10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parcels1 i10
    let b1 ← alloc.vec.Vec.is_empty Global v10
    if b1
    then
      let a5 := Array.repeat 64#usize 0#u8
      let s1 ← lift (Array.to_slice a5)
      let front1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front s1
      ok (cont (iter1, v8, front1, roots1, parcels1))
    else
      let i11 ← l - 1#usize
      let a5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) k.digests i11
      let s1 ← lift (Array.to_slice a5)
      let i12 ← l - 1#usize
      let v11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) parcels1 i12
      let s2 := alloc.vec.Vec.deref v11
      let a6 ← prepare.label.parcel s1 s2
      let s3 ← lift (Array.to_slice a6)
      let front1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front s3
      ok (cont (iter1, v8, front1, roots1, parcels1))

/-- [freshet::prepare::party::{freshet::prepare::party::Drawn}::seal]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Drawn.seal_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (me : Std.Usize) (s : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.Usize)
  (k : prepare.party.Keys) (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U8) (n : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize) (a2 : Array Std.I32 6#usize)
  (v5 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (v6 : alloc.vec.Vec (Array Std.U8 98#usize)) (front : alloc.vec.Vec Std.U8)
  (roots : alloc.vec.Vec Std.U8)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (prepare.party.Keys × (alloc.vec.Vec (Array Std.U8 98#usize)) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v7, front1, roots1, parcels1) =>
      prepare.party.Drawn.seal_loop0.body a me s a1 v z z1 v1 v2 k z2 z3 z4 v3
      v4 n i i1 i2 i3 i4 i5 i6 a2 v5 m b iter1 v7 front1 roots1 parcels1)
    (iter, v6, front, roots, parcels)

/-- [freshet::prepare::party::{freshet::prepare::party::Drawn}::seal]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Drawn.seal_loop1.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lives : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lives)
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        j
    let i1 ← i - 1#usize
    let i2 ← 64#usize * i1
    let a ← nilas.commit.digest_from s i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        j
    let i4 ← i3 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) lives i4
    let lives1 := index_mut_back a
    ok (cont (iter1, lives1))

/-- [freshet::prepare::party::{freshet::prepare::party::Drawn}::seal]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Drawn.seal_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.Usize)
  (lives : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, lives1) => prepare.party.Drawn.seal_loop1.body v v1 iter1
      lives1)
    (iter, lives)

/-- [freshet::prepare::party::{freshet::prepare::party::Drawn}::seal]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Drawn.seal
  (self : prepare.party.Drawn) (group : prepare.shape.Group) :
  Result (core.result.Result (prepare.party.Dealt × prepare.party.Deal) Abort)
  := do
  let r ← prepare.party.Session.on self.joined.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v :=
      alloc.vec.Vec.with_capacity (Array Std.U8 98#usize) group.setting.n
    let a := Array.repeat 98#usize 0#u8
    let v1 ←
      alloc.vec.from_elem (core.clone.CloneArray 98#usize core.clone.CloneU8) a
        group.setting.n
    let v2 ← alloc.vec.from_elem core.clone.CloneBool false group.setting.n
    let s := alloc.vec.Vec.deref self.dealing.digests
    let a1 ← prepare.label.digests s
    let s1 ← lift (Array.to_slice a1)
    let front ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let s2 := alloc.vec.Vec.deref self.dealing.back
    let a2 ← prepare.label.back s2
    let s3 ← lift (Array.to_slice a2)
    let front1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front s3
    let i ← group.setting.n + 1#usize
    let (k, v3, front2, roots, parcels) ←
      prepare.party.Drawn.seal_loop0 { start := 1#usize, «end» := i }
        self.joined.session.group self.joined.session.me
        self.joined.session.shape self.joined.session.sid self.joined.lives
        self.joined.once self.joined.seeds self.joined.keys self.present
        self.keys self.rnd self.dealing.low self.dealing.high
        self.dealing.digests self.dealing.back group.setting.n group.setting.f
        group.setting.t group.setting.slots group.setting.degree
        group.setting.groups group.setting.bits group.setting.span
        group.setting.nonce_second group.setting.inverses group.members
        group.basis v front1 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    let s4 := alloc.vec.Vec.deref roots
    let front3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front2 s4
    let i1 ← lift (UScalar.cast .U8 self.joined.session.me)
    let front4 ←
      prepare.deal.Dealing.close self.dealing group self.joined.session.shape
        self.joined.session.sid i1 front3
    let i2 ← lift (UScalar.cast .U8 self.joined.session.me)
    let s5 := alloc.vec.Vec.deref front4
    let digest ← prepare.label.header self.joined.session.sid i2 s5
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.joined.once
    let s6 := alloc.vec.Vec.deref v4
    let r1 ← prepare.party.one_time s6
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 := alloc.vec.Vec.len self.dealing.digests
      let i4 ← prepare.shape.SEAL_LEN
      let i5 ← i4 + i3
      let front5 ← alloc.vec.Vec.reserve Global front4 i5
      let s7 ← nilas.certificate.Identity.public_key val
      let front6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front5 s7
      let s8 ← lift (Array.to_slice prepare.deal.DEAL)
      let s9 ← lift (Array.to_slice digest)
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.rnd
      let s10 := alloc.vec.Vec.deref v5
      let a3 ← nilas.commit.salt_from s10 0#usize
      let z ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
      let a4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let r2 ← nilas.certificate.Identity.sign val s8 s9 a4
      match r2 with
      | core.result.Result.Ok signature =>
        let z1 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
            signature
        let v6 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z1
        let s11 := alloc.vec.Vec.deref v6
        let front7 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front6 s11
        let s12 := alloc.vec.Vec.deref self.dealing.digests
        let front8 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 front7 s12
        let s13 := alloc.vec.Vec.deref front8
        ct.open_slice core.marker.CopyU8 s13
        let base ← prepare.shape.Group.low_base group self.joined.session.me
        let «at» ← prepare.shape.Shape.locks_at self.joined.session.shape group
        let v7 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
            (alloc.vec.Vec.new Std.U32) group.setting.n
        let z2 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) v7
        let v8 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
            (alloc.vec.Vec.new Std.U32) group.setting.n
        let z3 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) v8
        let v9 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) group.setting.n
        let a5 := Array.repeat 64#usize 0#u8
        let v10 ←
          alloc.vec.from_elem (core.clone.CloneArray 64#usize
            core.clone.CloneU8) a5 group.setting.n
        let a6 := Array.repeat 98#usize 0#u8
        let v11 ←
          alloc.vec.from_elem (core.clone.CloneArray 98#usize
            core.clone.CloneU8) a6 group.setting.n
        let z4 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (Array.Insts.ZeroizeZeroize 98#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) v11
        let v12 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) self.dealing.low
        let s14 := alloc.vec.Vec.deref v12
        let i6 := alloc.vec.Vec.len base
        let v13 ← prepare.party.count_to i6
        let s15 := alloc.vec.Vec.deref v13
        let s16 := alloc.vec.Vec.deref base
        let i7 ← prepare.shape.VIEW
        let i8 ← i7 * self.joined.session.shape.views
        let z5 ← prepare.party.coefficients s14 s15 s16 «at» i8
        let own ←
          prepare.deal.Dealing.points self.dealing group self.joined.session.me
            self.joined.session.me
        let i9 ← lift (UScalar.cast .U8 self.joined.session.me)
        let i10 ← lift (UScalar.cast .U8 self.joined.session.me)
        let v14 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) k.secrets
        let i11 ← self.joined.session.me - 1#usize
        let a7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 32#usize)) v14 i11
        let a8 ← prepare.label.sieve self.joined.session.sid i9 i10 a7
        let (v15, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            98#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) z4
        let i12 ← self.joined.session.me - 1#usize
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 98#usize)) v15 i12
        let (v16, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) z2
        let i13 ← self.joined.session.me - 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v16 i13
        let (v17, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) z3
        let i14 ← self.joined.session.me - 1#usize
        let (_, index_mut_back2) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v17 i14
        let i15 ← self.joined.session.me - 1#usize
        let (_, index_mut_back3) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v9 i15
        let i16 ← self.joined.session.me - 1#usize
        let (_, index_mut_back4) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) v10 i16
        let a9 := Array.repeat 64#usize 0#u8
        let lives ←
          alloc.vec.from_elem (core.clone.CloneArray 64#usize
            core.clone.CloneU8) a9 group.setting.n
        let i17 := alloc.vec.Vec.len self.present
        let v18 := index_mut_back4 digest
        let v19 := index_mut_back3 self.dealing.digests
        let v20 := index_mut_back2 own.high
        let z6 := deref_mut_back2 v20
        let v21 := index_mut_back1 own.low
        let z7 := deref_mut_back1 v21
        let v22 := index_mut_back a8
        let z8 := deref_mut_back v22
        let lives1 ←
          prepare.party.Drawn.seal_loop1 { start := 0#usize, «end» := i17 }
            self.joined.lives self.present lives
        let verdicts ←
          alloc.vec.from_elem core.clone.CloneU8 prepare.party.MISSING
            group.setting.n
        let i18 ← self.joined.session.me - 1#usize
        let (_, index_mut_back5) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U8) verdicts i18
        let verdicts1 := index_mut_back5 prepare.party.GOOD
        let v23 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) group.setting.n
        ok (core.result.Result.Ok
          ({
             session := self.joined.session,
             seeds := self.joined.seeds,
             keys := self.joined.keys,
             lives := lives1,
             held :=
               {
                 low := z7,
                 high := z6,
                 digests := v19,
                 headers := v18,
                 links :=
                   {
                     me := self.joined.session.me,
                     out := v3,
                     back := v1,
                     heard := v2
                   },
                 sieves := z8,
                 rows := z5
               },
             verdicts := verdicts1,
             complaints := v23
           }, { front := front8, back := self.dealing.back, parcels }))
      | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Signature)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (prepare.party.Dealt × prepare.party.Deal) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.Dealt × prepare.party.Deal) (core.convert.FromSame Abort)
      residual

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::draw]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Joined.draw_loop.body
  (me : Std.Usize) (shape : prepare.shape.Shape) (sid : Array Std.U8 64#usize)
  (n : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (keys : prepare.party.Keys)
  (base : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (dealing : prepare.deal.Dealing) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.deal.Dealing)
    (prepare.party.Keys × prepare.deal.Dealing))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, dealing))
  | some j =>
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) base
        j
    let l ← lift (UScalar.cast .Usize i7)
    let i8 ←
      prepare.shape.Shape.low shape
        {
          setting :=
            {
              n,
              f := i,
              t := i1,
              slots := i2,
              degree := i3,
              groups := i4,
              bits := i5,
              span := i6,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        }
    let i9 ←
      prepare.shape.Shape.high shape
        {
          setting :=
            {
              n,
              f := i,
              t := i1,
              slots := i2,
              degree := i3,
              groups := i4,
              bits := i5,
              span := i6,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        }
    let count ← i8 + i9
    let i10 ← lift (UScalar.cast .U8 me)
    let i11 ← lift (UScalar.cast .U8 l)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        keys.secrets
    let i12 ← l - 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 i12
    let v2 ← prepare.label.stream sid i10 i11 a1 count
    let dealing1 ← prepare.deal.Dealing.add_stream dealing v2
    ok (cont (iter1, dealing1))

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::draw]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Joined.draw_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (shape : prepare.shape.Shape) (sid : Array Std.U8 64#usize) (n : Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U32) (i6 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (keys : prepare.party.Keys) (dealing : prepare.deal.Dealing)
  (base : alloc.vec.Vec Std.U32) :
  Result (prepare.party.Keys × prepare.deal.Dealing)
  := do
  loop
    (fun (iter1, dealing1) => prepare.party.Joined.draw_loop.body me shape sid
      n i i1 i2 i3 i4 i5 i6 a v m b keys base iter1 dealing1)
    (iter, dealing)

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::draw]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Joined.draw
  (self : prepare.party.Joined) (group : prepare.shape.Group)
  (request : Slice Std.U8) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result prepare.party.Drawn Abort)
  := do
  let r ← prepare.party.Joined.admit self group request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← group.setting.n + 1#usize
    let i1 ← 32#usize * i
    let i2 ← prepare.deal.fresh_count group self.session.shape
    let (coins, fresh) ←
      prepare.label.dealer seed lasting self.session.sid request i1 i2
    let coins1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) coins
    let fresh1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) fresh
    let s := alloc.vec.Vec.deref val
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := group.setting.n }
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) coins1
    let s2 := alloc.vec.Vec.deref v
    let r1 ← prepare.party.encapsulate_all group s s1 s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i3 ← lift (UScalar.cast .U8 self.session.me)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) fresh1
      let s3 := alloc.vec.Vec.deref v1
      let dealing ←
        prepare.deal.Dealing.new group self.session.shape self.session.sid i3
          s3
      let base ← prepare.shape.Group.low_base group self.session.me
      let i4 := alloc.vec.Vec.len base
      let (keys, dealing1) ←
        prepare.party.Joined.draw_loop { start := 1#usize, «end» := i4 }
          self.session.me self.session.shape self.session.sid group.setting.n
          group.setting.f group.setting.t group.setting.slots
          group.setting.degree group.setting.groups group.setting.bits
          group.setting.span group.setting.nonce_second group.setting.inverses
          group.members group.basis val1 dealing base
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) coins1
      let i5 ← 32#usize * group.setting.n
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v2 { start := i5 }
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      let rnd ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
      ok (core.result.Result.Ok
        { joined := self, present := val, keys, rnd, dealing := dealing1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        prepare.party.Drawn (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      prepare.party.Drawn (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::{freshet::prepare::party::Joined}::deal]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Joined.deal
  (self : prepare.party.Joined) (group : prepare.shape.Group)
  (request : Slice Std.U8) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result (prepare.party.Dealt × prepare.party.Deal) Abort)
  := do
  let r ← prepare.party.Joined.draw self group request seed lasting
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    prepare.party.Drawn.seal val group
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.Dealt × prepare.party.Deal) (core.convert.FromSame Abort)
      residual

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::take]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Dealt.take
  (self : prepare.party.Dealt) (group : prepare.shape.Group) (i : Std.Usize)
  (front : Slice Std.U8) (parcel : Slice Std.U8) :
  Result ((core.result.Result Std.U8 Abort) × prepare.party.Dealt)
  := do
  let r ← prepare.party.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if i = 0#usize
    then ok (core.result.Result.Err Abort.Malformed, self)
    else
      if i > group.setting.n
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        let i1 ← i - 1#usize
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            self.verdicts i1
        if i2 != prepare.party.MISSING
        then
          let i3 ← i - 1#usize
          let i4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
              self.verdicts i3
          ok (core.result.Result.Ok i4, self)
        else
          let i3 := Slice.len front
          let i4 ← prepare.shape.Shape.front_len self.session.shape group
          if i3 != i4
          then
            let i5 ← i - 1#usize
            let i6 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U8) self.verdicts i5
            ok (core.result.Result.Ok i6, self)
          else
            let i5 := Slice.len parcel
            let i6 ←
              prepare.shape.Shape.parcel_len self.session.shape group i
                self.session.me
            if i5 != i6
            then
              let i7 ← i - 1#usize
              let i8 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.U8) self.verdicts i7
              ok (core.result.Result.Ok i8, self)
            else
              let i7 ← i - 1#usize
              let i8 ← 64#usize * i7
              let i9 ← 64#usize * i
              let s ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  Std.U8) self.keys { start := i8, «end» := i9 }
              let b ← prepare.deal.named front self.session.me s parcel
              if b
              then
                let i10 ← i - 1#usize
                let a ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array Std.U8 64#usize)) self.lives i10
                let s1 ← lift (Array.to_slice a)
                let b1 ← prepare.deal.sealed group self.session.sid i s1 front
                if b1
                then
                  let i11 ← prepare.shape.Group.header_len group
                  let header ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
                      front { «end» := i11 }
                  let v ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (Array.Insts.ZeroizeZeroize 64#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes))) self.seeds
                  let i12 ← i - 1#usize
                  let a1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      (Array Std.U8 64#usize)) v i12
                  let r1 ←
                    prepare.deal.receive group self.session.shape
                      self.session.sid i self.session.me header parcel a1
                  let (h, v1, v2) ←
                    match r1 with
                    | core.result.Result.Ok t =>
                      do
                      let (points, link, sieve) := t
                      let (v3, deref_mut_back) ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (Array.Insts.ZeroizeZeroize 98#usize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes))) self.held.sieves
                      let i13 ← i - 1#usize
                      let (_, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                          98#usize)) v3 i13
                      let i14 ← i - 1#usize
                      let (_, index_mut_back1) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                          98#usize)) self.held.links.back i14
                      let i15 ← i - 1#usize
                      let (_, index_mut_back2) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice Bool)
                          self.held.links.heard i15
                      let (v4, deref_mut_back1) ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          U32.Insts.ZeroizeDefaultIsZeroes))) self.held.low
                      let i16 ← i - 1#usize
                      let (_, index_mut_back3) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                          Std.U32)) v4 i16
                      let (v5, deref_mut_back2) ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          U32.Insts.ZeroizeDefaultIsZeroes))) self.held.high
                      let i17 ← i - 1#usize
                      let (_, index_mut_back4) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                          Std.U32)) v5 i17
                      let i18 := Slice.len front
                      let i19 ← prepare.shape.Shape.key_lots self.session.shape
                      let i20 ← 64#usize * i19
                      let i21 ← i18 - i20
                      let s2 ←
                        core.slice.index.Slice.index
                          (core.slice.index.SliceIndexRangeFromUsizeSlice
                          Std.U8) front { start := i21 }
                      let v6 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                      let i22 ← i - 1#usize
                      let (_, index_mut_back5) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                          Std.U8)) self.held.digests i22
                      let i23 ← lift (UScalar.cast .U8 i)
                      let a2 ← prepare.label.header self.session.sid i23 header
                      let i24 ← i - 1#usize
                      let (_, index_mut_back6) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
                          64#usize)) self.held.headers i24
                      let i25 ← i - 1#usize
                      let (_, index_mut_back7) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice Std.U8)
                          self.verdicts i25
                      let v7 := index_mut_back7 prepare.party.GOOD
                      let v8 := index_mut_back6 a2
                      let v9 := index_mut_back5 v6
                      let v10 := index_mut_back4 points.high
                      let z := deref_mut_back2 v10
                      let v11 := index_mut_back3 points.low
                      let z1 := deref_mut_back1 v11
                      let v12 := index_mut_back2 true
                      let v13 := index_mut_back1 link
                      let v14 := index_mut_back sieve
                      let z2 := deref_mut_back v14
                      ok
                        ({
                           self.held
                             with
                             low := z1,
                             high := z,
                             digests := v9,
                             headers := v8,
                             links :=
                               { self.held.links with back := v13, heard := v12
                               },
                             sieves := z2
                         }, v7, self.complaints)
                    | core.result.Result.Err _ =>
                      do
                      let v3 ←
                        alloc.slice.Slice.to_vec core.clone.CloneU8 parcel
                      let i13 ← i - 1#usize
                      let (_, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
                          Std.U8)) self.complaints i13
                      let i14 ← i - 1#usize
                      let (_, index_mut_back1) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice Std.U8)
                          self.verdicts i14
                      let v4 := index_mut_back1 prepare.party.COMPLAINT
                      let v5 := index_mut_back v3
                      ok (self.held, v4, v5)
                  let i13 ← i - 1#usize
                  let i14 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U8) v1 i13
                  ok (core.result.Result.Ok i14,
                    { self with held := h, verdicts := v1, complaints := v2 })
                else
                  let i11 ← i - 1#usize
                  let i12 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.U8) self.verdicts i11
                  ok (core.result.Result.Ok i12, self)
              else
                let i10 ← i - 1#usize
                let i11 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.U8) self.verdicts i10
                ok (core.result.Result.Ok i11, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U8 (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::reply_len]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Dealt.reply_len_loop.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    if i1 = prepare.party.COMPLAINT
    then
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 i
      let i2 := alloc.vec.Vec.len v2
      let i3 ← 64#usize + i2
      let len1 ← len + i3
      ok (cont (iter1, len1))
    else ok (cont (iter1, len))

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::reply_len]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Dealt.reply_len_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => prepare.party.Dealt.reply_len_loop.body v v1 iter1
      len1)
    (iter, len)

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::reply_len]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Dealt.reply_len
  (self : prepare.party.Dealt) : Result Std.Usize := do
  let len := alloc.vec.Vec.len self.verdicts
  let i := alloc.vec.Vec.len self.verdicts
  prepare.party.Dealt.reply_len_loop { start := 0#usize, «end» := i }
    self.verdicts self.complaints len

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::check]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Dealt.check_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (reply : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reply)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    if i1 = prepare.party.COMPLAINT
    then
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          z
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v2 i
      let s ← lift (Array.to_slice a)
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 i
      let s1 := alloc.vec.Vec.deref v3
      let reply2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply1 s1
      ok (cont (iter1, reply2))
    else ok (cont (iter1, reply))

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::check]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Dealt.check_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (reply : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, reply1) => prepare.party.Dealt.check_loop.body z v v1 iter1
      reply1)
    (iter, reply)

/-- [freshet::prepare::party::{freshet::prepare::party::Dealt}::check]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Dealt.check
  (self : prepare.party.Dealt) :
  Result (prepare.party.Checked × (alloc.vec.Vec Std.U8))
  := do
  let i ← prepare.party.Dealt.reply_len self
  let reply := alloc.vec.Vec.with_capacity Std.U8 i
  let s := alloc.vec.Vec.deref self.verdicts
  let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
  let i1 := alloc.vec.Vec.len self.verdicts
  let reply2 ←
    prepare.party.Dealt.check_loop { start := 0#usize, «end» := i1 } 
      self.seeds self.verdicts self.complaints reply1
  let s1 := alloc.vec.Vec.deref reply2
  ct.open_slice core.marker.CopyU8 s1
  ok ({ session := self.session, held := self.held }, reply2)

/-- [freshet::prepare::party::{freshet::prepare::party::Checked}::echo]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Checked.echo_loop.body
  (counted : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (h : prepare.party.Held) (headers : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.party.Held ×
    (alloc.vec.Vec Std.U8) × Bool) (prepare.party.Held × (alloc.vec.Vec Std.U8)
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, headers, good))
  | some j =>
    let (h1, good1) ←
      if good
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) h.low
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            counted j
        let i1 ← lift (UScalar.cast .Usize i)
        let i2 ← i1 - 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v i2
        let b ← alloc.vec.Vec.is_empty Global v1
        ok (h, ¬ b)
      else ok (h, false)
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        counted j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) h1.headers i2
    let s ← lift (Array.to_slice a)
    let headers1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 headers s
    ok (cont (iter1, h1, headers1, good1))

/-- [freshet::prepare::party::{freshet::prepare::party::Checked}::echo]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Checked.echo_loop
  (iter : core.ops.range.Range Std.Usize) (h : prepare.party.Held)
  (counted : alloc.vec.Vec Std.U8) (headers : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (prepare.party.Held × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, h1, headers1, good1) => prepare.party.Checked.echo_loop.body
      counted iter1 h1 headers1 good1)
    (iter, h, headers, good)

/-- [freshet::prepare::party::{freshet::prepare::party::Checked}::echo]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Checked.echo
  (self : prepare.party.Checked) (group : prepare.shape.Group)
  (request : Slice Std.U8) :
  Result (core.result.Result (prepare.party.DealEchoed × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let r ← prepare.party.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len request
    if i < 32#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := 32#usize }
      let counted ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let i1 := alloc.vec.Vec.len counted
      if i1 < group.setting.t
      then ok (core.result.Result.Err Abort.Dealers)
      else
        let s1 := alloc.vec.Vec.deref counted
        let b ← prepare.shape.Group.rising group s1
        if b
        then
          let i2 := alloc.vec.Vec.len counted
          let (h, headers, good) ←
            prepare.party.Checked.echo_loop { start := 0#usize, «end» := i2 }
              self.held counted (alloc.vec.Vec.new Std.U8) true
          if good
          then
            let s2 := alloc.vec.Vec.deref headers
            let deal ← prepare.label.deal self.session.sid request s2
            let reply ← prepare.echo.Links.echo h.links deal
            ok (core.result.Result.Ok
              ({ session := self.session, held := h, counted, deal }, reply))
          else ok (core.result.Result.Err Abort.Dealers)
        else ok (core.result.Result.Err Abort.Dealers)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.DealEchoed × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::column]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.DealEchoed.column
  (self : prepare.party.DealEchoed) (group : prepare.shape.Group)
  (base : Slice Std.U32) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← lift (UScalar.cast .U32 j)
  let weights ← setting.Setting.weights group.setting base i
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
      self.held.low
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref weights
  let i1 ← prepare.shape.Shape.locks_at self.session.shape group
  let i2 ← prepare.shape.VIEW
  let i3 ← i2 * self.session.shape.views
  prepare.values.blend_of s base s1 i1 i3

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::covered]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.DealEchoed.covered
  (self : prepare.party.DealEchoed) (group : prepare.shape.Group)
  (base : Slice Std.U32) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if j != self.session.me
  then
    let i := Slice.len base
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        self.counted { «end» := i }
    let i1 ← lift (UScalar.cast .U8 j)
    let o ← nilas.list.place_of s i1
    let b := core.option.Option.is_none o
    if b
    then
      let values ← prepare.party.DealEchoed.column self group base j
      let i2 ← j - 1#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 98#usize)) self.held.links.out i2
      let i3 := alloc.vec.Vec.len values
      let pad ← prepare.label.column a i3
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
      let s2 := alloc.vec.Vec.deref pad
      let s3 ← range_keys.share.add_values s1 s2
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) pad
      let values1 := deref_mut_back s3
      let s4 := alloc.vec.Vec.deref values1
      ct.open_slice core.marker.CopyU32 s4
      let s5 := alloc.vec.Vec.deref values1
      let out ← range_keys.wire.put_values (alloc.vec.Vec.new Std.U8) s5
      let i4 ← j - 1#usize
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 98#usize)) self.held.links.out i4
      let s6 := alloc.vec.Vec.deref out
      let a2 ← prepare.label.stamp a1 s6
      let stamp ←
        ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a2
      let s7 ← lift (Array.to_slice stamp)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
    else ok (alloc.vec.Vec.new Std.U8)
  else ok (alloc.vec.Vec.new Std.U8)

/-- [freshet::prepare::party::put_seeds]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.put_seeds_loop.body
  (low : Slice Std.U32) (lots : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize lots j
    let i1 ← prepare.shape.SEED * i
    let i2 ← Slice.index_usize lots j
    let i3 ← i2 + 1#usize
    let i4 ← prepare.shape.SEED * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) low { start := i1, «end» := i4 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [freshet::prepare::party::put_seeds]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.put_seeds_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (low : Slice Std.U32) (lots : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.party.put_seeds_loop.body low lots iter1
      out1)
    (iter, out)

/-- [freshet::prepare::party::put_seeds]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.put_seeds
  (out : alloc.vec.Vec Std.U32) (low : Slice Std.U32) (lots : Slice Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len lots
  prepare.party.put_seeds_loop { start := 0#usize, «end» := i } out low lots

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::spares]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.DealEchoed.spares_loop0.body
  (shape : prepare.shape.Shape)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (group : prepare.shape.Group) (sorted : alloc.vec.Vec prepare.lot.Sorted)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (sums : alloc.vec.Vec Std.U32) (base : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
    (prepare.shape.Shape × prepare.shape.Group × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shape, group, values, sums, base))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i2
    let s := alloc.vec.Vec.deref v2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        prepare.lot.Sorted) sorted i2
    let s2 := alloc.vec.Vec.deref s1.spare
    let values1 ← prepare.party.put_seeds values s s2
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        prepare.lot.Sorted) sorted i2
    let i3 ← prepare.shape.Shape.keys shape
    let i4 ← i3 * shape.spare_keys
    let keys ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.Usize) s3.spare { «end» := i4 }
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v3 i2
    let i5 ← prepare.shape.Shape.openings_at shape group
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v4 { start := i5 }
    let values2 ← prepare.party.put_seeds values1 s4 keys
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z1
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v5 i2
    let s5 := alloc.vec.Vec.deref v6
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        prepare.lot.Sorted) sorted i2
    let s7 := alloc.vec.Vec.deref s6.spare
    let v7 ← prepare.spares.gather group s5 s7
    let points ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) points
    let s8 := alloc.vec.Vec.deref v8
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let v9 ← prepare.spares.weights group shape a i6
    let s9 := alloc.vec.Vec.deref v9
    let sums1 ← prepare.spares.sums group s8 s9 sums
    if j < group.setting.t
    then
      let i7 ← lift (UScalar.cast .U32 i2)
      let i8 ← i7 + 1#u32
      let base1 ← alloc.vec.Vec.push base i8
      ok (cont (iter1, values2, sums1, base1))
    else ok (cont (iter1, values2, sums1, base))

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::spares]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.DealEchoed.spares_loop0
  (iter : core.ops.range.Range Std.Usize) (shape : prepare.shape.Shape)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (group : prepare.shape.Group) (sorted : alloc.vec.Vec prepare.lot.Sorted)
  (values : alloc.vec.Vec Std.U32) (sums : alloc.vec.Vec Std.U32)
  (base : alloc.vec.Vec Std.U32) :
  Result (prepare.shape.Shape × prepare.shape.Group × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values1, sums1, base1) =>
      prepare.party.DealEchoed.spares_loop0.body shape z z1 v a group sorted
      iter1 values1 sums1 base1)
    (iter, values, sums, base)

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::spares]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.DealEchoed.spares_loop1.body
  (a : Array Std.U8 96#usize) (i : Std.Usize) (shape : prepare.shape.Shape)
  (a1 : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize)) (l : prepare.echo.Links)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize)))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v2 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.U32) (i8 : Std.Usize) (a3 : Array Std.I32 6#usize)
  (v3 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (base : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some j =>
    let s := alloc.vec.Vec.deref base
    let v4 ←
      prepare.party.DealEchoed.covered
        {
          session := { group := a, me := i, shape, sid := a1 },
          held :=
            {
              low := z,
              high := z1,
              digests := v,
              headers := v1,
              links := l,
              sieves := z2,
              rows := z3
            },
          counted := v2,
          deal := a2
        }
        {
          setting :=
            {
              n := i1,
              f := i2,
              t := i3,
              slots := i4,
              degree := i5,
              groups := i6,
              bits := i7,
              span := i8,
              nonce_second := a3,
              inverses := v3
            },
          members := m,
          basis := b
        } s j
    let columns1 ← alloc.vec.Vec.push columns v4
    ok (cont (iter1, columns1))

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::spares]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.DealEchoed.spares_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (i : Std.Usize) (shape : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize)) (l : prepare.echo.Links)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize)))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v2 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.U32) (i8 : Std.Usize) (a3 : Array Std.I32 6#usize)
  (v3 : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (base : alloc.vec.Vec Std.U32)
  (columns : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, columns1) => prepare.party.DealEchoed.spares_loop1.body a i
      shape a1 z z1 v v1 l z2 z3 v2 a2 i1 i2 i3 i4 i5 i6 i7 i8 a3 v3 m b base
      iter1 columns1)
    (iter, columns)

/-- [freshet::prepare::party::{freshet::prepare::party::DealEchoed}::spares]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.DealEchoed.spares
  (self : prepare.party.DealEchoed) (group : prepare.shape.Group)
  (tags : Slice Std.U8) :
  Result (core.result.Result (prepare.party.Spared × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) Abort)
  := do
  let r ← prepare.party.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← prepare.echo.Links.hold self.held.links group self.deal tags
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref self.counted
      let sorted ← prepare.lot.sort_all group self.session.shape self.deal s
      let i ← prepare.shape.Shape.opened self.session.shape
      let i1 ← i + prepare.shape.SPOT_TESTS
      let i2 := alloc.vec.Vec.len self.counted
      let i3 ← i1 * i2
      let values := alloc.vec.Vec.with_capacity Std.U32 i3
      let i4 := alloc.vec.Vec.len self.counted
      let i5 ← prepare.shape.SPOT_TESTS * i4
      let sums := alloc.vec.Vec.with_capacity Std.U32 i5
      let i6 := alloc.vec.Vec.len self.counted
      let (shape, group1, values1, sums1, base) ←
        prepare.party.DealEchoed.spares_loop0 { start := 0#usize, «end» := i6 }
          self.session.shape self.held.low self.held.high self.counted
          self.deal group sorted values sums (alloc.vec.Vec.new Std.U32)
      let s1 := alloc.vec.Vec.deref sums1
      let values2 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values1 s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) sums1
      let s2 := alloc.vec.Vec.deref values2
      ct.open_slice core.marker.CopyU32 s2
      let s3 := alloc.vec.Vec.deref values2
      let reply ← range_keys.wire.put_values (alloc.vec.Vec.new Std.U8) s3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) values2
      let i7 ← group1.setting.n + 1#usize
      let columns ←
        prepare.party.DealEchoed.spares_loop1 { start := 1#usize, «end» := i7 }
          self.session.group self.session.me shape self.session.sid
          self.held.low self.held.high self.held.digests self.held.headers
          self.held.links self.held.sieves self.held.rows self.counted
          self.deal group1.setting.n group1.setting.f group1.setting.t
          group1.setting.slots group1.setting.degree group1.setting.groups
          group1.setting.bits group1.setting.span group1.setting.nonce_second
          group1.setting.inverses group1.members group1.basis base
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      ok (core.result.Result.Ok
        ({
           earlier := { self with session := { self.session with shape } },
           sorted,
           base
         }, reply, columns))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (prepare.party.Spared × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
        (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.Spared × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
      (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::inside]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.inside_loop.body
  (part : Slice Std.U8) (whole : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    if good
    then
      let i ← Slice.index_usize part j
      let o1 ← nilas.list.place_of whole i
      let good1 := core.option.Option.is_some o1
      ok (cont (iter1, good1))
    else ok (cont (iter1, false))

/-- [freshet::prepare::party::inside]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.inside_loop
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.U8)
  (whole : Slice Std.U8) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => prepare.party.inside_loop.body part whole iter1
      good1)
    (iter, good)

/-- [freshet::prepare::party::inside]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.inside
  (part : Slice Std.U8) (whole : Slice Std.U8) : Result Bool := do
  let i := Slice.len part
  prepare.party.inside_loop { start := 0#usize, «end» := i } part whole true

/-- [freshet::prepare::party::distinct]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.distinct_loop.body
  (parties : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (seen : Array Bool 256#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    256#usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let good1 : Bool ←
      if good
      then
        do
        let i ← Slice.index_usize parties j
        let i1 ← lift (UScalar.cast .Usize i)
        let b ← Array.index_usize seen i1
        ok (¬ b)
      else ok false
    let i ← Slice.index_usize parties j
    let i1 ← lift (UScalar.cast .Usize i)
    let a ← Array.update seen i1 true
    ok (cont (iter1, a, good1))

/-- [freshet::prepare::party::distinct]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (seen : Array Bool 256#usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, seen1, good1) => prepare.party.distinct_loop.body parties
      iter1 seen1 good1)
    (iter, seen, good)

/-- [freshet::prepare::party::distinct]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.distinct (parties : Slice Std.U8) : Result Bool := do
  let seen := Array.repeat 256#usize false
  let i := Slice.len parties
  prepare.party.distinct_loop { start := 0#usize, «end» := i } parties seen
    true

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::decode]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Plan.decode_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize)) × Bool) ((alloc.vec.Vec (Array (Array
    Std.U32 256#usize) 6#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some k =>
    let i ← prepare.shape.KEY_BODY_LEN
    let i1 ← i * k
    let a ← nilas.vector.get_vector bytes i1 nilas.vector.Q_BITS
    let sums1 ← alloc.vec.Vec.push sums a
    if good
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U32 256#usize) 6#usize)) sums1 k
      let s ← lift (Array.to_slice a1)
      let good1 ← nilas.vector.below_q s nilas.suite.K
      ok (cont (iter1, sums1, good1))
    else ok (cont (iter1, sums1, false))

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::decode]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Plan.decode_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (good : Bool) :
  Result ((alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => prepare.party.Plan.decode_loop.body bytes
      iter1 sums1 good1)
    (iter, sums, good)

/-- [freshet::prepare::party::{freshet::prepare::party::Plan}::decode]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Plan.decode
  (group : prepare.shape.Group) (shape : prepare.shape.Shape)
  (counted : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (core.result.Result prepare.party.Plan Abort)
  := do
  let i ← prepare.shape.Shape.keys shape
  let i1 ← prepare.shape.KEY_BODY_LEN
  let «at» ← i1 * i
  let i2 ← «at» + group.setting.f
  let «end» ← i2 + 1#usize
  let i3 := Slice.len bytes
  if i3 < «end»
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 ← prepare.shape.Shape.keys shape
    let (sums, good) ←
      prepare.party.Plan.decode_loop { start := 0#usize, «end» := i4 } bytes
        (alloc.vec.Vec.new (Array (Array Std.U32 256#usize) 6#usize)) true
    if good
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» }
      let makers ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
          { start := «end» }
      let passing ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let s2 := alloc.vec.Vec.deref makers
      let b ← prepare.shape.Group.rising group s2
      let apart : Bool ←
        if b
        then let s3 := alloc.vec.Vec.deref passing
             prepare.party.distinct s3
        else ok false
      if apart
      then
        let s3 := alloc.vec.Vec.deref passing
        let b1 ← prepare.party.inside s3 counted
        if b1
        then
          let s4 := alloc.vec.Vec.deref makers
          let s5 := alloc.vec.Vec.deref passing
          let b2 ← prepare.party.inside s4 s5
          if b2
          then ok (core.result.Result.Ok { passing, makers, sums })
          else ok (core.result.Result.Err Abort.Dealers)
        else ok (core.result.Result.Err Abort.Dealers)
      else ok (core.result.Result.Err Abort.Dealers)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::shown_len]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Spared.shown_len
  (self : prepare.party.Spared) (group : prepare.shape.Group)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  let i ← prepare.shape.Shape.showing_len self.earlier.session.shape group
  i * count

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::put_showing]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Spared.put_showing_loop.body
  (group : prepare.shape.Group) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize)))
  (spare : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        98#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        98#usize)) v i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i
    let s := alloc.vec.Vec.deref v2
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        spare j
    let z2 ← prepare.deal.salted group a s i1
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z2
    let s1 := alloc.vec.Vec.deref v3
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::put_showing]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Spared.put_showing_loop
  (iter : core.ops.range.Range Std.Usize) (group : prepare.shape.Group)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize)))
  (spare : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.party.Spared.put_showing_loop.body group i z
      z1 spare iter1 out1)
    (iter, out)

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::put_showing]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Spared.put_showing
  (self : prepare.party.Spared) (group : prepare.shape.Group) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      prepare.lot.Sorted) self.sorted i
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 98#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
      self.earlier.held.sieves
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      98#usize)) v i
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
      self.earlier.held.high
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v1 i
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← prepare.deal.leaves group self.earlier.session.shape a s1
  let s2 := alloc.vec.Vec.deref v3
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
  let i1 := alloc.vec.Vec.len s.spare
  prepare.party.Spared.put_showing_loop { start := 0#usize, «end» := i1 } group
    i out1 self.earlier.held.high self.earlier.held.sieves s.spare

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::show]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Spared.show_loop.body
  (s : prepare.party.Session) (h : prepare.party.Held)
  (v : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec prepare.lot.Sorted) (v2 : alloc.vec.Vec Std.U32)
  (group : prepare.shape.Group) (dealers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize dealers j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let out1 ←
      prepare.party.Spared.put_showing
        {
          earlier := { session := s, held := h, counted := v, deal := a },
          sorted := v1,
          base := v2
        } group i2 out
    ok (cont (iter1, out1))

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::show]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Spared.show_loop
  (iter : core.ops.range.Range Std.Usize) (s : prepare.party.Session)
  (h : prepare.party.Held) (v : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec prepare.lot.Sorted)
  (v2 : alloc.vec.Vec Std.U32) (group : prepare.shape.Group)
  (dealers : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => prepare.party.Spared.show_loop.body s h v a v1 v2
      group dealers iter1 out1)
    (iter, out)

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::show]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Spared.show
  (self : prepare.party.Spared) (group : prepare.shape.Group)
  (dealers : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← prepare.party.Session.on self.earlier.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← prepare.shape.Group.rising group dealers
    if b
    then
      let s := alloc.vec.Vec.deref self.earlier.counted
      let b1 ← prepare.party.inside dealers s
      if b1
      then
        let i := Slice.len dealers
        let i1 ← prepare.party.Spared.shown_len self group i
        let out := alloc.vec.Vec.with_capacity Std.U8 i1
        let i2 := Slice.len dealers
        let out1 ←
          prepare.party.Spared.show_loop { start := 0#usize, «end» := i2 }
            self.earlier.session self.earlier.held self.earlier.counted
            self.earlier.deal self.sorted self.base group dealers out
        let s1 := alloc.vec.Vec.deref out1
        ct.open_slice core.marker.CopyU8 s1
        ok (core.result.Result.Ok out1)
      else ok (core.result.Result.Err Abort.Dealers)
    else ok (core.result.Result.Err Abort.Dealers)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::{freshet::prepare::party::Spared}::echo]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Spared.echo
  (self : prepare.party.Spared) (group : prepare.shape.Group)
  (request : Slice Std.U8) :
  Result (core.result.Result (prepare.party.PlanEchoed × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let r ← prepare.party.Session.on self.earlier.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.earlier.counted
    let r1 ←
      prepare.party.Plan.decode group self.earlier.session.shape s request
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let digest ← prepare.label.plan self.earlier.deal request
      let reply ← prepare.echo.Links.echo self.earlier.held.links digest
      ok (core.result.Result.Ok ({ earlier := self, plan := val, digest },
        reply))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (prepare.party.PlanEchoed × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.PlanEchoed × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [freshet::prepare::party::add_turned]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.add_turned_loop.body
  (share : Slice Std.U32) (g : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) (p : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    (Array Std.U32 256#usize)) ((Slice Std.U32) × (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, p))
  | some k =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut p)
    let i ← 256#usize * k
    let i1 ← k + 1#usize
    let i2 ← 256#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) share { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let p1 := to_slice_mut_back s2
    let p2 ← nilas.vector.rotate p1 g
    let i3 ← 256#usize * k
    let i4 ← k + 1#usize
    let i5 ← 256#usize * i4
    let (s3, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) sum
        { start := i3, «end» := i5 }
    let s4 ← lift (Array.to_slice p2)
    let s5 ← range_keys.share.add_values s3 s4
    let sum1 := index_mut_back s5
    ok (cont (iter1, sum1, p2))

/-- [freshet::prepare::party::add_turned]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.add_turned_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (share : Slice Std.U32) (g : Std.U16) (p : Array Std.U32 256#usize) :
  Result ((Slice Std.U32) × (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1, p1) => prepare.party.add_turned_loop.body share g iter1
      sum1 p1)
    (iter, sum, p)

/-- [freshet::prepare::party::add_turned]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.add_turned
  (sum : Slice Std.U32) (share : Slice Std.U32) (g : Std.U16) :
  Result (Slice Std.U32)
  := do
  let p := Array.repeat 256#usize 0#u32
  let i := Slice.len sum
  let i1 ← i / 256#usize
  let (sum1, p1) ←
    prepare.party.add_turned_loop { start := 0#usize, «end» := i1 } sum share g
      p
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) p1
  ok sum1

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::nonce]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.PlanEchoed.nonce_loop.body
  (s : prepare.party.Spared) (p : prepare.party.Plan) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (v1 : Std.Usize) (width : Std.Usize) (spins : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let s1 := alloc.vec.Vec.deref s.sorted
    let s2 := alloc.vec.Vec.deref p.passing
    let (i8, a1) ←
      prepare.lot.place
        {
          setting :=
            {
              n := i,
              f := i1,
              t := i2,
              slots := i3,
              degree := i4,
              groups := i5,
              bits := i6,
              span := i7,
              nonce_second := a,
              inverses := v
            },
          members := m,
          basis := b
        } s1 s2 v1 j
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        s.earlier.held.high
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← i9 - 1#usize
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v2 i10
    let i11 ← width * a1
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v3 { start := i11 }
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) spins
        j
    let s5 ← prepare.party.add_turned s3 s4 i12
    let sum1 := deref_mut_back s5
    ok (cont (iter1, sum1))

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::nonce]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.PlanEchoed.nonce_loop
  (iter : core.ops.range.Range Std.Usize) (s : prepare.party.Spared)
  (p : prepare.party.Plan) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (m : members.Members) (b : nilas.list.Basis) (v1 : Std.Usize)
  (width : Std.Usize) (spins : alloc.vec.Vec Std.U16)
  (sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1) => prepare.party.PlanEchoed.nonce_loop.body s p i i1 i2
      i3 i4 i5 i6 i7 a v m b v1 width spins iter1 sum1)
    (iter, sum)

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::nonce]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.PlanEchoed.nonce
  (self : prepare.party.PlanEchoed) (group : prepare.shape.Group)
  (v : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let d ← group.setting.f + 1#usize
  let width ← prepare.shape.Group.width group
  let spins ← prepare.label.spins self.digest v d
  let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 width
  prepare.party.PlanEchoed.nonce_loop { start := 0#usize, «end» := d }
    self.earlier self.plan group.setting.n group.setting.f group.setting.t
    group.setting.slots group.setting.degree group.setting.groups
    group.setting.bits group.setting.span group.setting.nonce_second
    group.setting.inverses group.members group.basis v width spins sum

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.PlanEchoed.open_loop0.body
  (shape : prepare.shape.Shape)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec prepare.lot.Sorted) (v1 : alloc.vec.Vec Std.U8)
  (group : prepare.shape.Group) (width : Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, values))
  | some x =>
    let k ← x / d
    let i ← x % d
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 - 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        prepare.lot.Sorted) v i3
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        s.keys k
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) keys
    let i4 ← width * k
    let i5 ← k + 1#usize
    let i6 ← width * i5
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v2 { start := i4, «end» := i6 }
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z1
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v3 i3
    let i7 ← width * a
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v4 { start := i7 }
    let s3 ← range_keys.share.add_values s1 s2
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v5 i3
    let i8 ← prepare.shape.Shape.openings_at shape group
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v6 { start := i8 }
    let s5 ← lift (Array.to_slice (Array.make 1#usize [ a ]))
    let values1 ← prepare.party.put_seeds values s4 s5
    let v7 := index_mut_back s3
    let keys1 := deref_mut_back v7
    ok (cont (iter1, keys1, values1))

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.PlanEchoed.open_loop0
  (iter : core.ops.range.Range Std.Usize) (shape : prepare.shape.Shape)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec prepare.lot.Sorted) (v1 : alloc.vec.Vec Std.U8)
  (group : prepare.shape.Group) (width : Std.Usize) (d : Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (values : alloc.vec.Vec Std.U32) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Std.U32))
  := do
  loop
    (fun (iter1, keys1, values1) => prepare.party.PlanEchoed.open_loop0.body
      shape z z1 v v1 group width d iter1 keys1 values1)
    (iter, keys, values)

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.PlanEchoed.open_loop1.body
  (shape : prepare.shape.Shape)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec Std.U8) (group : prepare.shape.Group)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i2
    let i3 ← prepare.shape.Shape.master_at shape group
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v2 { start := i3 }
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#usize ]))
    let values1 ← prepare.party.put_seeds values s s1
    ok (cont (iter1, values1))

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.PlanEchoed.open_loop1
  (iter : core.ops.range.Range Std.Usize) (shape : prepare.shape.Shape)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec Std.U8) (group : prepare.shape.Group)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => prepare.party.PlanEchoed.open_loop1.body shape z v
      group iter1 values1)
    (iter, values)

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop body 2:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.PlanEchoed.open_loop2.body
  (a : Array Std.U8 96#usize) (i : Std.Usize) (shape : prepare.shape.Shape)
  (a1 : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize)) (l : prepare.echo.Links)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize)))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v2 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec prepare.lot.Sorted) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (v7 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a3 : Array Std.U8 64#usize) (group : prepare.shape.Group)
  (iter : core.ops.range.Range Std.Usize)
  (nonces : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done nonces)
  | some v8 =>
    let (v9, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) nonces
    let v10 ←
      prepare.party.PlanEchoed.nonce
        {
          earlier :=
            {
              earlier :=
                {
                  session := { group := a, me := i, shape, sid := a1 },
                  held :=
                    {
                      low := z,
                      high := z1,
                      digests := v,
                      headers := v1,
                      links := l,
                      sieves := z2,
                      rows := z3
                    },
                  counted := v2,
                  deal := a2
                },
              sorted := v3,
              base := v4
            },
          plan := { passing := v5, makers := v6, sums := v7 },
          digest := a3
        } group v8
    let v11 ← alloc.vec.Vec.push v9 v10
    let nonces1 := deref_mut_back v11
    ok (cont (iter1, nonces1))

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop 2:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.PlanEchoed.open_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (i : Std.Usize) (shape : prepare.shape.Shape) (a1 : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize)) (l : prepare.echo.Links)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize)))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v2 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec prepare.lot.Sorted) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec Std.U8) (v6 : alloc.vec.Vec Std.U8)
  (v7 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a3 : Array Std.U8 64#usize) (group : prepare.shape.Group)
  (nonces : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, nonces1) => prepare.party.PlanEchoed.open_loop2.body a i shape
      a1 z z1 v v1 l z2 z3 v2 a2 v3 v4 v5 v6 v7 a3 group iter1 nonces1)
    (iter, nonces)

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop body 3:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.PlanEchoed.open_loop3.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec Std.U32) («at» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (columns : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some b =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v b
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i2
    let i3 ← «at» + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := «at», «end» := i3 }
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) columns
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) v4 i2
    let v5 := index_mut_back v3
    let columns1 := deref_mut_back v5
    ok (cont (iter1, columns1))

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]: loop 3:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.PlanEchoed.open_loop3
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v : alloc.vec.Vec Std.U32) («at» : Std.Usize) (len : Std.Usize)
  (columns : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, columns1) => prepare.party.PlanEchoed.open_loop3.body z v «at»
      len iter1 columns1)
    (iter, columns)

/-- [freshet::prepare::party::{freshet::prepare::party::PlanEchoed}::open]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.PlanEchoed.open
  (self : prepare.party.PlanEchoed) (group : prepare.shape.Group)
  (tags : Slice Std.U8) :
  Result (core.result.Result (prepare.party.Opened × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← prepare.party.Session.on self.earlier.earlier.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      prepare.echo.Links.hold self.earlier.earlier.held.links group self.digest
        tags
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let width ← prepare.shape.Group.width group
      let d := alloc.vec.Vec.len self.plan.makers
      let i ← prepare.shape.Shape.keys self.earlier.earlier.session.shape
      let i1 ← width * i
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
      let keys ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let i2 ← prepare.shape.Shape.keys self.earlier.earlier.session.shape
      let i3 ← i2 * d
      let i4 := alloc.vec.Vec.len self.plan.passing
      let i5 ← i3 + i4
      let i6 ← prepare.shape.SEED * i5
      let values := alloc.vec.Vec.with_capacity Std.U32 i6
      let i7 ← prepare.shape.Shape.keys self.earlier.earlier.session.shape
      let i8 ← i7 * d
      let (keys1, values1) ←
        prepare.party.PlanEchoed.open_loop0 { start := 0#usize, «end» := i8 }
          self.earlier.earlier.session.shape self.earlier.earlier.held.low
          self.earlier.earlier.held.high self.earlier.sorted self.plan.makers
          group width d keys values
      let i9 := alloc.vec.Vec.len self.plan.passing
      let values2 ←
        prepare.party.PlanEchoed.open_loop1 { start := 0#usize, «end» := i9 }
          self.earlier.earlier.session.shape self.earlier.earlier.held.low
          self.plan.passing group values1
      let nonces ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (alloc.vec.Vec
          Std.U32))
      let i10 := alloc.vec.Vec.len self.plan.passing
      let i11 ←
        prepare.shape.Shape.nonces self.earlier.earlier.session.shape group i10
      let nonces1 ←
        prepare.party.PlanEchoed.open_loop2 { start := 0#usize, «end» := i11 }
          self.earlier.earlier.session.group self.earlier.earlier.session.me
          self.earlier.earlier.session.shape self.earlier.earlier.session.sid
          self.earlier.earlier.held.low self.earlier.earlier.held.high
          self.earlier.earlier.held.digests self.earlier.earlier.held.headers
          self.earlier.earlier.held.links self.earlier.earlier.held.sieves
          self.earlier.earlier.held.rows self.earlier.earlier.counted
          self.earlier.earlier.deal self.earlier.sorted self.earlier.base
          self.plan.passing self.plan.makers self.plan.sums self.digest group
          nonces
      let «at» ←
        prepare.shape.Shape.locks_at self.earlier.earlier.session.shape group
      let i12 ← prepare.shape.VIEW
      let len ← i12 * self.earlier.earlier.session.shape.views
      let v1 ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
          (alloc.vec.Vec.new Std.U32) group.setting.n
      let columns ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) v1
      let i13 := alloc.vec.Vec.len self.earlier.base
      let columns1 ←
        prepare.party.PlanEchoed.open_loop3 { start := 0#usize, «end» := i13 }
          self.earlier.earlier.held.low self.earlier.base «at» len columns
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) columns1
      let i14 ← self.earlier.earlier.session.me - 1#usize
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v2 i14
      let outside ← alloc.vec.Vec.is_empty Global v3
      let own ←
        if outside
        then
          let s := alloc.vec.Vec.deref self.earlier.base
          prepare.party.DealEchoed.column self.earlier.earlier group s
            self.earlier.earlier.session.me
        else ok (alloc.vec.Vec.new Std.U32)
      let s := alloc.vec.Vec.deref values2
      ct.open_slice core.marker.CopyU32 s
      let s1 := alloc.vec.Vec.deref values2
      let reply ← range_keys.wire.put_values (alloc.vec.Vec.new Std.U8) s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) values2
      if outside
      then
        let v4 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
            own 1#usize
        let rows ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) v4
        ok (core.result.Result.Ok
          ({
             session := self.earlier.earlier.session,
             links := self.earlier.earlier.held.links,
             digests := self.earlier.earlier.held.digests,
             sorted := self.earlier.sorted,
             base := self.earlier.base,
             plan := self.plan,
             digest := self.digest,
             keys := keys1,
             nonces := nonces1,
             columns := columns1,
             rows
           }, reply))
      else
        ok (core.result.Result.Ok
          ({
             session := self.earlier.earlier.session,
             links := self.earlier.earlier.held.links,
             digests := self.earlier.earlier.held.digests,
             sorted := self.earlier.sorted,
             base := self.earlier.base,
             plan := self.plan,
             digest := self.digest,
             keys := keys1,
             nonces := nonces1,
             columns := columns1,
             rows := self.earlier.earlier.held.rows
           }, reply))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (prepare.party.Opened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (prepare.party.Opened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [freshet::prepare::party::fold]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.fold_loop.body
  (row : Slice Std.U32) (weights : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (total : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some v =>
    let i ← prepare.shape.VIEW
    let i1 ← i * v
    let i2 ← v + 1#usize
    let i3 ← prepare.shape.VIEW
    let i4 ← i3 * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) row { start := i1, «end» := i4 }
    let i5 ← prepare.shape.VIEW
    let i6 ← i5 * v
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) weights
        { start := i6 }
    let i7 ← range_keys.share.inner s s1
    let total1 ← mldsa.ring.add total i7
    ok (cont (iter1, total1))

/-- [freshet::prepare::party::fold]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.fold_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (weights : Slice Std.U32) (total : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, total1) => prepare.party.fold_loop.body row weights iter1
      total1)
    (iter, total)

/-- [freshet::prepare::party::fold]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.fold
  (row : Slice Std.U32) (weights : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len row
  let i1 ← prepare.shape.VIEW
  let i2 ← i / i1
  prepare.party.fold_loop { start := 0#usize, «end» := i2 } row weights 0#u32

/-- [freshet::prepare::party::sift]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.sift_loop0.body
  (sent : Slice (alloc.vec.Vec Std.U32)) (senders : Slice Std.U32)
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done folded)
  | some j =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) folded
    let i ← Slice.index_usize senders j
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let v1 ← Slice.index_usize sent i2
    let s := alloc.vec.Vec.deref v1
    let i3 ← prepare.party.fold s weights
    let v2 ← alloc.vec.Vec.push v i3
    let folded1 := deref_mut_back v2
    ok (cont (iter1, folded1))

/-- [freshet::prepare::party::sift]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.sift_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sent : Slice (alloc.vec.Vec Std.U32)) (senders : Slice Std.U32)
  (weights : Slice Std.U32)
  (folded : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, folded1) => prepare.party.sift_loop0.body sent senders weights
      iter1 folded1)
    (iter, folded)

/-- [freshet::prepare::party::sift]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.sift_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (senders : Slice Std.U32) (d : Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (errors : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done errors)
  | some j =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) folded
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 j
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) senders
        { «end» := d }
    let i9 ← Slice.index_usize senders j
    let v2 ←
      setting.Setting.weights
        {
          n := i,
          f := i1,
          t := i2,
          slots := i3,
          degree := i4,
          groups := i5,
          bits := i6,
          span := i7,
          nonce_second := a,
          inverses := v
        } s i9
    let s1 := alloc.vec.Vec.deref v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) folded
    let s2 := alloc.vec.Vec.deref v3
    let i10 ← range_keys.share.inner s1 s2
    let i11 ← mldsa.ring.sub i8 i10
    let errors1 ← alloc.vec.Vec.push errors i11
    ok (cont (iter1, errors1))

/-- [freshet::prepare::party::sift]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.sift_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (senders : Slice Std.U32) (d : Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (errors : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, errors1) => prepare.party.sift_loop1.body i i1 i2 i3 i4 i5 i6
      i7 a v senders d folded iter1 errors1)
    (iter, errors)

/-- [freshet::prepare::party::sift]: loop body 2:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.sift_loop2.body
  (senders : Slice Std.U32) (errors : alloc.vec.Vec Std.U32)
  (p : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let s := alloc.vec.Vec.deref p
    let i ← Slice.index_usize senders j
    let i1 ← decode.evaluate s i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        errors j
    if i1 = i2
    then
      let i3 ← Slice.index_usize senders j
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::prepare::party::sift]: loop 2:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.sift_loop2
  (iter : core.ops.range.Range Std.Usize) (senders : Slice Std.U32)
  (errors : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.U32)
  (p : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => prepare.party.sift_loop2.body senders errors p iter1
      out1)
    (iter, out)

/-- [freshet::prepare::party::sift]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.sift
  (group : prepare.shape.Group) (sent : Slice (alloc.vec.Vec Std.U32))
  (senders : Slice Std.U32) (weights : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let d ← group.setting.f + 1#usize
  let i := Slice.len senders
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let folded ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len senders
  let folded1 ←
    prepare.party.sift_loop0 { start := 0#usize, «end» := i1 } sent senders
      weights folded
  let i2 := Slice.len senders
  let errors ←
    prepare.party.sift_loop1 { start := 0#usize, «end» := i2 } group.setting.n
      group.setting.f group.setting.t group.setting.slots group.setting.degree
      group.setting.groups group.setting.bits group.setting.span
      group.setting.nonce_second group.setting.inverses senders d folded1
      (alloc.vec.Vec.new Std.U32)
  let s := alloc.vec.Vec.deref errors
  ct.open_slice core.marker.CopyU32 s
  let s1 := alloc.vec.Vec.deref errors
  let i3 ← d - 1#usize
  let o ← decode.nearest group.setting senders s1 i3
  match o with
  | none => ok (alloc.vec.Vec.new Std.U32)
  | some p =>
    let i4 := Slice.len senders
    prepare.party.sift_loop2 { start := 0#usize, «end» := i4 } senders errors
      (alloc.vec.Vec.new Std.U32) p

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::uncover]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Opened.uncover
  (self : prepare.party.Opened) (l : Std.Usize) (column : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len column
  let «end» ← lift (core.num.Usize.saturating_sub i 32#usize)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) column
      { start := «end» }
  let i1 ← l - 1#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      98#usize)) self.links.back i1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) column { «end» }
  let a1 ← prepare.label.stamp a s1
  let s2 ← lift (Array.to_slice a1)
  let b ← range_keys.wire.equal s s2
  if b
  then
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) column 
        { «end» }
    let i2 ← prepare.shape.VIEW
    let i3 ← i2 * self.session.shape.views
    let r ← range_keys.wire.get_values s3 i3
    match r with
    | core.result.Result.Ok values =>
      let i4 ← l - 1#usize
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 98#usize)) self.links.back i4
      let i5 := alloc.vec.Vec.len values
      let pad ← prepare.label.column a2 i5
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
      let s5 := alloc.vec.Vec.deref pad
      let s6 ← range_keys.share.sub_values s4 s5
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) pad
      ok (deref_mut_back s6)
    | core.result.Result.Err _ => ok (alloc.vec.Vec.new Std.U32)
  else ok (alloc.vec.Vec.new Std.U32)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::decode_rows]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.decode_rows_loop0.body
  (self : prepare.party.Opened) (a : Array Std.U8 96#usize) (me : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (i : Std.U64) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.U8) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec prepare.lot.Sorted) (v3 : alloc.vec.Vec Std.U32)
  (p : prepare.party.Plan) (a2 : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (columns : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (l : prepare.echo.Links)
  (sent : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (senders : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prepare.echo.Links ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec Std.U32)) ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sent, senders))
  | some l1 =>
    let (l2, sent1, iter2) ←
      if l1 = self.session.me
      then
        do
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) z3
        let v5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v4 0#usize
        let v6 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v5
        let (v7, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) sent
        let i6 ← l1 - 1#usize
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) v7 i6
        let v8 := index_mut_back v6
        let sent2 := deref_mut_back v8
        ok (l, sent2, iter1)
      else
        let i6 := Slice.len columns
        if l1 <= i6
        then
          do
          let i7 ← l1 - 1#usize
          let b ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
              l.heard i7
          let z4 ←
            if b
            then
              do
              let i8 ← l1 - 1#usize
              let v4 ← Slice.index_usize columns i8
              let s := alloc.vec.Vec.deref v4
              let v5 ←
                prepare.party.Opened.uncover
                  {
                    session :=
                      {
                        group := a,
                        me,
                        shape :=
                          {
                            note := v,
                            first := i,
                            views := i1,
                            span := i2,
                            spare_nonces := i3,
                            spare_keys := i4,
                            attempt := i5
                          },
                        sid := a1
                      },
                    links := l,
                    digests := v1,
                    sorted := v2,
                    base := v3,
                    plan := p,
                    digest := a2,
                    keys := z,
                    nonces := z1,
                    columns := z2,
                    rows := z3
                  } l1 s
              let (v6, deref_mut_back) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes))) sent
              let i9 ← l1 - 1#usize
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.U32)) v6 i9
              let v7 := index_mut_back v5
              ok (deref_mut_back v7)
            else ok sent
          ok (l, z4, iter1)
        else ok (l, sent, iter1)
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) sent1
    let i6 ← l1 - 1#usize
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v4 i6
    let b ← alloc.vec.Vec.is_empty Global v5
    if b
    then ok (cont (iter2, l2, sent1, senders))
    else
      let i7 ← lift (UScalar.cast .U32 l1)
      let senders1 ← alloc.vec.Vec.push senders i7
      ok (cont (iter2, l2, sent1, senders1))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::decode_rows]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.decode_rows_loop0
  (self : prepare.party.Opened) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 96#usize) (me : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.U64) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.U8) (a1 : Array Std.U8 64#usize)
  (l : prepare.echo.Links) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec prepare.lot.Sorted) (v3 : alloc.vec.Vec Std.U32)
  (p : prepare.party.Plan) (a2 : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (columns : Slice (alloc.vec.Vec Std.U8))
  (sent : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (senders : alloc.vec.Vec Std.U32) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))) ×
    (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, l1, sent1, senders1) =>
      prepare.party.Opened.decode_rows_loop0.body self a me v i i1 i2 i3 i4 i5
      a1 v1 v2 v3 p a2 z z1 z2 z3 columns iter1 l1 sent1 senders1)
    (iter, l, sent, senders)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::decode_rows]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.decode_rows_loop1.body
  (group : prepare.shape.Group) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.U32) (i7 : Std.Usize) (a : Array Std.I32 6#usize)
  (v : alloc.vec.Vec Std.U32) (m : members.Members) (b : nilas.list.Basis)
  (len : Std.Usize)
  (sent : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (weights : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (senders : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done senders)
  | some r =>
    let i8 := alloc.vec.Vec.len senders
    let i9 ← 2#usize * group.setting.f
    if i8 > i9
    then
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) sent
      let s := alloc.vec.Vec.deref v1
      let s1 := alloc.vec.Vec.deref senders
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) weights
      let i10 ← len * r
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v2 { start := i10 }
      let senders1 ←
        prepare.party.sift
          {
            setting :=
              {
                n := i,
                f := i1,
                t := i2,
                slots := i3,
                degree := i4,
                groups := i5,
                bits := i6,
                span := i7,
                nonce_second := a,
                inverses := v
              },
            members := m,
            basis := b
          } s s1 s2
      ok (cont (iter1, senders1))
    else ok (cont (iter1, senders))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::decode_rows]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.decode_rows_loop1
  (group : prepare.shape.Group) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32) (m : members.Members)
  (b : nilas.list.Basis) (len : Std.Usize)
  (sent : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (senders : alloc.vec.Vec Std.U32)
  (weights : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, senders1) => prepare.party.Opened.decode_rows_loop1.body group
      i i1 i2 i3 i4 i5 i6 i7 a v m b len sent weights iter1 senders1)
    (iter, senders)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::decode_rows]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Opened.decode_rows
  (self : prepare.party.Opened) (group : prepare.shape.Group)
  (columns : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))) Abort)
  := do
  let i ← prepare.shape.VIEW
  let len ← i * self.session.shape.views
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
      (alloc.vec.Vec.new Std.U32) group.setting.n
  let sent ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 ← group.setting.n + 1#usize
  let (sent1, senders) ←
    prepare.party.Opened.decode_rows_loop0 self
      { start := 1#usize, «end» := i1 } self.session.group self.session.me
      self.session.shape.note self.session.shape.first self.session.shape.views
      self.session.shape.span self.session.shape.spare_nonces
      self.session.shape.spare_keys self.session.shape.attempt self.session.sid
      self.links self.digests self.sorted self.base self.plan self.digest
      self.keys self.nonces self.columns self.rows columns sent
      (alloc.vec.Vec.new Std.U32)
  let s ← lift (Array.to_slice seed)
  let i2 ← 2#usize * len
  let v1 ← prepare.label.coins s i2
  let weights ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let senders1 ←
    prepare.party.Opened.decode_rows_loop1 group
      { start := 0#usize, «end» := 2#usize } group.setting.n group.setting.f
      group.setting.t group.setting.slots group.setting.degree
      group.setting.groups group.setting.bits group.setting.span
      group.setting.nonce_second group.setting.inverses group.members
      group.basis len sent1 senders weights
  let i3 := alloc.vec.Vec.len senders1
  let i4 ← 2#usize * group.setting.f
  if i3 <= i4
  then ok (core.result.Result.Err Abort.Columns)
  else
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) sent1
    let s1 := alloc.vec.Vec.deref v2
    let i5 ← group.setting.f + 1#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) senders1 { «end» := i5 }
    let i6 ← group.setting.f + 1#usize
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) senders1 { «end» := i6 }
    let z ← prepare.party.coefficients s1 s2 s3 0#usize len
    ok (core.result.Result.Ok z)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::put_record]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.put_record_loop0.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (element : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U32 9#usize)) ((alloc.vec.Vec Std.U8) × (Array Std.U32
    9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, element))
  | some x =>
    let i ← prepare.shape.VIEW
    let i1 ← i * place
    let i2 := Slice.len rows
    let i3 ← x / i2
    let i4 ← 9#usize * i3
    let «at» ← i1 + i4
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut element)
    let i5 := Slice.len rows
    let i6 ← x % i5
    let v ← Slice.index_usize rows i6
    let i7 ← «at» + 9#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := «at», «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let element1 := to_slice_mut_back s2
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ element1 ]))
    let out1 ← holding.put_elements out s3
    ok (cont (iter1, out1, element1))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::put_record]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.put_record_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (place : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (element : Array Std.U32 9#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, out1, element1) => prepare.party.Opened.put_record_loop0.body
      rows place iter1 out1 element1)
    (iter, out, element)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::put_record]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.put_record_loop1.body
  (v : alloc.vec.Vec Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (element : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U32 9#usize)) ((alloc.vec.Vec Std.U8) × (Array Std.U32
    9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, element))
  | some x =>
    let i ← prepare.shape.VIEW
    let i1 ← i * place
    let i2 := alloc.vec.Vec.len v
    let i3 ← x / i2
    let i4 ← 9#usize * i3
    let «at» ← i1 + i4
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut element)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) z
    let i5 := alloc.vec.Vec.len v
    let i6 ← x % i5
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i6
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← i8 - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v1 i9
    let i10 ← «at» + 9#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := «at», «end» := i10 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let element1 := to_slice_mut_back s2
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ element1 ]))
    let out1 ← holding.put_elements out s3
    ok (cont (iter1, out1, element1))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::put_record]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.put_record_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (place : Std.Usize) (out : alloc.vec.Vec Std.U8)
  (element : Array Std.U32 9#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, out1, element1) => prepare.party.Opened.put_record_loop1.body
      v z place iter1 out1 element1)
    (iter, out, element)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::put_record]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Opened.put_record
  (self : prepare.party.Opened) (group : prepare.shape.Group)
  (rows : Slice (alloc.vec.Vec Std.U32)) (place : Std.Usize) (nonce : Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let element := Array.repeat 9#usize 0#u32
  let i := Slice.len rows
  let i1 ← setting.LOCKS * i
  let (out1, element1) ←
    prepare.party.Opened.put_record_loop0 { start := 0#usize, «end» := i1 }
      rows place out element
  let i2 := alloc.vec.Vec.len self.base
  let i3 ← setting.LOCKS * i2
  let (out2, element2) ←
    prepare.party.Opened.put_record_loop1 { start := 0#usize, «end» := i3 }
      self.base self.columns place out1 element1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) element2
  if nonce = table.NONE
  then
    let i4 ← prepare.shape.Group.width group
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
    let s := alloc.vec.Vec.deref v
    holding.put_share out2 s
  else
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        self.nonces
    let i4 ← lift (UScalar.cast .Usize nonce)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v i4
    let s := alloc.vec.Vec.deref v1
    holding.put_share out2 s

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]: loop body 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.vouch_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (table1 : table.Table) (iter : core.ops.range.Range Std.Usize) (exist : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done exist)
  | some v =>
    if exist
    then
      let i ← table.Table.nonce table1 v
      if i = table.NONE
      then ok (cont (iter1, true))
      else
        let i1 ← table.Table.nonce table1 v
        let i2 ← lift (UScalar.cast .Usize i1)
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) z
        let i3 := alloc.vec.Vec.len v1
        ok (cont (iter1, i2 < i3))
    else ok (cont (iter1, false))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]: loop 0:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.vouch_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (table1 : table.Table) (exist : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, exist1) => prepare.party.Opened.vouch_loop0.body z table1
      iter1 exist1)
    (iter, exist)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]: loop body 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.vouch_loop1.body
  (a : Array Std.U8 96#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i1 : Std.U64) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.U8) (a1 : Array Std.U8 64#usize)
  (l : prepare.echo.Links) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec prepare.lot.Sorted) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a2 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (s : setting.Setting) (m : members.Members) (b : nilas.list.Basis)
  (s1 : setting.Setting) (a3 : Array Std.U8 64#usize) (t : table.Terms)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec mldsa.verify.PublicKey)
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v10 : alloc.vec.Vec Std.U8)
  (i7 : Std.Usize)
  (decoded : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (iter : core.ops.range.Range Std.Usize)
  (holding1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holding1)
  | some v11 =>
    let v12 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) decoded
    let s2 := alloc.vec.Vec.deref v12
    let i8 ←
      table.Table.nonce
        {
          setting := s1,
          tab := a3,
          terms := t,
          base := v7,
          keys := v8,
          extend := v9,
          bytes := v10,
          entries := i7
        } v11
    let (v13, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) holding1
    let v14 ←
      prepare.party.Opened.put_record
        {
          session :=
            {
              group := a,
              me := i,
              shape :=
                {
                  note := v,
                  first := i1,
                  views := i2,
                  span := i3,
                  spare_nonces := i4,
                  spare_keys := i5,
                  attempt := i6
                },
              sid := a1
            },
          links := l,
          digests := v1,
          sorted := v2,
          base := v3,
          plan := { passing := v4, makers := v5, sums := v6 },
          digest := a2,
          keys := z,
          nonces := z1,
          columns := z2,
          rows
        } { setting := s, members := m, basis := b } s2 v11 i8 v13
    let holding2 := deref_mut_back v14
    ok (cont (iter1, holding2))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]: loop 1:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.vouch_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8) (i1 : Std.U64) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U8)
  (a1 : Array Std.U8 64#usize) (l : prepare.echo.Links)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec prepare.lot.Sorted) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a2 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (s : setting.Setting) (m : members.Members) (b : nilas.list.Basis)
  (s1 : setting.Setting) (a3 : Array Std.U8 64#usize) (t : table.Terms)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec mldsa.verify.PublicKey)
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v10 : alloc.vec.Vec Std.U8)
  (i7 : Std.Usize)
  (decoded : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (holding1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, holding2) => prepare.party.Opened.vouch_loop1.body a i v i1 i2
      i3 i4 i5 i6 a1 l v1 v2 v3 v4 v5 v6 a2 z z1 z2 rows s m b s1 a3 t v7 v8 v9
      v10 i7 decoded iter1 holding2)
    (iter, holding1)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]: loop body 2:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.party.Opened.vouch_loop2.body
  (a : Array Std.U8 96#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i1 : Std.U64) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.U8) (a1 : Array Std.U8 64#usize)
  (l : prepare.echo.Links) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec prepare.lot.Sorted) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a2 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (s : setting.Setting) (m : members.Members) (b : nilas.list.Basis)
  (s1 : setting.Setting) (a3 : Array Std.U8 64#usize) (t : table.Terms)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec mldsa.verify.PublicKey)
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v10 : alloc.vec.Vec Std.U8)
  (i7 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (holding1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holding1)
  | some v11 =>
    let v12 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) rows
    let s2 := alloc.vec.Vec.deref v12
    let i8 ←
      table.Table.nonce
        {
          setting := s1,
          tab := a3,
          terms := t,
          base := v7,
          keys := v8,
          extend := v9,
          bytes := v10,
          entries := i7
        } v11
    let (v13, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) holding1
    let v14 ←
      prepare.party.Opened.put_record
        {
          session :=
            {
              group := a,
              me := i,
              shape :=
                {
                  note := v,
                  first := i1,
                  views := i2,
                  span := i3,
                  spare_nonces := i4,
                  spare_keys := i5,
                  attempt := i6
                },
              sid := a1
            },
          links := l,
          digests := v1,
          sorted := v2,
          base := v3,
          plan := { passing := v4, makers := v5, sums := v6 },
          digest := a2,
          keys := z,
          nonces := z1,
          columns := z2,
          rows
        } { setting := s, members := m, basis := b } s2 v11 i8 v13
    let holding2 := deref_mut_back v14
    ok (cont (iter1, holding2))

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]: loop 2:
    Source: 'freshet/src/prepare/party.rs' -/
@[rust_loop]
def _root_.freshet.prepare.party.Opened.vouch_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 96#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8) (i1 : Std.U64) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U8)
  (a1 : Array Std.U8 64#usize) (l : prepare.echo.Links)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec prepare.lot.Sorted) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec Std.U8)
  (v6 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (a2 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (s : setting.Setting) (m : members.Members) (b : nilas.list.Basis)
  (s1 : setting.Setting) (a3 : Array Std.U8 64#usize) (t : table.Terms)
  (v7 : alloc.vec.Vec Std.U32) (v8 : alloc.vec.Vec mldsa.verify.PublicKey)
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v10 : alloc.vec.Vec Std.U8)
  (i7 : Std.Usize) (holding1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, holding2) => prepare.party.Opened.vouch_loop2.body a i v i1 i2
      i3 i4 i5 i6 a1 l v1 v2 v3 v4 v5 v6 a2 z z1 z2 rows s m b s1 a3 t v7 v8 v9
      v10 i7 iter1 holding2)
    (iter, holding1)

/-- [freshet::prepare::party::{freshet::prepare::party::Opened}::vouch]:
    Source: 'freshet/src/prepare/party.rs' -/
def _root_.freshet.prepare.party.Opened.vouch
  (self : prepare.party.Opened) (group : prepare.shape.Group)
  (request : Slice Std.U8) (columns : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize) :
  Result (core.result.Result prepare.party.Finished Abort)
  := do
  let r ← prepare.party.Session.on self.session group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← prepare.shape.Shape.keys self.session.shape
    let i1 ← prepare.shape.SEED_LEN
    let i2 ← i1 * i
    let i3 := alloc.vec.Vec.len self.plan.makers
    let «at» ← i2 * i3
    let i4 := Slice.len request
    let i5 ← table.ENTRY_LEN
    let i6 ← i5 * self.session.shape.views
    let i7 ← «at» + i6
    if i4 != i7
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s := alloc.vec.Vec.deref self.sorted
      let s1 := alloc.vec.Vec.deref self.digests
      let r1 ←
        prepare.party.Plan.keys self.plan group self.session.sid s s1 request
      match r1 with
      | core.result.Result.Ok keys =>
        let s2 := alloc.vec.Vec.deref self.base
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
            { start := «at» }
        let r2 ←
          prepare.party.table group self.session.shape self.digest keys s2 s3
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let exist ←
            prepare.party.Opened.vouch_loop0
              { start := 0#usize, «end» := self.session.shape.views }
              self.nonces val true
          if exist
          then
            let i8 ← lift (UScalar.cast .U8 self.session.me)
            let a ← prepare.label.once_seed seed lasting val.tab i8
            let own ←
              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes))) self.columns
            let i9 ← self.session.me - 1#usize
            let v1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U32)) v i9
            let outside ← alloc.vec.Vec.is_empty Global v1
            if outside
            then
              let a1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) own
              let r3 ← prepare.party.Opened.decode_rows self group columns a1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let a2 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    own
                let v2 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                    self.keys
                let s4 := alloc.vec.Vec.deref v2
                let head ← holding.Holding.head self.session.me val.tab a2 s4
                let v3 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    head
                let i10 := alloc.vec.Vec.len v3
                let i11 ← setting.Setting.record_len group.setting
                let i12 ← i11 * self.session.shape.views
                let i13 ← i10 + i12
                let v4 := alloc.vec.Vec.with_capacity Std.U8 i13
                let holding1 ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    v4
                let (v5, deref_mut_back) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    holding1
                let v6 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    head
                let s5 := alloc.vec.Vec.deref v6
                let v7 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s5
                let holding2 := deref_mut_back v7
                let holding3 ←
                  prepare.party.Opened.vouch_loop1
                    { start := 0#usize, «end» := self.session.shape.views }
                    self.session.group self.session.me self.session.shape.note
                    self.session.shape.first self.session.shape.views
                    self.session.shape.span self.session.shape.spare_nonces
                    self.session.shape.spare_keys self.session.shape.attempt
                    self.session.sid self.links self.digests self.sorted
                    self.base self.plan.passing self.plan.makers self.plan.sums
                    self.digest self.keys self.nonces self.columns self.rows
                    group.setting group.members group.basis val.setting 
                    val.tab val.terms val.base val.keys val.extend val.bytes
                    val.entries val1 holding2
                let body ← card.statement group.members val.tab val.terms
                ok (core.result.Result.Ok
                  { table := val, holding := holding3, body })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  prepare.party.Finished (core.convert.FromSame Abort) residual
            else
              let _ ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new
                  (alloc.vec.Vec Std.U32))
              let a1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) own
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes)) self.keys
              let s4 := alloc.vec.Vec.deref v2
              let head ← holding.Holding.head self.session.me val.tab a1 s4
              let v3 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) head
              let i10 := alloc.vec.Vec.len v3
              let i11 ← setting.Setting.record_len group.setting
              let i12 ← i11 * self.session.shape.views
              let i13 ← i10 + i12
              let v4 := alloc.vec.Vec.with_capacity Std.U8 i13
              let holding1 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v4
              let (v5, deref_mut_back) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) holding1
              let v6 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) head
              let s5 := alloc.vec.Vec.deref v6
              let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s5
              let holding2 := deref_mut_back v7
              let holding3 ←
                prepare.party.Opened.vouch_loop2
                  { start := 0#usize, «end» := self.session.shape.views }
                  self.session.group self.session.me self.session.shape.note
                  self.session.shape.first self.session.shape.views
                  self.session.shape.span self.session.shape.spare_nonces
                  self.session.shape.spare_keys self.session.shape.attempt
                  self.session.sid self.links self.digests self.sorted
                  self.base self.plan.passing self.plan.makers self.plan.sums
                  self.digest self.keys self.nonces self.columns self.rows
                  group.setting group.members group.basis val.setting 
                  val.tab val.terms val.base val.keys val.extend val.bytes
                  val.entries holding2
              let body ← card.statement group.members val.tab val.terms
              ok (core.result.Result.Ok
                { table := val, holding := holding3, body })
          else ok (core.result.Result.Err Abort.Nonces)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            prepare.party.Finished (core.convert.FromSame Abort) residual
      | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Opening)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      prepare.party.Finished (core.convert.FromSame Abort) residual

end freshet
