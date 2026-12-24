-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
import Rust.GlazeJoinedSign.Funs.Blocks
import Rust.GlazeJoinedSign.Funs.CoreSrcOption
import Rust.GlazeJoinedSign.Funs.CoreSrcSliceCmp
import Rust.GlazeJoinedSign.Funs.GlazeProofSrcPack
import Rust.GlazeJoinedSign.Funs.Late
import Rust.GlazeJoinedSign.Funs.Nonce
import Rust.GlazeJoinedSign.Funs.Toss
import Rust.GlazeJoinedSign.Funs.Wire
import Rust.GlazeJoinedSign.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::sign::COMMIT]
    Source: 'glaze/joined/src/sign.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.sign.COMMIT : Std.U8 := 2#u8

/-- [glaze_joined::sign::SCORE]
    Source: 'glaze/joined/src/sign.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.sign.SCORE : Std.U8 := 3#u8

/-- [glaze_joined::sign::PROVE]
    Source: 'glaze/joined/src/sign.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.sign.PROVE : Std.U8 := 4#u8

/-- [glaze_joined::sign::{impl core::ops::drop::Drop for glaze_joined::sign::Drawn}::drop]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Drawn.Insts.CoreOpsDropDrop.drop
  (self : sign.Drawn) : Result sign.Drawn := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.y
  let i ←
    zeroize.Zeroize.Blanket.zeroize I64.Insts.ZeroizeDefaultIsZeroes
      self.radius
  ok { self with y := v, radius := i }

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::new]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.new
  (group : alloc.sync.Arc keys.Group) (key : keys.Key) :
  Result sign.Signer
  := do
  ok { group, key, pool := none, last := none }

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::key]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.impl.key (self : sign.Signer) : Result keys.Key := do
  ok self.key

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::into_key]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.into_key (self : sign.Signer) : Result keys.Key := do
  ok self.key

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::accept]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Signer.accept_loop0.body
  (key : keys.Key) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (place1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    if i1 = kp.id
    then ok (cont (iter1, i))
    else ok (cont (iter1, place1))

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::accept]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Signer.accept_loop0
  (iter : core.ops.range.Range Std.Usize) (key : keys.Key)
  (v : alloc.vec.Vec Std.Usize) (place1 : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, place2) => sign.Signer.accept_loop0.body key v iter1 place2)
    (iter, place1)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::accept]: loop body 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Signer.accept_loop1.body
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec sign.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sign.Block)) (alloc.vec.Vec sign.Block))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done state)
  | some _ =>
    let state1 ← alloc.vec.Vec.push state sign.Block.Fresh
    ok (cont (iter1, state1))

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::accept]: loop 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Signer.accept_loop1
  (iter : core.ops.range.Range Std.Usize) (state : alloc.vec.Vec sign.Block) :
  Result (alloc.vec.Vec sign.Block)
  := do
  loop
    (fun (iter1, state1) => sign.Signer.accept_loop1.body iter1 state1)
    (iter, state)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::accept]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.accept
  (self : sign.Signer) (ready : pool.Ready) :
  Result ((core.result.Result Unit sign.Abort) × sign.Signer)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let place1 := alloc.vec.Vec.len ready.set
  let i := alloc.vec.Vec.len ready.set
  let place2 ←
    sign.Signer.accept_loop0 { start := 0#usize, «end» := i } self.key
      ready.set place1
  let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let b ← keys.Key.serves self.key g1
  let (a, fits) ←
    if b
    then
      do
      let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self.key
      if ready.party = kp.id
      then
        let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self.key
        let b1 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
            ready.set kp1.set
        if b1
        then
          let i1 := alloc.vec.Vec.len ready.set
          if place2 < i1
          then
            let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self.key
            let b2 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                ready.group kp2.group
            let b3 : Bool ←
              if b2
              then
                do
                let g2 ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    self.group
                let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g2
                let b4 ←
                  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                    ready.name gp1.name
                if b4
                then
                  if ready.per_block = gp.row.core.per_block
                  then
                    core.cmp.PartialEq.ne.trait_default
                      (core.option.Option.Insts.CoreCmpPartialEqOption
                      (Array.Insts.CoreCmpPartialEqArray 64#usize
                      core.cmp.PartialEqU8)) self.last (some ready.sid)
                  else ok false
                else ok false
              else ok false
            ok (ready.name, b3)
          else ok (ready.name, false)
        else ok (ready.name, false)
      else ok (ready.name, false)
    else ok (ready.name, false)
  if fits
  then
    let state := alloc.vec.Vec.with_capacity sign.Block ready.blocks
    let state1 ←
      sign.Signer.accept_loop1 { start := 0#usize, «end» := ready.blocks }
        state
    ok (core.result.Result.Ok (),
      {
        self
          with
          pool :=
            (some
              {
                ready := { ready with «name» := a },
                place := place2,
                state := state1
              }),
          last := (some ready.sid)
      })
  else ok (core.result.Result.Err sign.Abort.Key, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::take]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.take
  (self : sign.Signer) (ready : pool.Ready) :
  Result ((core.result.Result Unit sign.Abort) × sign.Signer)
  := do
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self.key
  let b ← form.Form.bare kp.form
  if b
  then sign.Signer.accept self ready
  else ok (core.result.Result.Err sign.Abort.Key, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::closed]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.closed (self : sign.Pool) (b : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.state
  if b >= i
  then ok true
  else
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
        self.state b
    match b1 with
    | sign.Block.Fresh => ok false
    | sign.Block.Committed _ => ok false
    | sign.Block.Bound _ _ => ok false
    | sign.Block.Scored _ _ _ => ok false
    | sign.Block.Proved _ => ok true
    | sign.Block.Tossed _ => ok true
    | sign.Block.Spent => ok true

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::wipe]: loop body 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.wipe_loop0_loop0.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 65#usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v3 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v4 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a5 : Array glaze_proof.field.Fp 4#usize) (a6 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v11 : alloc.vec.Vec Std.U8)
  (i3 : Std.Usize) (v12 : alloc.vec.Vec sign.Block)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some other =>
    let b ←
      sign.Pool.closed
        {
          ready :=
            {
              sid := a,
              last := a1,
              toss := a2,
              set := v,
              party := i,
              group := a3,
              «name» := a4,
              blocks := i1,
              per_block := i2,
              e := v1,
              mu := v2,
              own_links := v3,
              links := v4,
              nodes := v5,
              ties := v6,
              seeds := v7,
              caps := v8,
              leaves := v9,
              nu := a5,
              early := a6,
              roots := v10,
              halves := v11
            },
          place := i3,
          state := v12
        } other
    ok (cont (iter1, all && b))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::wipe]: loop 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.wipe_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 65#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v3 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v4 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a5 : Array glaze_proof.field.Fp 4#usize) (a6 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v11 : alloc.vec.Vec Std.U8)
  (i3 : Std.Usize) (v12 : alloc.vec.Vec sign.Block) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => sign.Pool.wipe_loop0_loop0.body a a1 a2 v i a3 a4 i1
      i2 v1 v2 v3 v4 v5 v6 v7 v8 v9 a5 a6 v10 v11 i3 v12 iter1 all1)
    (iter, all)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::wipe]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.wipe_loop0.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 65#usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v1 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v5 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a5 : Array glaze_proof.field.Fp 4#usize) (a6 : Array Std.U8 64#usize)
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v9 : alloc.vec.Vec Std.U8)
  (i3 : Std.Usize) (v10 : alloc.vec.Vec sign.Block) (per : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v11 : alloc.vec.Vec glaze_proof.field.Fp)
  (v12 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize))) ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v11, v12))
  | some q =>
    let i4 ← 4#usize * q
    let i5 ← i4 / per
    let i6 ← 4#usize * q
    let i7 ← i6 + 3#usize
    let i8 ← i7 / per
    let i9 ← i8 + 1#usize
    let all ←
      sign.Pool.wipe_loop0_loop0 { start := i5, «end» := i9 } a a1 a2 v i a3 a4
        i1 i2 v11 v12 v1 v2 v3 v4 v5 v6 v7 a5 a6 v8 v9 i3 v10 true
    if all
    then
      let i10 ← 4#usize * q
      let i11 ← 4#usize * q
      let i12 ← i11 + 4#usize
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          glaze_proof.field.Fp) v11 { start := i10, «end» := i12 }
      let s1 ←
        Slice.Insts.ZeroizeZeroize.zeroize
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes s
      let (a7, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          glaze_proof.field.Fp 4#usize)) v12 q
      let a8 ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) a7
      let v13 := index_mut_back1 a8
      let v14 := index_mut_back s1
      ok (cont (iter1, v14, v13))
    else ok (cont (iter1, v11, v12))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::wipe]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.wipe_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 65#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v3 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v4 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a5 : Array glaze_proof.field.Fp 4#usize) (a6 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v11 : alloc.vec.Vec Std.U8)
  (i3 : Std.Usize) (v12 : alloc.vec.Vec sign.Block) (per : Std.Usize) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize)))
  := do
  loop
    (fun (iter1, v13, v14) => sign.Pool.wipe_loop0.body a a1 a2 v i a3 a4 i1 i2
      v3 v4 v5 v6 v7 v8 v9 a5 a6 v10 v11 i3 v12 per iter1 v13 v14)
    (iter, v1, v2)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::wipe]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.wipe
  (self : sign.Pool) (g : keys.Group) (b : Std.Usize) : Result sign.Pool := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.U8 32#usize)) self.ready.seeds b
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) a
  let (v, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) self.ready.caps b
  let (v1, v2) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let i ← b * gp.row.core.per_block
  let i1 ← i / 4#usize
  let i2 ← b + 1#usize
  let i3 ← i2 * gp.row.core.per_block
  let i4 ← core.num.Usize.div_ceil i3 4#usize
  let v3 := index_mut_back1 v2
  let v4 := index_mut_back a1
  let (v5, v6) ←
    sign.Pool.wipe_loop0 { start := i1, «end» := i4 } self.ready.sid
      self.ready.last self.ready.toss self.ready.set self.ready.party
      self.ready.group self.ready.name self.ready.blocks self.ready.per_block
      self.ready.e self.ready.mu self.ready.own_links self.ready.links
      self.ready.nodes self.ready.ties v4 v3 self.ready.leaves self.ready.nu
      self.ready.early self.ready.roots self.ready.halves self.place 
      self.state gp.row.core.per_block
  ok
    {
      self
        with
        ready := { self.ready with e := v5, mu := v6, seeds := v4, caps := v3 }
    }

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::retire]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.retire
  (self : sign.Signer) (block : Std.Usize) :
  Result ((core.result.Result Unit sign.Abort) × sign.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | some p =>
    let i := alloc.vec.Vec.len p.state
    if block < i
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) p.state block
      let v := index_mut_back sign.Block.Spent
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let p1 ← sign.Pool.wipe { p with state := v } g block
      ok (core.result.Result.Ok (), { self with pool := (some p1) })
    else ok (core.result.Result.Err sign.Abort.Coordinator, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::block]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.block
  (self : sign.Pool) (msg : Slice Std.U8) :
  Result (core.result.Result Std.Usize sign.Abort)
  := do
  let i := Slice.len msg
  if i < wire.HEAD
  then ok (core.result.Result.Err sign.Abort.Malformed)
  else
    let i1 ← Slice.index_usize msg 8#usize
    let i2 ← Slice.index_usize msg 9#usize
    let i3 ← Slice.index_usize msg 10#usize
    let i4 ← Slice.index_usize msg 11#usize
    let i5 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let b ← lift (UScalar.cast .Usize i5)
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) msg
        { «end» := 8#usize }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.ready.sid
        { «end» := 8#usize }
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b1
    then ok (core.result.Result.Err sign.Abort.Coordinator)
    else
      let i6 := alloc.vec.Vec.len self.state
      if b >= i6
      then ok (core.result.Result.Err sign.Abort.Coordinator)
      else ok (core.result.Result.Ok b)

/-- [glaze_joined::sign::hedged]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.hedged
  (key : keys.Key) (step : Std.U8) (context : Slice Std.U8)
  (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 context
  let request1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request msg
  let s := alloc.vec.Vec.deref request1
  let a ← keys.Key.hedge key step s fresh
  let wide ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) wide
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let i ← form.Form.secret kp.form
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1 { «end» := i }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.commit_loop0.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (g : keys.Group) (key : keys.Key)
  (b : Std.Usize) (f : glaze.params.Format) (i : Std.Usize)
  (context : Array Std.U8 70#usize) (late1 : Bool) (rounder : nonce.Rounder)
  (cell : Std.I64) (hide : zeroize.Zeroizing glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (turn : glaze.rotation.Rotation) (drawn : alloc.vec.Vec sign.Drawn)
  (radii : late.Radii)
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    glaze.rotation.Rotation × (alloc.vec.Vec sign.Drawn) × late.Radii ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize))))
    ((alloc.vec.Vec sign.Drawn) × late.Radii × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U16 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (drawn, radii, cells))
  | some k =>
    let i1 ← b * i
    let attempt ← i1 + k
    let (turn1, iter2) ←
      if late1
      then
        do
        let r ←
          if k > 0#usize
          then
            do
            let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
            let i2 ← late.turn g b k
            rotation.expand a1 kp.id i2
          else ok turn
        ok (r, iter1)
      else ok (turn, iter1)
    let s ← lift (Array.to_slice context)
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v b
    let fixed ← blocks.fixed s a2 attempt
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let shifts ← toss.shifts a1 kp.id attempt
    let i2 ← Array.index_usize shifts 0#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← Array.index_usize shifts 1#usize
    let i5 ← lift (UScalar.cast .Usize i4)
    let (latent, d1) ←
      glaze.latent.draw d fixed { shift := i3, shift2 := i5 } turn1
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes) fixed.direction
    let down ← glaze.fixed.FRAC - glaze.params.RADIUS_BITS
    let i6 ← down - 1#u32
    let i7 ← 1#i128 <<< i6
    let i8 ← latent.rho + i7
    let i9 ← i8 >>> down
    let radius ← lift (IScalar.cast .I64 i9)
    let (d2, radii1, nonce1) ←
      if late1
      then
        do
        let i10 ← glaze.params.Format.k f
        let veil ← late.veil key a b k i10
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.I128) latent.g { «end» := glaze.ring.N }
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes))) veil
        let s2 := alloc.vec.Vec.deref v2
        let (nonce2, d3) ← late.nonce d1 g key s1 s2
        let s3 ← lift (Array.to_slice context)
        let f1 ← glaze_proof.field.Fp.from_i64 radius
        let f2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) hide
        let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
        let (radii2, d4) ← late.Radii.push radii g s3 d3 f3
        ok (d4, radii2, nonce2)
      else
        do
        let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
        let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
        let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.I128) latent.g { «end» := glaze.ring.N }
        let (nonce2, d3) ←
          nonce.build d1 gp.samplers rounder gp1.public cell kp1.tested s1
        ok (d3, radii, nonce2)
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)))
        cells
    let s1 := alloc.vec.Vec.deref nonce1.cells
    let v3 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
        core.clone.CloneU16) v2 s1
    let i10 ← glaze.params.Format.l f
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.I64 256#usize)) nonce1.y { «end» := i10 }
    let v4 ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
        core.clone.CloneI64) s2
    let drawn1 ←
      alloc.vec.Vec.push drawn
        ({ y := v4, latent, radius, fixed := { fixed with direction := v1 } } :
        sign.Drawn)
    let cells1 := deref_mut_back v3
    ok (cont (iter2, d2, turn1, drawn1, radii1, cells1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (g : keys.Group) (key : keys.Key) (b : Std.Usize) (f : glaze.params.Format)
  (i : Std.Usize) (context : Array Std.U8 70#usize) (d : glaze.draw.Draw)
  (late1 : Bool) (turn : glaze.rotation.Rotation)
  (drawn : alloc.vec.Vec sign.Drawn) (radii : late.Radii)
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (rounder : nonce.Rounder) (cell : Std.I64)
  (hide : zeroize.Zeroizing glaze_proof.field.Fp) :
  Result ((alloc.vec.Vec sign.Drawn) × late.Radii × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U16 256#usize))))
  := do
  loop
    (fun (iter1, d1, turn1, drawn1, radii1, cells1) =>
      sign.Pool.commit_loop0.body a a1 v g key b f i context late1 rounder cell
      hide iter1 d1 turn1 drawn1 radii1 cells1)
    (iter, d, turn, drawn, radii, cells)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]: loop body 2:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.commit_loop1_loop0.body
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (count : Std.Usize) (mask : Std.U16) (k : Std.Usize)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some x =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)))
        cells
    let i ← k * count
    let i1 ← i + x
    let i2 ← i1 / glaze.ring.N
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        256#usize)) v i2
    let i3 ← x % glaze.ring.N
    let i4 ← Array.index_usize a i3
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) pad
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 x
    let i6 ← i4 + i5
    let i7 ← lift (i6 &&& mask)
    let i8 ← lift (UScalar.cast .U32 i7)
    let vals1 ← alloc.vec.Vec.push vals i8
    ok (cont (iter1, vals1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]: loop 2:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.commit_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (count : Std.Usize) (mask : Std.U16) (k : Std.Usize)
  (pad : zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  (vals : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, vals1) => sign.Pool.commit_loop1_loop0.body cells count mask k
      pad iter1 vals1)
    (iter, vals)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]: loop body 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.commit_loop1.body
  (i : Std.U32) (context : Array Std.U8 70#usize)
  (seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (count : Std.Usize) (mask : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s ← lift (Array.to_slice context)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let s1 := alloc.vec.Vec.deref v
    let v1 ← wire.cell_pad s s1 k count i
    let pad ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v1
    let vals := alloc.vec.Vec.with_capacity Std.U32 count
    let vals1 ←
      sign.Pool.commit_loop1_loop0 { start := 0#usize, «end» := count } cells
        count mask k pad vals
    let s2 := alloc.vec.Vec.deref vals1
    let out1 ← wire.pack_bits s2 i out
    ok (cont (iter1, out1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]: loop 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.commit_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (context : Array Std.U8 70#usize)
  (seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (cells : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 256#usize)))
  (out : alloc.vec.Vec Std.U8) (count : Std.Usize) (mask : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => sign.Pool.commit_loop1.body i context seed cells
      count mask iter1 out1)
    (iter, out)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::commit]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.commit
  (self : sign.Pool) (g : keys.Group) (key : keys.Key) (msg : Slice Std.U8)
  (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Pool)
  := do
  let b ← keys.blank fresh
  if b
  then ok (core.result.Result.Err sign.Abort.Bytes, self)
  else
    let r ← sign.Pool.block self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len msg
      if i != wire.HEAD
      then ok (core.result.Result.Err sign.Abort.Malformed, self)
      else
        let b1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            sign.Block) self.state val
        let b2 : Bool ←
          match b1 with
          | sign.Block.Fresh => ok true
          | sign.Block.Committed _ => ok false
          | sign.Block.Bound _ _ => ok false
          | sign.Block.Scored _ _ _ => ok false
          | sign.Block.Proved _ => ok false
          | sign.Block.Tossed _ => ok false
          | sign.Block.Spent => ok false
        if b2
        then
          let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
          let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
          let i1 ← lift (UScalar.cast .U32 val)
          let context ← toss.context self.ready.sid kp.id i1
          let s ← lift (Array.to_slice context)
          let s1 ← lift (Array.to_slice context)
          let z ← sign.hedged key sign.COMMIT s1 msg fresh
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) z
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) v ()
          let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s2 ]))
          let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/commit") s3
          let i2 ← wire.seed_bytes g
          let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
          let seed ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) seed
          let i3 := alloc.vec.Vec.len v2
          let i4 ← late.root_bytes g
          let «at» ← i3 - i4
          let late1 ← late.serves g
          let (v3, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) seed
          let (s4, index_mut_back) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v3
              { «end» := «at» }
          let (d1, s5) ← glaze.draw.Draw.fill d s4
          let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
          let i5 ← late.turn g val 0#usize
          let turn ← rotation.expand self.ready.toss kp1.id i5
          let drawn :=
            alloc.vec.Vec.with_capacity sign.Drawn gp.row.core.per_block
          let radii ← late.Radii.new gp.row.core.per_block
          let i6 ← glaze.params.Format.k gp.row.core.format
          let i7 ← gp.row.core.per_block * i6
          let v4 := alloc.vec.Vec.with_capacity (Array Std.U16 256#usize) i7
          let cells ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
              U16.Insts.ZeroizeDefaultIsZeroes))) v4
          let rounder ← nonce.Rounder.new
          let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
          let (seed1, f) ←
            if late1
            then
              do
              let s6 ← lift (Array.to_slice context)
              let a ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array Std.U8 32#usize)) self.ready.seeds val
              let f1 ← relation.radius_mask s6 a
              let v5 := index_mut_back s5
              let seed2 := deref_mut_back v5
              ok (seed2, f1)
            else
              let v5 := index_mut_back s5
              let seed2 := deref_mut_back v5
              ok (seed2, glaze_proof.field.Fp.ZERO)
          let hide ←
            zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
              glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) f
          let (drawn1, radii1, cells1) ←
            sign.Pool.commit_loop0
              { start := 0#usize, «end» := gp.row.core.per_block }
              self.ready.sid self.ready.toss self.ready.seeds g key val
              gp.row.core.format gp.row.core.per_block context d1 late1 turn
              drawn radii cells rounder gp1.follows.score.cell hide
          let seed2 ←
            if late1
            then
              do
              let (v5, deref_mut_back1) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) seed1
              let (s6, index_mut_back1) ←
                alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v5
                  { start := «at» }
              let s7 ← lift (Array.to_slice context)
              let z1 ← late.Radii.root radii1 g s7
              let v6 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) z1
              let s8 := alloc.vec.Vec.deref v6
              let s9 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s8
              let v7 := index_mut_back1 s9
              ok (deref_mut_back1 v7)
            else ok seed1
          let i8 ← wire.cells_bytes g
          let i9 ← gp.row.core.per_block * i8
          let i10 ← 64#usize + i9
          let out := alloc.vec.Vec.with_capacity Std.U8 i10
          let s6 ← lift (Array.to_slice context)
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) seed2
          let s7 := alloc.vec.Vec.deref v5
          let a ← wire.pad_commit s6 s7
          let a1 ←
            ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
          let s8 ← lift (Array.to_slice a1)
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
          let i11 ← glaze.params.Format.k gp.row.core.format
          let count ← i11 * glaze.ring.N
          let i12 ← 1#u16 <<< gp.row.core.cell_bits
          let mask ← i12 - 1#u16
          let out2 ←
            sign.Pool.commit_loop1
              { start := 0#usize, «end» := gp.row.core.per_block }
              gp.row.core.cell_bits context seed2 cells1 out1 count mask
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val
          let v6 :=
            index_mut_back1 (sign.Block.Committed
              { drawn := drawn1, seed := seed2, radii := radii1 })
          ok (core.result.Result.Ok out2, { self with state := v6 })
        else ok (core.result.Result.Err sign.Abort.Coordinator, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
      ok (r1, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::commit_on]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.commit_on
  (self : sign.Signer) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← sign.Pool.commit p g self.key msg fresh
    ok (r, { self with pool := (some p1) })

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::commit]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.commit
  (self : sign.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  let s ← lift (Array.to_slice fresh)
  sign.Signer.commit_on self msg s

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::open_sent]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.open_sent
  (self : sign.Signer) (head : Slice Std.U8) : Result Unit := do
  match self.pool with
  | none => ok ()
  | some p =>
    let r ← sign.Pool.block p head
    match r with
    | core.result.Result.Ok b =>
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
          p.state b
      match b1 with
      | sign.Block.Fresh => ok ()
      | sign.Block.Committed _ => ok ()
      | sign.Block.Bound c _ =>
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) c.seed
        let s := alloc.vec.Vec.deref v
        ct.open_slice core.marker.CopyU8 s
      | sign.Block.Scored c _ scored =>
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) c.seed
        let s := alloc.vec.Vec.deref v
        ct.open_slice core.marker.CopyU8 s
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) scored.scores
        let s1 := alloc.vec.Vec.deref v1
        ct.open_slice glaze_proof.field.Fp.Insts.CoreMarkerCopy s1
      | sign.Block.Proved _ => ok ()
      | sign.Block.Tossed _ => ok ()
      | sign.Block.Spent => ok ()
    | core.result.Result.Err _ => ok ()

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::reveal]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.reveal_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (set : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← lift (UScalar.cast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let set1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 set s
    ok (cont (iter1, set1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::reveal]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.reveal_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (set : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, set1) => sign.Pool.reveal_loop.body v iter1 set1)
    (iter, set)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::reveal]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.reveal
  (self : sign.Pool) (g : keys.Group) (msg : Slice Std.U8)
  (approved : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Pool)
  := do
  let r ← sign.Pool.block self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len msg
    let i1 ← wire.HEAD + 64#usize
    if i != i1
    then ok (core.result.Result.Err sign.Abort.Malformed, self)
    else
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
          self.state val
      let b1 : Bool ←
        match b with
        | sign.Block.Fresh => ok false
        | sign.Block.Committed _ => ok true
        | sign.Block.Bound _ _ => ok false
        | sign.Block.Scored _ _ _ => ok false
        | sign.Block.Proved _ => ok false
        | sign.Block.Tossed _ => ok false
        | sign.Block.Spent => ok false
      if b1
      then
        let (b2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            sign.Block) self.state val
        let (b3, b4) := core.mem.replace b2 sign.Block.Spent
        match b3 with
        | sign.Block.Fresh =>
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Coordinator,
            { self with state := v })
        | sign.Block.Committed c =>
          let digest := Array.repeat 64#usize 0#u8
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut digest)
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
              { start := wire.HEAD }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
          let mu ← glaze.fips.mu gp.public approved
          let i2 := alloc.vec.Vec.len self.ready.set
          let i3 ← 2#usize * i2
          let set := alloc.vec.Vec.with_capacity Std.U8 i3
          let i4 := alloc.vec.Vec.len self.ready.set
          let digest1 := to_slice_mut_back s2
          let v := index_mut_back b4
          let set1 ←
            sign.Pool.reveal_loop { start := 0#usize, «end» := i4 }
              self.ready.set set
          let s3 ← lift (Array.to_slice self.ready.last)
          let s4 ← lift (Array.to_slice self.ready.toss)
          let i5 ← lift (UScalar.cast .U32 val)
          let a ← lift (core.num.U32.to_le_bytes i5)
          let s5 ← lift (Array.to_slice a)
          let s6 := alloc.vec.Vec.deref set1
          let s7 ← lift (Array.to_slice mu)
          let s8 ← lift (Array.to_slice digest1)
          let s9 ←
            lift (Array.to_slice
              (Array.make 6#usize [ s3, s4, s5, s6, s7, s8 ]))
          let content ← wire.digest (Rust.toStr "glaze-joined/content") s9
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) c.seed
          let s10 := alloc.vec.Vec.deref v1
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s10
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) v val
          let v2 :=
            index_mut_back1 (sign.Block.Bound c
              { digest := digest1, content, mu })
          ok (core.result.Result.Ok out, { self with state := v2 })
        | sign.Block.Bound _ _ =>
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Coordinator,
            { self with state := v })
        | sign.Block.Scored _ _ _ =>
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Coordinator,
            { self with state := v })
        | sign.Block.Proved _ =>
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Coordinator,
            { self with state := v })
        | sign.Block.Tossed _ =>
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Coordinator,
            { self with state := v })
        | sign.Block.Spent =>
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Coordinator,
            { self with state := v })
      else ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
    ok (r1, self)

/-- [glaze_joined::sign::names]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.names
  (key : keys.Key) (group : Array Std.U8 64#usize) (set : Slice Std.Usize) :
  Result Bool
  := do
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 group kp.group
  if b
  then
    let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.Usize)
        kp1.set ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize set s
  else ok false

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::reveal_closed]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.reveal_closed
  (self : sign.Signer) (msg : Slice Std.U8) (approved : sign.Approval) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  let ours ← sign.names self.key approved.key approved.set
  match self.pool with
  | none => ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | some p =>
    if ours
    then
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let (r, p1) ← sign.Pool.reveal p g msg approved.message
      ok (r, { self with pool := (some p1) })
    else ok (core.result.Result.Err sign.Abort.Key, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::reveal]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.reveal
  (self : sign.Signer) (msg : Slice Std.U8) (approved : sign.Approval) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  let (r, self1) ← sign.Signer.reveal_closed self msg approved
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    sign.Signer.open_sent self1 msg
    let s := alloc.vec.Vec.deref val
    ct.open_slice core.marker.CopyU8 s
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
    ok (r1, self1)

/-- [glaze_joined::sign::widened]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.widened
  (g : keys.Group) (kc : Array Std.I64 256#usize)
  (latent : glaze.latent.Latent) :
  Result Std.I128
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← glaze.latent.BITS - glaze.fixed.FRAC
  let i1 ← latent.rho <<< i
  let square ← glaze.fixed.mul i1 latent.rho
  let i2 ← glaze.score.padded gp.follows.score kc gp.follows.numbers.b latent
  let i3 ← i2 + gp.follows.lift
  let i4 ← glaze.fixed.mul_shift square gp.follows.half_t 96#u32
  i3 - i4

/-- [glaze_joined::sign::sent_score]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.sent_score
  (g : keys.Group) (key : keys.Key) (c : Array Std.I64 256#usize)
  (latent : glaze.latent.Latent) (e : glaze_proof.field.Fp)
  (d : glaze.draw.Draw) :
  Result ((Option glaze_proof.field.Fp) × glaze.draw.Draw)
  := do
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let o ← glaze.score.pad kp.tested.kappa c gp.follows.numbers.b
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (kc, _) := val
    let i ← sign.widened g kc latent
    let (units, d1) ← glaze.score.dithered d i
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) kc
    let f ← glaze_proof.field.Fp.from_i64 units
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add e f
    ok (some f1, d1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        glaze_proof.field.Fp residual
    ok (o1, d)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::score]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.score_loop.body
  (v : alloc.vec.Vec glaze_proof.field.Fp) (g : keys.Group) (key : keys.Key)
  (msg : Slice Std.U8) (b : Std.Usize) (per : Std.Usize) (bytes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (committed : sign.Committed)
  (d : glaze.draw.Draw) (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v2 : alloc.vec.Vec Bool)
  (scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Committed ×
    glaze.draw.Draw × (alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Bool) × (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Bool)
    (sign.Committed × (alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Bool) × (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (committed, v1, v2, scores, fit))
  | some k =>
    let c_tilde := Array.repeat 64#usize 0#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c_tilde
        { «end» := bytes }
    let i ← k * bytes
    let i1 ← wire.HEAD + i
    let i2 ← k + 1#usize
    let i3 ← i2 * bytes
    let i4 ← wire.HEAD + i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := i1, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let c_tilde1 := index_mut_back s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) c_tilde1
        { «end» := bytes }
    let c ← wire.challenge g s3
    let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let live ← glaze.steer.admissible gp.row.core.format c
    let (committed1, d1, fit1, iter2, score) ←
      if live
      then
        if fit
        then
          do
          let i5 ← b * per
          let i6 ← i5 + k
          let e ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              glaze_proof.field.Fp) v i6
          let d2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              sign.Drawn) committed.drawn k
          let (o1, d3) ← sign.sent_score g key c d2.latent e d
          let (b1, f) ←
            match o1 with
            | none => ok (false, glaze_proof.field.Fp.ZERO)
            | some o2 => ok (true, o2)
          ok (committed, d3, b1, iter1, f)
        else ok (committed, d, false, iter1, glaze_proof.field.Fp.ZERO)
      else ok (committed, d, fit, iter1, glaze_proof.field.Fp.ZERO)
    let (d2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        sign.Drawn) committed1.drawn k
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes) d2.latent.g
    let v4 := index_mut_back1 { d2 with latent := { d2.latent with g := v3 } }
    let (d3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        sign.Drawn) v4 k
    let i5 ←
      zeroize.Zeroize.Blanket.zeroize I128.Insts.ZeroizeDefaultIsZeroes
        d3.latent.rho
    let v5 :=
      index_mut_back2 { d3 with latent := { d3.latent with rho := i5 } }
    let (d4, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        sign.Drawn) v5 k
    let i6 ←
      zeroize.Zeroize.Blanket.zeroize Usize.Insts.ZeroizeDefaultIsZeroes
        d4.latent.shell
    let v6 ← alloc.vec.Vec.push v1 c_tilde1
    let v7 ← alloc.vec.Vec.push v2 live
    let (v8, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) scores
    let v9 ← alloc.vec.Vec.push v8 score
    let scores1 := deref_mut_back v9
    let v10 :=
      index_mut_back3 { d4 with latent := { d4.latent with shell := i6 } }
    ok (cont (iter2, { committed1 with drawn := v10 }, d1, v6, v7, scores1,
      fit1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::score]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.score_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (g : keys.Group) (key : keys.Key)
  (msg : Slice Std.U8) (b : Std.Usize) (per : Std.Usize) (bytes : Std.Usize)
  (committed : sign.Committed) (d : glaze.draw.Draw)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize)) (v2 : alloc.vec.Vec Bool)
  (scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (fit : Bool) :
  Result (sign.Committed × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec Bool) × (zeroize.Zeroizing (alloc.vec.Vec
    glaze_proof.field.Fp)) × Bool)
  := do
  loop
    (fun (iter1, committed1, d1, v3, v4, scores1, fit1) =>
      sign.Pool.score_loop.body v g key msg b per bytes iter1 committed1 d1 v3
      v4 scores1 fit1)
    (iter, committed, d, v1, v2, scores, fit)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::score]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.score
  (self : sign.Pool) (g : keys.Group) (key : keys.Key) (msg : Slice Std.U8)
  (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Pool)
  := do
  let b ← keys.blank fresh
  if b
  then ok (core.result.Result.Err sign.Abort.Bytes, self)
  else
    let r ← sign.Pool.block self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
      let bytes ← wire.hash_bytes g
      let i := Slice.len msg
      let i1 ← gp.row.core.per_block * bytes
      let i2 ← wire.HEAD + i1
      if i != i2
      then ok (core.result.Result.Err sign.Abort.Malformed, self)
      else
        let b1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            sign.Block) self.state val
        let b2 : Bool ←
          match b1 with
          | sign.Block.Fresh => ok false
          | sign.Block.Committed _ => ok false
          | sign.Block.Bound _ _ => ok true
          | sign.Block.Scored _ _ _ => ok false
          | sign.Block.Proved _ => ok false
          | sign.Block.Tossed _ => ok false
          | sign.Block.Spent => ok false
        if b2
        then
          let (b3, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val
          let (b4, b5) := core.mem.replace b3 sign.Block.Spent
          match b4 with
          | sign.Block.Fresh =>
            let v := index_mut_back b5
            ok (core.result.Result.Err sign.Abort.Coordinator,
              { self with state := v })
          | sign.Block.Committed _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err sign.Abort.Coordinator,
              { self with state := v })
          | sign.Block.Bound c bound1 =>
            let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
            let i3 ← lift (UScalar.cast .U32 val)
            let context ← toss.context self.ready.sid kp.id i3
            let s ← lift (Array.to_slice context)
            let s1 ← lift (Array.to_slice context)
            let z ← sign.hedged key sign.SCORE s1 msg fresh
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
                Std.U8) v ()
            let s3 ← lift (Array.to_slice (Array.make 2#usize [ s, s2 ]))
            let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/score") s3
            let v1 :=
              alloc.vec.Vec.with_capacity glaze_proof.field.Fp
                gp.row.core.per_block
            let scores ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket
                glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
            let v2 :=
              alloc.vec.Vec.with_capacity (Array Std.U8 64#usize)
                gp.row.core.per_block
            let v3 := alloc.vec.Vec.with_capacity Bool gp.row.core.per_block
            let v4 := index_mut_back b5
            let (committed, v5, v6, z1, fit) ←
              sign.Pool.score_loop
                { start := 0#usize, «end» := gp.row.core.per_block }
                self.ready.e g key msg val gp.row.core.per_block bytes c d v2
                v3 scores true
            if fit
            then
              let v7 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) z1
              let s4 := alloc.vec.Vec.deref v7
              let out ← wire.put_fps s4
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  sign.Block) v4 val
              let v8 :=
                index_mut_back1 (sign.Block.Scored committed bound1
                  { c_tilde := v5, live := v6, scores := z1 })
              ok (core.result.Result.Ok out, { self with state := v8 })
            else
              let self1 ← sign.Pool.wipe { self with state := v4 } g val
              ok (core.result.Result.Err sign.Abort.Nobody, self1)
          | sign.Block.Scored _ _ _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err sign.Abort.Coordinator,
              { self with state := v })
          | sign.Block.Proved _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err sign.Abort.Coordinator,
              { self with state := v })
          | sign.Block.Tossed _ =>
            let v := index_mut_back b5
            ok (core.result.Result.Err sign.Abort.Coordinator,
              { self with state := v })
          | sign.Block.Spent =>
            let v := index_mut_back b5
            ok (core.result.Result.Err sign.Abort.Coordinator,
              { self with state := v })
        else ok (core.result.Result.Err sign.Abort.Coordinator, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
      ok (r1, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::score_closed]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.score_closed
  (self : sign.Signer) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | some p =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let (r, p1) ← sign.Pool.score p g self.key msg fresh
    ok (r, { self with pool := (some p1) })

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::score]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.score
  (self : sign.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  let s ← lift (Array.to_slice fresh)
  let (r, self1) ← sign.Signer.score_closed self msg s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    sign.Signer.open_sent self1 msg
    let s1 := alloc.vec.Vec.deref val
    ct.open_slice core.marker.CopyU8 s1
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
    ok (r1, self1)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::open_leaf::{impl core::ops::function::FnOnce<(glaze_joined::relation::Fail,), glaze_joined::sign::Abort> for glaze_joined::sign::{glaze_joined::sign::Pool}::open_leaf::{closure}}::call_once]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
  (c : sign.Pool.open_leaf.closure) (tupled_args : relation.Fail) :
  Result sign.Abort
  := do
  ok sign.Abort.Nobody

/-- Trait implementation: [glaze_joined::sign::{glaze_joined::sign::Pool}::open_leaf::{impl core::ops::function::FnOnce<(glaze_joined::relation::Fail,), glaze_joined::sign::Abort> for glaze_joined::sign::{glaze_joined::sign::Pool}::open_leaf::{closure}}]
    Source: 'glaze/joined/src/sign.rs' -/
@[reducible]
def _root_.glaze_joined.sign.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort :
  core.ops.function.FnOnce sign.Pool.open_leaf.closure relation.Fail sign.Abort
  := {
  call_once :=
    sign.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once
}

/-- [glaze_joined::sign::add_radius]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.add_radius
  (out : alloc.vec.Vec Std.U8) (g : keys.Group) (radii : late.Radii)
  (context : Slice Std.U8) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← late.serves g
  if b
  then
    let z ← late.Radii.open radii g context k
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  else ok out

/-- [glaze_joined::sign::held]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.held
  (st : relation.Statement) (r : pool.Ready) (key : keys.Key) (b : Std.Usize) :
  Result relation.Block
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) r.seeds b
  let a1 ← keys.Key.kappa key
  ok
    {
      layout := st.numbers.layout,
      context := st.context,
      seed := a,
      kappa := a1,
      nu := r.nu
    }

/-- [glaze_joined::sign::statement]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.statement
  (g : keys.Group) (r : pool.Ready) (b : Std.Usize) (k : Std.Usize)
  (claim : sign.Claim) :
  Result relation.Statement
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← b * gp.row.core.per_block
  let attempt ← i + k
  let i1 ← wire.hash_bytes g
  let c_tilde ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) claim.c_tilde
      { «end» := i1 }
  let f ← Array.index_usize claim.link 0#usize
  let f1 ← Array.index_usize claim.link 1#usize
  let f2 ← Array.index_usize claim.link 2#usize
  let f3 ← Array.index_usize claim.link 3#usize
  let f4 ← Array.index_usize claim.tie 0#usize
  let f5 ← Array.index_usize claim.tie 1#usize
  let f6 ← Array.index_usize claim.tie 2#usize
  let f7 ← Array.index_usize claim.tie 3#usize
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [ claim.score, f, f1, f2, f3, f4, f5, f6, f7 ]))
  let values ← wire.put_fps s
  let i2 ← lift (UScalar.cast .U16 claim.party)
  let party ← lift (core.num.U16.to_le_bytes i2)
  let i3 ← lift (UScalar.cast .U16 k)
  let number ← lift (core.num.U16.to_le_bytes i3)
  let s1 ← lift (Array.to_slice claim.content)
  let s2 ← lift (Array.to_slice party)
  let s3 ← lift (Array.to_slice number)
  let s4 := alloc.vec.Vec.deref values
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let v ← rows.record gp1.row
  let s5 := alloc.vec.Vec.deref v
  let i4 ← lift (UScalar.cast .U32 b)
  let a ← toss.context r.sid claim.party i4
  let s6 ←
    lift (Array.to_slice (Array.make 6#usize [ s1, s2, s3, c_tilde, s4, s5 ]))
  let a1 ← wire.digest (Rust.toStr "glaze-joined/statement") s6
  let i5 ← lift (UScalar.cast .U64 attempt)
  let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let a2 ← wire.challenge g c_tilde
  let i6 ← late.turn g b k
  let v1 ← rotation.matrix r.toss claim.party i6
  let a3 ← toss.shifts r.toss claim.party attempt
  let a4 ← toss.lambda r.toss
  let a5 ← toss.upsilon r.toss claim.party
  ok
    {
      context := a,
      binding := a1,
      attempt := i5,
      numbers := gp2.follows.numbers,
      c := a2,
      rotation := v1,
      shifts := a3,
      lambda := a4,
      upsilon := a5,
      tie := claim.tie,
      score := claim.score,
      link := claim.link
    }

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::open_leaf]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.open_leaf
  (self : sign.Pool) (g : keys.Group) (key : keys.Key) (b : Std.Usize)
  (k : Std.Usize) (committed : sign.Committed) (bound1 : sign.Bound)
  (scored : sign.Scored) (seed : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) sign.Abort)
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← b * gp.row.core.per_block
  let attempt ← i + k
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) scored.c_tilde k
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) scored.scores
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze_proof.field.Fp) v k
  let i1 ← attempt / 4#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_proof.field.Fp 4#usize)) self.ready.own_links i1
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      glaze_proof.field.Fp 4#usize)) self.ready.ties self.place
  let st ←
    sign.statement g self.ready b k
      {
        party := kp.id,
        content := bound1.content,
        c_tilde := a,
        score := f,
        link := a1,
        tie := a2
      }
  let drawn ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Drawn)
      committed.drawn k
  let s := alloc.vec.Vec.deref self.ready.e
  let s1 := alloc.vec.Vec.deref self.ready.mu
  let pre ← blocks.pre drawn.fixed s s1 attempt
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let block ← sign.held st self.ready key b
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.ready.caps b
  let s2 := alloc.vec.Vec.deref v1
  let proof ← relation.prove st block s2 pre drawn.radius seed
  let _ ← blocks.wipe pre
  let r ←
    core.result.Result.map_err
      sign.Pool.open_leaf.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort
      proof ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let proof1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
    let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
    let i2 ← blocks.depth gp2.row.core.per_block
    let i3 ← 64#usize * i2
    let i4 ← wire.LINK + i3
    let i5 ← late.path_bytes g
    let front ← i4 + i5
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) proof1
    let i6 := alloc.vec.Vec.len v2
    let i7 ← front + i6
    let out := alloc.vec.Vec.with_capacity Std.U8 i7
    let s3 ← lift (Array.to_slice a1)
    let v3 ← wire.put_fps s3
    let s4 := alloc.vec.Vec.deref v3
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
    let s5 ← lift (Array.to_slice st.context)
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.ready.leaves b
    let s6 := alloc.vec.Vec.deref v4
    let v5 ← blocks.shorts gp1.follows.numbers.layout.block.digest s6
    let s7 := alloc.vec.Vec.deref v5
    let (_, path) ←
      blocks.root_and_path gp1.follows.numbers.layout.block.digest s5 s7 k
    let s8 := alloc.vec.Vec.deref path
    ct.open_slice (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) s8
    let s9 := alloc.vec.Vec.deref path
    let v6 ← blocks.packed gp1.follows.numbers.layout.block.digest s9
    let s10 := alloc.vec.Vec.deref v6
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s10
    let s11 ← lift (Array.to_slice st.context)
    let out3 ← sign.add_radius out2 g committed.radii s11 k
    let v7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) proof1
    let s12 := alloc.vec.Vec.deref v7
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s12
    ok (core.result.Result.Ok out4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::called]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.called_loop.body
  (b : Std.Usize) (call : sign.Call) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cms : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (sign.Call × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (call, cms))
  | some l =>
    let i ← size * l
    let i1 ← l + 1#usize
    let i2 ← size * i1
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        call.seeds { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v l
    let i4 ← lift (UScalar.cast .U32 b)
    let a1 ← toss.context a i3 i4
    let s ← lift (Array.to_slice a1)
    let a2 ← wire.pad_commit s seed
    let cms1 ← alloc.vec.Vec.push cms a2
    ok (cont (iter1, cms1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::called]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.called_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize) (call : sign.Call)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize) (size : Std.Usize)
  (cms : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (sign.Call × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, cms1) => sign.Pool.called_loop.body b call a v size iter1
      cms1)
    (iter, cms)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::called]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.called
  (self : sign.Pool) (g : keys.Group) (b : Std.Usize)
  (committed : sign.Committed) (bound1 : sign.Bound) (scored : sign.Scored)
  (call : sign.Call) :
  Result (core.result.Result Unit sign.Abort)
  := do
  let size ← wire.seed_bytes g
  let i := alloc.vec.Vec.len self.ready.set
  let cms := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := alloc.vec.Vec.len self.ready.set
  let (call1, cms1) ←
    sign.Pool.called_loop { start := 0#usize, «end» := i1 } b call
      self.ready.sid self.ready.set size cms
  let s := alloc.vec.Vec.deref call1.sum
  let a ← wire.sum_leaf self.ready.sid b call1.k s
  let s1 := alloc.vec.Vec.deref call1.path
  let root ← wire.sum_root a call1.k s1
  let s2 := alloc.vec.Vec.deref cms1
  let a1 ← wire.bound s2 root
  let b1 ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 bound1.digest
  if b1
  then ok (core.result.Result.Err sign.Abort.Coordinator)
  else
    let i2 ← size * self.place
    let i3 ← self.place + 1#usize
    let i4 ← size * i3
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        call1.seeds { start := i2, «end» := i4 }
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) committed.seed
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let b2 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s3 s4
    if b2
    then ok (core.result.Result.Err sign.Abort.Coordinator)
    else
      let b3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
          scored.live call1.k
      if b3
      then
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) call1.scores self.place
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) scored.scores
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            glaze_proof.field.Fp) v1 call1.k
        let b4 ←
          core.cmp.PartialEq.ne.trait_default
            glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp f f1
        if b4
        then ok (core.result.Result.Err sign.Abort.Coordinator)
        else
          let s5 := alloc.vec.Vec.deref call1.scores
          let b5 ← wire.in_window g s5
          if b5
          then
            let s6 := alloc.vec.Vec.deref self.ready.set
            let s7 := alloc.vec.Vec.deref call1.sum
            let s8 := alloc.vec.Vec.deref call1.seeds
            let cells ← wire.open_sum g self.ready.sid s6 b call1.k s7 s8
            let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
            let r ← core.option.Option.ok_or cells sign.Abort.Malformed
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let s9 := alloc.vec.Vec.deref val
              let o ← steer.steer gp.steering bound1.mu s9
              match o with
              | none => ok (core.result.Result.Err sign.Abort.Coordinator)
              | some pick =>
                let a2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array Std.U8 64#usize)) scored.c_tilde call1.k
                let b6 ←
                  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                    pick.c_tilde a2
                if b6
                then ok (core.result.Result.Ok ())
                else ok (core.result.Result.Err sign.Abort.Coordinator)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame sign.Abort) residual
          else ok (core.result.Result.Err sign.Abort.Coordinator)
      else ok (core.result.Result.Err sign.Abort.Coordinator)

/-- [glaze_joined::sign::read_call]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.read_call
  (g : keys.Group) (msg : Slice Std.U8) : Result (Option sign.Call) := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let depth ← blocks.depth gp1.row.core.per_block
  let sum_at ← wire.HEAD + 2#usize
  let i ← wire.cells_bytes g
  let path_at ← sum_at + i
  let i1 ← 64#usize * depth
  let seeds_at ← path_at + i1
  let i2 ← wire.seed_bytes g
  let i3 ← i2 * gp.row.core.signers
  let scores_at ← seeds_at + i3
  let i4 := Slice.len msg
  let i5 ← glaze_proof.pack.fp_bytes gp.row.core.signers
  let i6 ← scores_at + i5
  if i4 != i6
  then ok none
  else
    let i7 ← Slice.index_usize msg wire.HEAD
    let i8 ← wire.HEAD + 1#usize
    let i9 ← Slice.index_usize msg i8
    let i10 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i7, i9 ]))
    let i11 ← lift (UScalar.cast .Usize i10)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := sum_at, «end» := path_at }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := path_at, «end» := seeds_at }
    let v1 ← wire.arrays 64#usize s1
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := seeds_at, «end» := scores_at }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) msg
        { start := scores_at }
    let o ← wire.get_fps s3 gp.row.core.signers
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (some { k := i11, sum := v, path := v1, seeds := v2, scores := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        sign.Call residual

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::prove]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.prove
  (self : sign.Pool) (g : keys.Group) (key : keys.Key) (msg : Slice Std.U8)
  (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Pool)
  := do
  let b ← keys.blank fresh
  if b
  then ok (core.result.Result.Err sign.Abort.Bytes, self)
  else
    let r ← sign.Pool.block self msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← sign.read_call g msg
      let r1 ← core.option.Option.ok_or o sign.Abort.Malformed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
        if val1.k >= gp.row.core.per_block
        then ok (core.result.Result.Err sign.Abort.Coordinator, self)
        else
          let b1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              sign.Block) self.state val
          let b2 : Bool ←
            match b1 with
            | sign.Block.Fresh => ok false
            | sign.Block.Committed _ => ok false
            | sign.Block.Bound _ _ => ok false
            | sign.Block.Scored _ _ _ => ok true
            | sign.Block.Proved _ => ok false
            | sign.Block.Tossed _ => ok false
            | sign.Block.Spent => ok false
          if b2
          then
            let (b3, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                sign.Block) self.state val
            let (b4, b5) := core.mem.replace b3 sign.Block.Spent
            match b4 with
            | sign.Block.Fresh =>
              let v := index_mut_back b5
              ok (core.result.Result.Err sign.Abort.Coordinator,
                { self with state := v })
            | sign.Block.Committed _ =>
              let v := index_mut_back b5
              ok (core.result.Result.Err sign.Abort.Coordinator,
                { self with state := v })
            | sign.Block.Bound _ _ =>
              let v := index_mut_back b5
              ok (core.result.Result.Err sign.Abort.Coordinator,
                { self with state := v })
            | sign.Block.Scored c bound1 scored =>
              let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
              let i ← lift (UScalar.cast .U32 val)
              let context ← toss.context self.ready.sid kp.id i
              let s ← lift (Array.to_slice context)
              let seed ← sign.hedged key sign.PROVE s msg fresh
              let v := index_mut_back b5
              let r2 ←
                sign.Pool.called { self with state := v } g val c bound1 scored
                  val1
              let made ←
                match r2 with
                | core.result.Result.Ok _ =>
                  do
                  let v1 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) seed
                  let s1 := alloc.vec.Vec.deref v1
                  sign.Pool.open_leaf { self with state := v } g key val 
                    val1.k c bound1 scored s1
                | core.result.Result.Err why => ok (core.result.Result.Err why)
              let self1 ← sign.Pool.wipe { self with state := v } g val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch made
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let (d, _) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice sign.Drawn) 
                    c.drawn val1.k
                let (v1, _) ←
                  core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                    Std.I64 256#usize)) d.y
                let y ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 256#usize
                    (zeroize.Zeroize.Blanket
                    I64.Insts.ZeroizeDefaultIsZeroes))) v1
                let c_tilde ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array Std.U8 64#usize)) scored.c_tilde val1.k
                let (_, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice sign.Block)
                    self1.state val
                let v2 :=
                  index_mut_back1 (sign.Block.Proved
                    {
                      y,
                      content := bound1.content,
                      attempt := val1.k,
                      c_tilde,
                      scores := val1.scores,
                      seeds := val1.seeds
                    })
                ok (core.result.Result.Ok val2, { self1 with state := v2 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort)
                    residual
                ok (r3, self1)
            | sign.Block.Proved _ =>
              let v := index_mut_back b5
              ok (core.result.Result.Err sign.Abort.Coordinator,
                { self with state := v })
            | sign.Block.Tossed _ =>
              let v := index_mut_back b5
              ok (core.result.Result.Err sign.Abort.Coordinator,
                { self with state := v })
            | sign.Block.Spent =>
              let v := index_mut_back b5
              ok (core.result.Result.Err sign.Abort.Coordinator,
                { self with state := v })
          else ok (core.result.Result.Err sign.Abort.Coordinator, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
      ok (r1, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::prove_closed]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.prove_closed
  (self : sign.Signer) (msg : Slice Std.U8) (fresh : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | some p =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self.key
    let b ← form.Form.tossed kp.form
    if b
    then ok (core.result.Result.Err sign.Abort.Key, self)
    else
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let (r, p1) ← sign.Pool.prove p g self.key msg fresh
      ok (r, { self with pool := (some p1) })

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::prove]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.prove
  (self : sign.Signer) (msg : Slice Std.U8) (fresh : Array Std.U8 32#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  let s ← lift (Array.to_slice fresh)
  let (r, self1) ← sign.Signer.prove_closed self msg s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    ct.open_slice core.marker.CopyU8 s1
    ok (core.result.Result.Ok val, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
    ok (r1, self1)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::holds]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.holds
  (self : sign.Pool) (g : keys.Group) (b : Std.Usize) (called : sign.Called)
  (l : Std.Usize) (link : Array glaze_proof.field.Fp 4#usize)
  (reply : Slice Std.U8) :
  Result Bool
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let i ← blocks.depth gp1.row.core.per_block
  let cut ← gp.follows.numbers.layout.block.digest * i
  let i1 ← late.path_bytes g
  let start ← cut + i1
  let i2 := Slice.len reply
  if i2 < start
  then ok false
  else
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.ready.set l
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) called.scores l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) self.ready.ties l
    let «public» ←
      sign.statement g self.ready b called.attempt
        {
          party := i3,
          content := called.content,
          c_tilde := called.c_tilde,
          score := f,
          link,
          tie := a
        }
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply 
        { start }
    let o ← relation.verify «public» s
    match o with
    | none => ok false
    | some opened =>
      let b1 ← late.serves g
      if b1
      then
        let i4 ← wire.seed_bytes g
        let i5 ← l + 1#usize
        let «end» ← i4 * i5
        let i6 ← «end» - gp.follows.numbers.layout.block.digest
        let root ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) called.seeds { start := i6, «end» }
        let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
            { start }
        let masked ← relation.sent_radius gp2.follows.numbers.layout s1
        let s2 ← lift (Array.to_slice «public».context)
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
            { start := cut, «end» := start }
        let b2 ← late.bound g s2 called.attempt masked s3 root
        if b2
        then
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
              { «end» := cut }
          let path ← blocks.shorts gp.follows.numbers.layout.block.digest s4
          let s5 ← lift (Array.to_slice «public».context)
          let s6 := alloc.vec.Vec.deref path
          let root1 ←
            blocks.climb gp.follows.numbers.layout.block.digest s5 opened.leaf
              called.attempt s6
          let s7 ← lift (Array.to_slice «public».context)
          let node ←
            blocks.node gp.follows.numbers.layout.block.digest s7 opened.block
              root1
          let s8 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) node
              { «end» := gp.follows.numbers.layout.block.digest }
          let v ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) self.ready.nodes l
          let i7 ← gp.follows.numbers.layout.block.digest * b
          let i8 ← b + 1#usize
          let i9 ← gp.follows.numbers.layout.block.digest * i8
          let s9 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) v { start := i7, «end» := i9 }
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s8 s9
        else ok false
      else
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := cut }
        let path ← blocks.shorts gp.follows.numbers.layout.block.digest s1
        let s2 ← lift (Array.to_slice «public».context)
        let s3 := alloc.vec.Vec.deref path
        let root ←
          blocks.climb gp.follows.numbers.layout.block.digest s2 opened.leaf
            called.attempt s3
        let s4 ← lift (Array.to_slice «public».context)
        let node ←
          blocks.node gp.follows.numbers.layout.block.digest s4 opened.block
            root
        let s5 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) node
            { «end» := gp.follows.numbers.layout.block.digest }
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.ready.nodes l
        let i4 ← gp.follows.numbers.layout.block.digest * b
        let i5 ← b + 1#usize
        let i6 ← gp.follows.numbers.layout.block.digest * i5
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v { start := i4, «end» := i6 }
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s5 s6

/-- [glaze_joined::sign::read_links]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.read_links_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (Option (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let i1 ← i * wire.LINK
    let i2 ← i + 1#usize
    let i3 ← i2 * wire.LINK
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let o1 ← wire.get_fps s 4#usize
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 0#usize
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 1#usize
      let f2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 2#usize
      let f3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) val 3#usize
      let out1 ←
        alloc.vec.Vec.push out (Array.make 4#usize [ f, f1, f2, f3 ] : Array
          glaze_proof.field.Fp 4#usize)
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) residual
      ok (done o2)

/-- [glaze_joined::sign::read_links]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.read_links_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (Option (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)))
  := do
  loop
    (fun (iter1, out1) => sign.read_links_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_joined::sign::read_links]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.read_links
  (b : Slice Std.U8) (t : Std.Usize) :
  Result (Option (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)))
  := do
  let out := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) t
  sign.read_links_loop { start := 0#usize, «end» := t } b out

/-- [glaze_joined::sign::spans]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.spans_loop.body
  (msg : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × Std.Usize) (Option (alloc.vec.Vec (Std.Usize ×
    Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := Slice.len msg
    if «at» = i
    then ok (done (some out))
    else ok (done none)
  | some _ =>
    let i := Slice.len msg
    let i1 ← «at» + 2#usize
    if i < i1
    then ok (done none)
    else
      let i2 ← «at» + 2#usize
      let i3 ← Slice.index_usize msg «at»
      let i4 ← «at» + 1#usize
      let i5 ← Slice.index_usize msg i4
      let i6 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i3, i5 ]))
      let i7 ← lift (UScalar.cast .Usize i6)
      let «end» ← i2 + i7
      let i8 ← «at» + 2#usize
      let out1 ← alloc.vec.Vec.push out (i8, «end»)
      ok (cont (iter1, out1, «end»))

/-- [glaze_joined::sign::spans]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.spans_loop
  (iter : core.ops.range.Range Std.Usize) (msg : Slice Std.U8)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, out1, at1) => sign.spans_loop.body msg iter1 out1 at1)
    (iter, out, «at»)

/-- [glaze_joined::sign::spans]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.spans
  (msg : Slice Std.U8) («from» : Std.Usize) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) count
  sign.spans_loop { start := 0#usize, «end» := count } msg out «from»

/-- [glaze_joined::sign::add_mask]: loop body 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.add_mask_loop0_loop0.body
  (b : Array Std.U8 10#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Std.U64) (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Array.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 8#usize * i
    let i4 ← i2 <<< i3
    let low1 ← lift (low ||| i4)
    let i5 ← 5#usize + i
    let i6 ← Array.index_usize b i5
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← 8#usize * i
    let i9 ← i7 <<< i8
    let high1 ← lift (high ||| i9)
    ok (cont (iter1, low1, high1))

/-- [glaze_joined::sign::add_mask]: loop 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.add_mask_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 10#usize)
  (low : Std.U64) (high : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, low1, high1) => sign.add_mask_loop0_loop0.body b iter1 low1
      high1)
    (iter, low, high)

/-- [glaze_joined::sign::add_mask]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.add_mask_loop0.body
  (up : Bool) (top : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (masks : Slice Std.I64) (d : glaze.draw.Draw) (b : Array Std.U8 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    glaze.draw.Draw × (Array Std.U8 10#usize)) ((Slice Std.I64) × (Array Std.U8
    10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, b))
  | some x =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (d1, s1) ← glaze.draw.Draw.fill d s
    let b1 := to_slice_mut_back s1
    let (low, high) ←
      sign.add_mask_loop0_loop0 { start := 0#usize, «end» := 5#usize } b1 0#u64
        0#u64
    let i ← wire.prime.reduce high
    let i1 ← wire.prime.mul i top
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← wire.prime.reduce low
    let i4 ← lift (UScalar.hcast .I64 i3)
    let m ← i2 + i4
    let m1 ← if up
             then ok m
             else -. m
    let i5 ← Slice.index_usize masks x
    let i6 ← i5 + m1
    let s2 ← Slice.update masks x i6
    ok (cont (iter1, s2, d1, b1))

/-- [glaze_joined::sign::add_mask]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.add_mask_loop0
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.I64) (up : Bool)
  (d : glaze.draw.Draw) (b : Array Std.U8 10#usize) (top : Std.U32) :
  Result ((Slice Std.I64) × (Array Std.U8 10#usize))
  := do
  loop
    (fun (iter1, masks1, d1, b1) => sign.add_mask_loop0.body up top iter1
      masks1 d1 b1)
    (iter, masks, d, b)

/-- [glaze_joined::sign::add_mask]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.add_mask
  (masks : Slice Std.I64) (pair : Array Std.U8 32#usize)
  (label : Array Std.U8 64#usize) (up : Bool) :
  Result (Slice Std.I64)
  := do
  let s ← lift (Array.to_slice pair)
  let s1 ← lift (Array.to_slice label)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/mask") s2
  let b := Array.repeat 10#usize 0#u8
  let i ← 1#u64 <<< 40#i32
  let top ← wire.prime.reduce i
  let i1 := Slice.len masks
  let (masks1, b1) ←
    sign.add_mask_loop0 { start := 0#usize, «end» := i1 } masks up d b top
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok masks1

/-- [glaze_joined::sign::respond]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.respond_loop0.body
  (key : keys.Key) (label : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64))) (zeroize.Zeroizing (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kp.set i
    let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    if other != kp1.id
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) masks
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) kp2.pairs other
      let kp3 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let s1 ← sign.add_mask s a label (other > kp3.id)
      let v1 := deref_mut_back1 s1
      let masks1 := deref_mut_back v1
      ok (cont (iter1, masks1))
    else ok (cont (iter1, masks))

/-- [glaze_joined::sign::respond]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.respond_loop0
  (iter : core.ops.range.Range Std.Usize) (key : keys.Key)
  (label : Array Std.U8 64#usize)
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, masks1) => sign.respond_loop0.body key label iter1 masks1)
    (iter, masks)

/-- [glaze_joined::sign::respond]: loop body 2:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.respond_loop1_loop0.body
  (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (j : Std.Usize) (cs : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some i =>
    let i1 ← Array.index_usize cs i
    let i2 ← wire.prime.reduce_signed i1
    let i3 ← wire.prime.mul i2 inverse
    let share ← lift (UScalar.hcast .I64 i3)
    let a ← Slice.index_usize y j
    let i4 ← Array.index_usize a i
    let i5 ← i4 + share
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) masks
    let i6 ← j * glaze.ring.N
    let i7 ← i6 + i
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i7
    let i9 ← i5 + i8
    let i10 ← wire.prime.reduce_signed i9
    let vals1 ← alloc.vec.Vec.push vals i10
    ok (cont (iter1, vals1))

/-- [glaze_joined::sign::respond]: loop 2:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.respond_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (vals : alloc.vec.Vec Std.U32) (j : Std.Usize) (cs : Array Std.I64 256#usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, vals1) => sign.respond_loop1_loop0.body y masks inverse j cs
      iter1 vals1)
    (iter, vals)

/-- [glaze_joined::sign::respond]: loop body 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.respond_loop1.body
  (key : keys.Key) (c : Array Std.I64 256#usize)
  (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (vals : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vals)
  | some j =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) kp.share j
    let cs ← glaze.ring.mul_sparse c a
    let vals1 ←
      sign.respond_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N } y
        masks inverse vals j cs
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) cs
    ok (cont (iter1, vals1))

/-- [glaze_joined::sign::respond]: loop 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.respond_loop1
  (iter : core.ops.range.Range Std.Usize) (key : keys.Key)
  (c : Array Std.I64 256#usize) (y : Slice (Array Std.I64 256#usize))
  (masks : zeroize.Zeroizing (alloc.vec.Vec Std.I64)) (inverse : Std.U32)
  (vals : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, vals1) => sign.respond_loop1.body key c y masks inverse iter1
      vals1)
    (iter, vals)

/-- [glaze_joined::sign::respond]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.respond
  (g : keys.Group) (key : keys.Key) (label : Array Std.U8 64#usize)
  (c : Array Std.I64 256#usize) (y : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
  let l ← glaze.params.Format.l gp.row.core.format
  let i ← l * glaze.ring.N
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let masks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let i1 := alloc.vec.Vec.len kp.set
  let masks1 ←
    sign.respond_loop0 { start := 0#usize, «end» := i1 } key label masks
  let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let inverse ← wire.prime.inverse kp1.scale
  let i2 ← l * glaze.ring.N
  let vals := alloc.vec.Vec.with_capacity Std.U32 i2
  let vals1 ←
    sign.respond_loop1 { start := 0#usize, «end» := l } key c y masks1 inverse
      vals
  let i3 ← wire.response_bytes g
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let s := alloc.vec.Vec.deref vals1
  wire.pack_bits s wire.RESPONSE_BITS out

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]: loop body 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.answer_loop0_loop0.body
  (links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let (f, index_mut_back) ← Array.index_mut_usize sum j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) links l
    let f1 ← Array.index_usize a j
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f1
    let a1 := index_mut_back f2
    ok (cont (iter1, a1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]: loop 1:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.answer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (sum : Array glaze_proof.field.Fp 4#usize) (l : Std.Usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, sum1) => sign.Pool.answer_loop0_loop0.body links l iter1 sum1)
    (iter, sum)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]: loop body 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.answer_loop0.body
  (links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let sum1 ←
      sign.Pool.answer_loop0_loop0 { start := 0#usize, «end» := 4#usize } links
        sum l
    ok (cont (iter1, sum1))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]: loop 0:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.answer_loop0
  (iter : core.ops.range.Range Std.Usize)
  (links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (sum : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, sum1) => sign.Pool.answer_loop0.body links iter1 sum1)
    (iter, sum)

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]: loop body 2:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.sign.Pool.answer_loop1.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 65#usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v3 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v4 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a5 : Array glaze_proof.field.Fp 4#usize) (a6 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v11 : alloc.vec.Vec Std.U8)
  (i3 : Std.Usize) (v12 : alloc.vec.Vec sign.Block) (g : keys.Group)
  (key : keys.Key) (msg : Slice Std.U8) (b : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (a7 : Array Std.U8 64#usize) (i4 : Std.Usize) (a8 : Array Std.U8 64#usize)
  (v13 : alloc.vec.Vec glaze_proof.field.Fp) (v14 : alloc.vec.Vec Std.U8)
  («end» : Std.Usize)
  (links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (places : alloc.vec.Vec Std.Usize)
  (replies : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    (alloc.vec.Vec Std.U8) sign.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i5 ← lift (UScalar.cast .U16 i4)
    let number ← lift (core.num.U16.to_le_bytes i5)
    let s := alloc.vec.Vec.deref v13
    let scores ← wire.put_fps s
    let s1 ← lift (Array.to_slice a7)
    let s2 ← lift (Array.to_slice number)
    let s3 := alloc.vec.Vec.deref scores
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := wire.HEAD, «end» }
    let s5 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, s4 ]))
    let label ← wire.digest (Rust.toStr "glaze-joined/label") s5
    let i6 ← wire.hash_bytes g
    let s6 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a8
        { «end» := i6 }
    let c ← wire.challenge g s6
    let v15 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        z
    let s7 := alloc.vec.Vec.deref v15
    let v16 ← sign.respond g key label c s7
    ok (done (core.result.Result.Ok v16))
  | some i5 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i5
    let a9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) links l
    let (i6, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) replies i5
    let (_, i7) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) replies i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) msg { start := i6, «end» := i7 }
    let b1 ←
      sign.Pool.holds
        {
          ready :=
            {
              sid := a,
              last := a1,
              toss := a2,
              set := v,
              party := i,
              group := a3,
              «name» := a4,
              blocks := i1,
              per_block := i2,
              e := v1,
              mu := v2,
              own_links := v3,
              links := v4,
              nodes := v5,
              ties := v6,
              seeds := v7,
              caps := v8,
              leaves := v9,
              nu := a5,
              early := a6,
              roots := v10,
              halves := v11
            },
          place := i3,
          state := v12
        } g b
        {
          y := z,
          content := a7,
          attempt := i4,
          c_tilde := a8,
          scores := v13,
          seeds := v14
        } l a9 s
    if b1
    then ok (cont iter1)
    else ok (done (core.result.Result.Err sign.Abort.Proof))

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]: loop 2:
    Source: 'glaze/joined/src/sign.rs' -/
@[rust_loop]
def _root_.glaze_joined.sign.Pool.answer_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize) (a3 : Array Std.U8 64#usize)
  (a4 : Array Std.U8 65#usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v1 : alloc.vec.Vec glaze_proof.field.Fp)
  (v2 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v3 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v4 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (v7 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v9 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a5 : Array glaze_proof.field.Fp 4#usize) (a6 : Array Std.U8 64#usize)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v11 : alloc.vec.Vec Std.U8)
  (i3 : Std.Usize) (v12 : alloc.vec.Vec sign.Block) (g : keys.Group)
  (key : keys.Key) (msg : Slice Std.U8) (b : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (a7 : Array Std.U8 64#usize) (i4 : Std.Usize) (a8 : Array Std.U8 64#usize)
  (v13 : alloc.vec.Vec glaze_proof.field.Fp) (v14 : alloc.vec.Vec Std.U8)
  («end» : Std.Usize)
  (links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (places : alloc.vec.Vec Std.Usize)
  (replies : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) sign.Abort)
  := do
  loop
    (fun iter1 => sign.Pool.answer_loop1.body a a1 a2 v i a3 a4 i1 i2 v1 v2 v3
      v4 v5 v6 v7 v8 v9 a5 a6 v10 v11 i3 v12 g key msg b z a7 i4 a8 v13 v14
      «end» links places replies iter1)
    iter

/-- [glaze_joined::sign::{glaze_joined::sign::Pool}::answer]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Pool.answer
  (self : sign.Pool) (g : keys.Group) (key : keys.Key) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Pool)
  := do
  let r ← sign.Pool.block self msg
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block)
        self.state val
    let b1 : Bool ←
      match b with
      | sign.Block.Fresh => ok false
      | sign.Block.Committed _ => ok false
      | sign.Block.Bound _ _ => ok false
      | sign.Block.Scored _ _ _ => ok false
      | sign.Block.Proved _ => ok true
      | sign.Block.Tossed _ => ok false
      | sign.Block.Spent => ok false
    if b1
    then
      let (b2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          sign.Block) self.state val
      let (b3, b4) := core.mem.replace b2 sign.Block.Spent
      match b3 with
      | sign.Block.Fresh =>
        let v := index_mut_back b4
        ok (core.result.Result.Err sign.Abort.Coordinator,
          { self with state := v })
      | sign.Block.Committed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err sign.Abort.Coordinator,
          { self with state := v })
      | sign.Block.Bound _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err sign.Abort.Coordinator,
          { self with state := v })
      | sign.Block.Scored _ _ _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err sign.Abort.Coordinator,
          { self with state := v })
      | sign.Block.Proved called =>
        let t := alloc.vec.Vec.len self.ready.set
        let i ← t * wire.LINK
        let «end» ← wire.HEAD + i
        let i1 := Slice.len msg
        if i1 < «end»
        then
          let v := index_mut_back b4
          ok (core.result.Result.Err sign.Abort.Malformed,
            { self with state := v })
        else
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) msg
              { start := wire.HEAD, «end» }
          let o ← sign.read_links s t
          let r1 ← core.option.Option.ok_or o sign.Abort.Malformed
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
            let places ← blocks.verified self.place t gp.row.core.t
            let i2 := alloc.vec.Vec.len places
            let o1 ← sign.spans msg «end» i2
            let r2 ← core.option.Option.ok_or o1 sign.Abort.Malformed
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref g
              let i3 ← val * gp1.row.core.per_block
              let i4 ← i3 + called.attempt
              let quartet ← i4 / 4#usize
              let a ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array glaze_proof.field.Fp 4#usize)) val1 self.place
              let a1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Array glaze_proof.field.Fp 4#usize)) self.ready.own_links
                  quartet
              let b5 ←
                core.array.equality.PartialEqArray.ne
                  glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a a1
              if b5
              then
                let v := index_mut_back b4
                ok (core.result.Result.Err sign.Abort.Coordinator,
                  { self with state := v })
              else
                let sum := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
                let v := index_mut_back b4
                let sum1 ←
                  sign.Pool.answer_loop0 { start := 0#usize, «end» := t } val1
                    sum
                let a2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array glaze_proof.field.Fp 4#usize)) self.ready.links
                    quartet
                let b6 ←
                  core.array.equality.PartialEqArray.ne
                    glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp sum1 a2
                if b6
                then
                  ok (core.result.Result.Err sign.Abort.Nobody,
                    { self with state := v })
                else
                  let i5 := alloc.vec.Vec.len places
                  let r3 ←
                    sign.Pool.answer_loop1 { start := 0#usize, «end» := i5 }
                      self.ready.sid self.ready.last self.ready.toss
                      self.ready.set self.ready.party self.ready.group
                      self.ready.name self.ready.blocks self.ready.per_block
                      self.ready.e self.ready.mu self.ready.own_links
                      self.ready.links self.ready.nodes self.ready.ties
                      self.ready.seeds self.ready.caps self.ready.leaves
                      self.ready.nu self.ready.early self.ready.roots
                      self.ready.halves self.place v g key msg val called.y
                      called.content called.attempt called.c_tilde
                      called.scores called.seeds «end» val1 places val2
                  ok (r3, { self with state := v })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort)
                  residual
              let v := index_mut_back b4
              ok (r3, { self with state := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort)
                residual
            let v := index_mut_back b4
            ok (r2, { self with state := v })
      | sign.Block.Tossed _ =>
        let v := index_mut_back b4
        ok (core.result.Result.Err sign.Abort.Coordinator,
          { self with state := v })
      | sign.Block.Spent =>
        let v := index_mut_back b4
        ok (core.result.Result.Err sign.Abort.Coordinator,
          { self with state := v })
    else ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame sign.Abort) residual
    ok (r1, self)

/-- [glaze_joined::sign::{glaze_joined::sign::Signer}::answer]:
    Source: 'glaze/joined/src/sign.rs' -/
def _root_.glaze_joined.sign.Signer.answer
  (self : sign.Signer) (msg : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) sign.Abort) × sign.Signer)
  := do
  match self.pool with
  | none => ok (core.result.Result.Err sign.Abort.Coordinator, self)
  | some p =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref self.key
    let b ← form.Form.tossed kp.form
    if b
    then
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let (r, p1) ← sign.tossed.answer p g self.key msg
      ok (r, { self with pool := (some p1) })
    else
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let (r, p1) ← sign.Pool.answer p g self.key msg
      ok (r, { self with pool := (some p1) })

end glaze_joined
