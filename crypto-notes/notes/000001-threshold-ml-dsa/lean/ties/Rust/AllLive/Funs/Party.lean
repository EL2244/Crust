-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Accept
import Rust.AllLive.Funs.CoreSrcSliceCmp
import Rust.AllLive.Funs.Group
import Rust.AllLive.Funs.Pack
import Rust.AllLive.Funs.Padded
import Rust.AllLive.Funs.Params
import Rust.AllLive.Funs.Piece
import Rust.AllLive.Funs.Steer
import Rust.AllLive.Funs.Wipe
import Rust.AllLive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::party::STACK]
    Source: 'all-live/src/party.rs' -/
@[global_simps, irreducible]
def _root_.all_live.party.STACK : Result Std.Usize := 1#usize <<< 18#i32

/-- [all_live::party::{impl core::clone::Clone for all_live::party::Owner}::clone]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Owner.Insts.CoreCloneClone.clone
  (self : party.Owner) : Result party.Owner := do
  ok self

/-- Trait implementation: [all_live::party::{impl core::clone::Clone for all_live::party::Owner}]
    Source: 'all-live/src/party.rs' -/
@[reducible]
def _root_.all_live.party.Owner.Insts.CoreCloneClone : core.clone.Clone party.Owner := {
  clone := party.Owner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [all_live::party::{impl core::marker::Copy for all_live::party::Owner}]
    Source: 'all-live/src/party.rs' -/
@[reducible]
def _root_.all_live.party.Owner.Insts.CoreMarkerCopy : core.marker.Copy party.Owner := {
  cloneInst := party.Owner.Insts.CoreCloneClone
}

/-- [all_live::party::hashes]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.hashes_loop.body
  (picks : Slice (Option steer.Pick)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ← Slice.index_usize picks k
    match o1 with
    | none => ok (cont (iter1, out))
    | some p =>
      let i ← 1#usize + params.HASH
      let «at» ← i * k
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          out «at»
      let out1 := index_mut_back 1#u8
      let i1 ← «at» + 1#usize
      let i2 ← «at» + 1#usize
      let i3 ← i2 + params.HASH
      let (s, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) out1 { start := i1, «end» := i3 }
      let s1 ← lift (Array.to_slice p.hash)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let out2 := index_mut_back1 s2
      ok (cont (iter1, out2))

/-- [all_live::party::hashes]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.hashes_loop
  (iter : core.ops.range.Range Std.Usize) (picks : Slice (Option steer.Pick))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.hashes_loop.body picks iter1 out1)
    (iter, out)

/-- [all_live::party::hashes]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.hashes
  (picks : Slice (Option steer.Pick)) : Result (alloc.vec.Vec Std.U8) := do
  let i ← 1#usize + params.HASH
  let i1 := Slice.len picks
  let i2 ← i * i1
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let i3 := Slice.len picks
  party.hashes_loop { start := 0#usize, «end» := i3 } picks out

/-- [all_live::party::value]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.value
  (v : Slice (Array Std.I32 256#usize)) (p : Std.Usize) : Result Std.I32 := do
  let i ← p / 256#usize
  let i1 ← p % 256#usize
  let a ← Slice.index_usize v i
  Array.index_usize a i1

/-- [all_live::party::HIGH]
    Source: 'all-live/src/party.rs' -/
@[global_simps, irreducible]
def _root_.all_live.party.HIGH : Result Std.U64 := do
  let i ← 1#u64 <<< 40#i32
  let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  i % i1

/-- [all_live::party::half]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.half (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize b «at»
  let i1 ← lift (core.convert.num.FromU64U8.from i)
  let i2 ← «at» + 1#usize
  let i3 ← Slice.index_usize b i2
  let i4 ← lift (core.convert.num.FromU64U8.from i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i1 ||| i5)
  let i7 ← «at» + 2#usize
  let i8 ← Slice.index_usize b i7
  let i9 ← lift (core.convert.num.FromU64U8.from i8)
  let i10 ← i9 <<< 16#i32
  let low ← lift (i6 ||| i10)
  let i11 ← «at» + 3#usize
  let i12 ← Slice.index_usize b i11
  let i13 ← lift (core.convert.num.FromU64U8.from i12)
  let i14 ← i13 <<< 24#i32
  let i15 ← lift (low ||| i14)
  let i16 ← «at» + 4#usize
  let i17 ← Slice.index_usize b i16
  let i18 ← lift (core.convert.num.FromU64U8.from i17)
  let i19 ← i18 <<< 32#i32
  ok (i15 ||| i19)

/-- [all_live::party::add_mask]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.add_mask_loop.body
  (bytes : Slice Std.U8) (up : Bool) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some p =>
    let i ← 10#usize * p
    let i1 ← i + 5#usize
    let i2 ← party.half bytes i1
    let i3 ← mldsa.ring.reduce i2
    let high ← lift (core.convert.num.FromU64U32.from i3)
    let i4 ← 10#usize * p
    let i5 ← party.half bytes i4
    let i6 ← party.HIGH
    let i7 ← lift (core.num.U64.wrapping_mul high i6)
    let i8 ← lift (core.num.U64.wrapping_add i5 i7)
    let m ← mldsa.ring.reduce i8
    let i9 ← p / 256#usize
    let i10 ← p % 256#usize
    let a ← Slice.index_usize z i9
    let x ← Array.index_usize a i10
    let i11 ← if up
              then mldsa.ring.add x m
              else mldsa.ring.sub x m
    let i12 ← p / 256#usize
    let i13 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize z i12
    let a2 ← Array.update a1 i13 i11
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [all_live::party::add_mask]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.add_mask_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (up : Bool)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => party.add_mask_loop.body bytes up iter1 z1)
    (iter, z)

/-- [all_live::party::add_mask]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.add_mask
  (bytes : Slice Std.U8) (up : Bool) (z : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len z
  let i1 ← 256#usize * i
  party.add_mask_loop { start := 0#usize, «end» := i1 } bytes up z

/-- [all_live::party::accepted]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.accepted_loop.body
  (bits : Slice Std.U8) (list : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i ← Slice.index_usize list m
    let i1 ← Slice.index_usize bits i
    ok (cont (iter1, all && (i1 = 1#u8)))

/-- [all_live::party::accepted]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.accepted_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (list : Slice Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => party.accepted_loop.body bits list iter1 all1)
    (iter, all)

/-- [all_live::party::accepted]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.accepted
  (bits : Slice Std.U8) (list : Slice Std.Usize) : Result Bool := do
  let i := Slice.len list
  party.accepted_loop { start := 0#usize, «end» := i } bits list true

/-- [all_live::party::wanted]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.wanted_loop.body
  (request : Slice Std.U8) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (fine : Bool) (least : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool × Std.Usize) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some m =>
    let i ← 2#usize * m
    let i1 ← Slice.index_usize request i
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let i3 ← 2#usize * m
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize request i4
    let i6 ← lift (core.convert.num.FromUsizeU8.from i5)
    let i7 ← 256#usize * i6
    let k ← i2 + i7
    let b ← if least <= k
            then ok (k < count)
            else ok false
    let least1 ← k + 1#usize
    let out1 ← alloc.vec.Vec.push out k
    ok (cont (iter1, out1, fine && b, least1))

/-- [all_live::party::wanted]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.wanted_loop
  (iter : core.ops.range.Range Std.Usize) (request : Slice Std.U8)
  (count : Std.Usize) (out : alloc.vec.Vec Std.Usize) (fine : Bool)
  (least : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1, least1) => party.wanted_loop.body request count
      iter1 out1 fine1 least1)
    (iter, out, fine, least)

/-- [all_live::party::wanted]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.wanted
  (request : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let b ← core.slice.Slice.is_empty request
  if b
  then ok none
  else
    let i := Slice.len request
    let i1 ← 2#usize * params.ANSWERS
    if i > i1
    then ok none
    else
      let i2 := Slice.len request
      let i3 ← i2 % 2#usize
      if i3 = 1#usize
      then ok none
      else
        let i4 := Slice.len request
        let i5 ← i4 / 2#usize
        let (out, fine) ←
          party.wanted_loop { start := 0#usize, «end» := i5 } request count
            (alloc.vec.Vec.new Std.Usize) true 0#usize
        if fine
        then ok (some out)
        else ok none

/-- [all_live::party::{all_live::party::Signer}::load_body]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.load_body
  (seed : Array Std.U8 64#usize) (i : Std.U16) (record : Slice Std.U8)
  (parcel : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  let r ← group.Group.read record
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if i = 0#u16
    then ok (core.result.Result.Err Abort.Refused)
    else
      if i > val.row.n
      then ok (core.result.Result.Err Abort.Refused)
      else
        let i1 ← params.Row.share_len val.row
        let i2 ← ext.KEM
        let «end» ← i2 + i1
        let i3 := Slice.len parcel
        let i4 ← «end» + 32#usize
        if i3 != i4
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i5 ← i - 1#u16
          let i6 ← lift (core.convert.num.FromUsizeU16.from i5)
          let «at» ← 32#usize * i6
          let i7 ← «at» + 32#usize
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) val.digests { start := «at», «end» := i7 }
          let a ← hash.parcel_digest parcel
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
          let b ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
          if b
          then ok (core.result.Result.Err Abort.Coordinator)
          else
            let i8 ← ext.KEM
            let s2 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel
                { «end» := i8 }
            let shared ← ext.decaps seed s2
            let i9 ← group.HEAD
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) record
                { «end» := i9 }
            let i10 ← ext.KEM
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parcel
                { start := i10, «end» }
            let a1 ← hash.parcel_tag shared i s3 s4
            let s5 ← lift (Array.to_slice a1)
            let s6 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parcel
                { start := «end» }
            let b1 ← wipe.same s5 s6
            if b1
            then
              let i11 ← params.Row.share_len val.row
              let share ← hash.parcel_pad shared i11
              let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut share)
              let i12 ← ext.KEM
              let s8 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) parcel
                  { start := i12, «end» }
              let s9 ← wipe.xor s7 s8
              let v := deref_mut_back s9
              let s10 := alloc.vec.Vec.deref v
              let piece1 ← piece.take s10
              let b2 ← piece.passes val.row piece1
              if b2
              then
                let i13 ← params.PIECE
                let s11 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v
                    { start := i13 }
                let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s11
                let keys ←
                  wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    v1
                ok (core.result.Result.Ok
                  { g := val, i, piece := piece1, keys })
              else ok (core.result.Result.Err Abort.Nobody)
            else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Signer (core.convert.FromSame Abort) residual

/-- [all_live::party::{all_live::party::Signer}::load]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.load
  (seed : Array Std.U8 64#usize) (i : Std.U16) (record : Slice Std.U8)
  (parcel : Slice Std.U8) :
  Result (core.result.Result party.Signer Abort)
  := do
  party.Signer.load_body seed i record parcel

/-- [all_live::party::{all_live::party::Signer}::group]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.group (self : party.Signer) : Result group.Group := do
  ok self.g

/-- [all_live::party::{all_live::party::Signer}::key]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.key
  (self : party.Signer) (j : Std.U16) : Result (Slice Std.U8) := do
  let v := self.keys
  let i ← j - 1#u16
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← 32#usize * i1
  let i3 ← lift (core.convert.num.FromUsizeU16.from j)
  let i4 ← 32#usize * i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i2, «end» := i4 }

/-- [all_live::party::{all_live::party::Signer}::owns]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.owns
  (self : party.Signer) (o : party.Owner) :
  Result (core.result.Result Unit Abort)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) o.gid ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.g.gid ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then
    if o.i = self.i
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [all_live::party::{all_live::party::Signer}::commit_body]: loop body 1:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.commit_body_loop0_loop0.body
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w l
    let a1 ← padded.high i a
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [all_live::party::{all_live::party::Signer}::commit_body]: loop 1:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.commit_body_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (w : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, w1) => party.Signer.commit_body_loop0_loop0.body i iter1 w1)
    (iter, w)

/-- [all_live::party::{all_live::party::Signer}::commit_body]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.commit_body_loop0.body
  (i : Std.U16) (a : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey)
  (s : gauss.Shape) (p : params.Pieces) (i1 : Std.U16) (i2 : Std.U16)
  (a1 : Array Std.I32 5#usize) (i3 : Std.I32) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U32) (i7 : Std.U64) (i8 : Std.Usize) (i9 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (a2 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (seed : wipe.Wiped (Array Std.U8 48#usize))
  (cells : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (nonces : alloc.vec.Vec (wipe.Wiped piece.Pair)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.U8 48#usize)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
    × (alloc.vec.Vec (wipe.Wiped piece.Pair)) × Bool) ((wipe.Wiped (Array
    Std.U8 48#usize)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
    × (alloc.vec.Vec (wipe.Wiped piece.Pair)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seed, cells, nonces, good))
  | some k =>
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed ()
    let i10 ← lift (UScalar.cast .U16 k)
    let i11 ←
      params.Row.padded_len
        {
          kind := p,
          t := i1,
          n := i2,
          weights := a1,
          dense := i3,
          variance := i4,
          bound := i5,
          bits := i6,
          hidden := i7,
          attempts := i8,
          cells := i9,
          table := v
        }
    let pad ← hash.commit_pad a i s1 i10 i11
    let s2 := alloc.vec.Vec.deref pad
    let v1 ← pack.take s2 i6 params.K
    let pad_cells ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v1
    let i12 ← params.K * k
    let i13 ← k + 1#usize
    let i14 ← params.K * i13
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 256#usize)) cells { start := i12, «end» := i14 }
    let s4 := alloc.vec.Vec.deref pad_cells
    let s5 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 256#usize
        core.marker.CopyU32) s3 s4
    let y ← piece.zero
    let i15 ← lift (UScalar.cast .U16 k)
    let i16 ← gauss.Shape.blocks s
    let blocks ← hash.nonce a2 i15 i16
    let s6 := alloc.vec.Vec.deref blocks
    let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut y.one)
    let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut y.two)
    let (b, s9, s10) ← gauss.Shape.sample s s6 s7 s8
    let v2 := deref_mut_back s9
    let v3 := deref_mut_back1 s10
    let w ← piece.image pk.a { one := v2, two := v3 }
    let v4 := index_mut_back s5
    let w1 ←
      party.Signer.commit_body_loop0_loop0
        { start := 0#usize, «end» := params.K } i6 w
    let s11 := alloc.vec.Vec.deref w1
    let i17 ← params.K * k
    let i18 ← k + 1#usize
    let i19 ← params.K * i18
    let (s12, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 256#usize)) v4 { start := i17, «end» := i19 }
    let s13 ← padded.add s11 i6 s12
    let nonces1 ←
      alloc.vec.Vec.push nonces ({ one := v2, two := v3 } : piece.Pair)
    let v5 := index_mut_back1 s13
    ok (cont (iter1, seed, v5, nonces1, good && b))

/-- [all_live::party::{all_live::party::Signer}::commit_body]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.commit_body_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (a : Array Std.U8 64#usize) (pk : mldsa.verify.PublicKey) (s : gauss.Shape)
  (p : params.Pieces) (i1 : Std.U16) (i2 : Std.U16)
  (a1 : Array Std.I32 5#usize) (i3 : Std.I32) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U32) (i7 : Std.U64) (i8 : Std.Usize) (i9 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (a2 : Array Std.U8 64#usize)
  (seed : wipe.Wiped (Array Std.U8 48#usize))
  (cells : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  (nonces : alloc.vec.Vec (wipe.Wiped piece.Pair)) (good : Bool) :
  Result ((wipe.Wiped (Array Std.U8 48#usize)) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))) × (alloc.vec.Vec (wipe.Wiped piece.Pair)) ×
    Bool)
  := do
  loop
    (fun (iter1, seed1, cells1, nonces1, good1) =>
      party.Signer.commit_body_loop0.body i a pk s p i1 i2 a1 i3 i4 i5 i6 i7 i8
      i9 v a2 iter1 seed1 cells1 nonces1 good1)
    (iter, seed, cells, nonces, good)

/-- [all_live::party::{all_live::party::Signer}::commit_body]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.commit_body
  (self : party.Signer) (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (party.Committed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← party.Signer.key self self.i
  let w ← wipe.cut 32#usize s 0#usize
  let token ← hash.token self.g.gid self.i w fresh
  let seed ← hash.seed token
  let a := Array.repeat 256#usize 0#u32
  let i ← params.K * self.g.row.attempts
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let cells ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let (seed1, cells1, nonces, good) ←
    party.Signer.commit_body_loop0
      { start := 0#usize, «end» := self.g.row.attempts } self.i self.g.gid
      self.g.key self.g.nonce self.g.row.kind self.g.row.t self.g.row.n
      self.g.row.weights self.g.row.dense self.g.row.variance self.g.row.bound
      self.g.row.bits self.g.row.hidden self.g.row.attempts self.g.row.cells
      self.g.row.table token seed cells (alloc.vec.Vec.new (wipe.Wiped
      piece.Pair)) true
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) seed1 ()
    let a1 ← hash.commit self.g.gid self.i s1
    let digest ←
      ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
    let i1 ← params.Row.padded_len self.g.row
    let i2 ← self.g.row.attempts * i1
    let i3 ← 64#usize + i2
    let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U8) out { «end» := 64#usize }
    let s3 ← lift (Array.to_slice digest)
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
    let s5 := alloc.vec.Vec.deref cells1
    let out1 := index_mut_back s4
    let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
    let s7 ← pack.put s5 self.g.row.bits s6 64#usize
    let out2 := deref_mut_back s7
    ok (core.result.Result.Ok
      ({
         owner := { gid := self.g.gid, i := self.i },
         token := token,
         nonces,
         seed := seed1,
         digest
       }, out2))
  else ok (core.result.Result.Err Abort.Nobody)

/-- [all_live::party::{all_live::party::Signer}::commit]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.commit
  (self : party.Signer) (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (party.Committed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  party.Signer.commit_body self fresh

/-- [all_live::party::{all_live::party::Signer}::reveal]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.reveal
  (self : party.Signer) (c : party.Committed) (request : Slice Std.U8)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (party.Revealed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← party.Signer.owns self c.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← pack.Reader.new
    let i ← params.Row.parties self.g.row
    let i1 ← 64#usize * i
    let (r2, r3) ← pack.Reader.take r1 request i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let digests ← alloc.slice.Slice.to_vec core.clone.CloneU8 val
      let i2 ← params.Row.padded_len self.g.row
      let i3 ← self.g.row.attempts * i2
      let (r4, r5) ← pack.Reader.take r3 request i3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let sum ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
        let r6 ← pack.Reader.done r5 request
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i4 ← self.i - 1#u16
          let i5 ← lift (core.convert.num.FromUsizeU16.from i4)
          let «at» ← 64#usize * i5
          let i6 ← «at» + 64#usize
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) digests { start := «at», «end» := i6 }
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) c.digest ()
          let b ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s s1
          if b
          then ok (core.result.Result.Err Abort.Coordinator)
          else
            let r7 ← group.Group.mu self.g ctx msg
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s2 := alloc.vec.Vec.deref digests
              let s3 := alloc.vec.Vec.deref sum
              let session ← hash.session self.g.gid val2 s2 s3
              let a := c.seed
              let s4 ← lift (Array.to_slice a)
              let seed ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
              ok (core.result.Result.Ok
                ({ c, mu := val2, session, digests, sum }, seed))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (party.Revealed × (alloc.vec.Vec Std.U8))
                (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.Revealed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [all_live::party::{all_live::party::Signer}::pads]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.pads_loop.body
  (s : gauss.Shape) (token : Array Std.U8 64#usize)
  (label : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (spare : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize))) × Bool) ((wipe.Wiped (alloc.vec.Vec (Array
    Std.I32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some d =>
    let i ← lift (UScalar.cast .U16 d)
    let i1 ← gauss.Shape.blocks s
    let blocks ← hash.pad token label i i1
    let s1 := alloc.vec.Vec.deref blocks
    let i2 ← params.L * d
    let i3 ← d + 1#usize
    let i4 ← params.L * i3
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) out { start := i2, «end» := i4 }
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut spare)
    let (b, s4, s5) ← gauss.Shape.sample s s1 s2 s3
    let v := deref_mut_back s5
    let v1 := index_mut_back s4
    ok (cont (iter1, v1, v, good && b))

/-- [all_live::party::{all_live::party::Signer}::pads]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.pads_loop
  (iter : core.ops.range.Range Std.Usize) (s : gauss.Shape)
  (token : Array Std.U8 64#usize) (label : Array Std.U8 64#usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (spare : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) (good : Bool)
  :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, out1, spare1, good1) => party.Signer.pads_loop.body s token
      label iter1 out1 spare1 good1)
    (iter, out, spare, good)

/-- [all_live::party::{all_live::party::Signer}::pads]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.pads
  (self : party.Signer) (token : Array Std.U8 64#usize)
  (label : Array Std.U8 64#usize) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
  := do
  let i ← 3#usize * self.g.row.attempts
  let i1 ← 256#usize * params.L
  let draws ← core.num.Usize.div_ceil i i1
  let a := Array.repeat 256#usize 0#i32
  let i2 ← params.L * draws
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 params.K
  let spare ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  party.Signer.pads_loop { start := 0#usize, «end» := draws } self.g.pad token
    label out spare true

/-- [all_live::party::{all_live::party::Signer}::test]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.test
  (self : party.Signer) (y : piece.Pair) (c : Array Std.U32 256#usize)
  (pad : Std.I64) (coin : Slice Std.U8) :
  Result Std.U8
  := do
  let p := self.piece
  let v ← piece.shift c p
  let i ← accept.weighed y v
  let i1 ← accept.weighed v v
  let entry ← accept.entry self.g.row i i1 pad
  let w ← wipe.cut 8#usize coin 0#usize
  let i2 ← lift (core.num.U64.from_le_bytes w)
  let i3 ← accept.accept entry i2
  ct.open core.marker.CopyU8 i3

/-- [all_live::party::{all_live::party::Signer}::flag_body]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.flag_body_loop0.body
  (a : Array Std.U8 64#usize) (t : steer.Table) (i : Std.U64)
  (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (picks : alloc.vec.Vec (Option steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option steer.Pick))) (alloc.vec.Vec (Option steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picks)
  | some k =>
    let i1 ← params.K * k
    let i2 ← k + 1#usize
    let i3 ← params.K * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U32 256#usize)) w { start := i1, «end» := i3 }
    let o1 ← steer.steer t i a s
    let picks1 ← alloc.vec.Vec.push picks o1
    ok (cont (iter1, picks1))

/-- [all_live::party::{all_live::party::Signer}::flag_body]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.flag_body_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (t : steer.Table) (i : Std.U64) (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (picks : alloc.vec.Vec (Option steer.Pick)) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  loop
    (fun (iter1, picks1) => party.Signer.flag_body_loop0.body a t i w iter1
      picks1)
    (iter, picks)

/-- [all_live::party::{all_live::party::Signer}::flag_body]: loop body 1:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.flag_body_loop1.body
  (p : params.Pieces) (i : Std.U16) (i1 : Std.U16) (a : Array Std.I32 5#usize)
  (i2 : Std.I32) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64)
  (i7 : Std.Usize) (i8 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v2 : alloc.vec.Vec Std.U8) (t : steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (i9 : Std.U16)
  (w : wipe.Wiped piece.Pair) (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (wipe.Wiped piece.Pair))
  (picks : alloc.vec.Vec (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize)
  (pads : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (coins : wipe.Wiped (alloc.vec.Vec Std.U8))
  (bits : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.U8)) × (wipe.Wiped (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        steer.Pick)) picks k
    match o1 with
    | none => ok (cont (iter1, pads, coins, bits))
    | some p1 =>
      let s2 := alloc.vec.Vec.deref pads
      let i10 ← 3#usize * k
      let i11 ← party.value s2 i10
      let s3 := alloc.vec.Vec.deref pads
      let i12 ← 3#usize * k
      let i13 ← i12 + 1#usize
      let i14 ← party.value s3 i13
      let s4 := alloc.vec.Vec.deref pads
      let i15 ← 3#usize * k
      let i16 ← i15 + 2#usize
      let i17 ← party.value s4 i16
      let pad ← accept.pad i11 i14 i17
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          piece.Pair)) v3 k
      let i18 ← 8#usize * k
      let i19 ← 8#usize * k
      let i20 ← i19 + 8#usize
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          coins { start := i18, «end» := i20 }
      let i21 ←
        party.Signer.test
          {
            g :=
              {
                row :=
                  {
                    kind := p,
                    t := i,
                    n := i1,
                    weights := a,
                    dense := i2,
                    variance := i3,
                    bound := i4,
                    bits := i5,
                    hidden := i6,
                    attempts := i7,
                    cells := i8,
                    table := v
                  },
                gid := a1,
                pk := v1,
                key := pk,
                digests := v2,
                steer := t,
                nonce := s,
                pad := s1
              },
            i := i9,
            piece := w,
            keys := w1
          } w2 p1.c pad s5
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bits k
      let v4 := index_mut_back i21
      ok (cont (iter1, pads, coins, v4))

/-- [all_live::party::{all_live::party::Signer}::flag_body]: loop 1:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.flag_body_loop1
  (iter : core.ops.range.Range Std.Usize) (p : params.Pieces) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.I32 5#usize) (i2 : Std.I32) (i3 : Std.U64)
  (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64) (i7 : Std.Usize) (i8 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v2 : alloc.vec.Vec Std.U8) (t : steer.Table) (s : gauss.Shape)
  (s1 : gauss.Shape) (i9 : Std.U16) (w : wipe.Wiped piece.Pair)
  (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (wipe.Wiped piece.Pair))
  (picks : alloc.vec.Vec (Option steer.Pick))
  (pads : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  (coins : wipe.Wiped (alloc.vec.Vec Std.U8))
  (bits : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, pads1, coins1, bits1) => party.Signer.flag_body_loop1.body p i
      i1 a i2 i3 i4 i5 i6 i7 i8 v a1 v1 pk v2 t s s1 i9 w w1 v3 picks iter1
      pads1 coins1 bits1)
    (iter, pads, coins, bits)

/-- [all_live::party::{all_live::party::Signer}::flag_body]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.flag_body
  (self : party.Signer) (r : party.Revealed) (seeds : Slice Std.U8) :
  Result (core.result.Result (party.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r1 ← party.Signer.owns self r.c.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len seeds
    let i1 ← params.Row.parties self.g.row
    let i2 ← 48#usize * i1
    if i != i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s := alloc.vec.Vec.deref r.digests
      let i3 ← padded.unopened self.g s seeds
      if i3 != 0#u16
      then ok (core.result.Result.Err Abort.Coordinator)
      else
        let s1 := alloc.vec.Vec.deref r.sum
        let w ← padded.open self.g s1 seeds 0#usize self.g.row.attempts
        let picks ←
          party.Signer.flag_body_loop0
            { start := 0#usize, «end» := self.g.row.attempts } r.mu
            self.g.steer self.g.row.hidden w (alloc.vec.Vec.new (Option
            steer.Pick))
        let s2 := alloc.vec.Vec.deref picks
        let v ← party.hashes s2
        let s3 := alloc.vec.Vec.deref v
        let label ← hash.label r.session s3
        let (pads, good) ← party.Signer.pads self r.c.token label
        let b ← ct.open core.core.marker.CopyBool good
        if b
        then
          let i4 ← 8#usize * self.g.row.attempts
          let coins ← hash.coins r.c.token label i4
          let v1 ←
            alloc.vec.from_elem core.clone.CloneU8 0#u8 self.g.row.attempts
          let bits ←
            wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
          let bits1 ←
            party.Signer.flag_body_loop1
              { start := 0#usize, «end» := self.g.row.attempts }
              self.g.row.kind self.g.row.t self.g.row.n self.g.row.weights
              self.g.row.dense self.g.row.variance self.g.row.bound
              self.g.row.bits self.g.row.hidden self.g.row.attempts
              self.g.row.cells self.g.row.table self.g.gid self.g.pk 
              self.g.key self.g.digests self.g.steer self.g.nonce self.g.pad
              self.i self.piece self.keys r.c.nonces picks pads coins bits
          let s4 := alloc.vec.Vec.deref bits1
          let out ← pack.put_bits s4
          ok (core.result.Result.Ok
            ({
               owner := r.c.owner,
               label,
               nonces := r.c.nonces,
               picks,
               bits := bits1
             }, out))
        else ok (core.result.Result.Err Abort.Nobody)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [all_live::party::{all_live::party::Signer}::flag]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.flag
  (self : party.Signer) (r : party.Revealed) (seeds : Slice Std.U8) :
  Result (core.result.Result (party.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  party.Signer.flag_body self r seeds

/-- [all_live::party::{all_live::party::Signer}::response]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.response_loop0.body
  (self : party.Signer) (c : Array Std.U32 256#usize) (y : piece.Pair)
  (iter : core.ops.range.Range Std.Usize)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (party.Signer × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, z))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) y.one l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let v := index_mut_back a1
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v l
    let p := self.piece
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) p.one l
    let a4 ← mldsa.ring.challenge_times c a3
    let a5 ← mldsa.ring.lifted a4
    let a6 ← mldsa.ring.add_assign a2 a5
    let v1 := index_mut_back1 a6
    ok (cont (iter1, v1))

/-- [all_live::party::{all_live::party::Signer}::response]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.response_loop0
  (iter : core.ops.range.Range Std.Usize) (self : party.Signer)
  (c : Array Std.U32 256#usize) (y : piece.Pair)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (party.Signer × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  loop
    (fun (iter1, z1) => party.Signer.response_loop0.body self c y iter1 z1)
    (iter, z)

/-- [all_live::party::{all_live::party::Signer}::response]: loop body 1:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.response_loop1.body
  (p : params.Pieces) (i : Std.U16) (i1 : Std.U16) (a : Array Std.I32 5#usize)
  (i2 : Std.I32) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64)
  (i7 : Std.Usize) (i8 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v2 : alloc.vec.Vec Std.U8) (t : steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (i9 : Std.U16)
  (w : wipe.Wiped piece.Pair) (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (label : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.U16)
  (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done z)
  | some j =>
    if j != i9
    then
      let s2 ←
        party.Signer.key
          {
            g :=
              {
                row :=
                  {
                    kind := p,
                    t := i,
                    n := i1,
                    weights := a,
                    dense := i2,
                    variance := i3,
                    bound := i4,
                    bits := i5,
                    hidden := i6,
                    attempts := i7,
                    cells := i8,
                    table := v
                  },
                gid := a1,
                pk := v1,
                key := pk,
                digests := v2,
                steer := t,
                nonce := s,
                pad := s1
              },
            i := i9,
            piece := w,
            keys := w1
          } j
      let i10 ← lift (UScalar.cast .U16 k)
      let i11 ← 2560#usize * params.L
      let w2 ← hash.mask s2 label i10 i11
      let s3 := alloc.vec.Vec.deref w2
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
      let s5 ← party.add_mask s3 (i9 < j) s4
      let v3 := deref_mut_back s5
      ok (cont (iter1, v3))
    else ok (cont (iter1, z))

/-- [all_live::party::{all_live::party::Signer}::response]: loop 1:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.response_loop1
  (iter : core.ops.range.Range Std.U16) (p : params.Pieces) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.I32 5#usize) (i2 : Std.I32) (i3 : Std.U64)
  (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64) (i7 : Std.Usize) (i8 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v2 : alloc.vec.Vec Std.U8) (t : steer.Table) (s : gauss.Shape)
  (s1 : gauss.Shape) (i9 : Std.U16) (w : wipe.Wiped piece.Pair)
  (w1 : wipe.Wiped (alloc.vec.Vec Std.U8)) (label : Array Std.U8 64#usize)
  (k : Std.Usize) (z : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, z1) => party.Signer.response_loop1.body p i i1 a i2 i3 i4 i5
      i6 i7 i8 v a1 v1 pk v2 t s s1 i9 w w1 label k iter1 z1)
    (iter, z)

/-- [all_live::party::{all_live::party::Signer}::response]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.response
  (self : party.Signer) (label : Array Std.U8 64#usize) (k : Std.Usize)
  (c : Array Std.U32 256#usize) (y : piece.Pair) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.L
  let z ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let (self1, z1) ←
    party.Signer.response_loop0 { start := 0#usize, «end» := params.L } self c
      y z
  let i ← self1.g.row.n + 1#u16
  party.Signer.response_loop1 { start := 1#u16, «end» := i } self1.g.row.kind
    self1.g.row.t self1.g.row.n self1.g.row.weights self1.g.row.dense
    self1.g.row.variance self1.g.row.bound self1.g.row.bits self1.g.row.hidden
    self1.g.row.attempts self1.g.row.cells self1.g.row.table self1.g.gid
    self1.g.pk self1.g.key self1.g.digests self1.g.steer self1.g.nonce
    self1.g.pad self1.i self1.piece self1.keys label k z1

/-- [all_live::party::{all_live::party::Signer}::respond_body]: loop body 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop_body]
def _root_.all_live.party.Signer.respond_body_loop.body
  (p : params.Pieces) (i : Std.U16) (i1 : Std.U16) (a : Array Std.I32 5#usize)
  (i2 : Std.I32) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64)
  (i7 : Std.Usize) (i8 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v2 : alloc.vec.Vec Std.U8) (t : steer.Table)
  (s : gauss.Shape) (s1 : gauss.Shape) (i9 : Std.U16)
  (w : wipe.Wiped piece.Pair) (w1 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (a2 : Array Std.U8 64#usize) (v3 : alloc.vec.Vec (wipe.Wiped piece.Pair))
  (v4 : alloc.vec.Vec (Option steer.Pick)) (list : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list m
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        steer.Pick)) v4 i10
    match o1 with
    | none => ok (cont (iter1, out))
    | some p1 =>
      let i11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          list m
      let i12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          list m
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          piece.Pair)) v3 i12
      let z ←
        party.Signer.response
          {
            g :=
              {
                row :=
                  {
                    kind := p,
                    t := i,
                    n := i1,
                    weights := a,
                    dense := i2,
                    variance := i3,
                    bound := i4,
                    bits := i5,
                    hidden := i6,
                    attempts := i7,
                    cells := i8,
                    table := v
                  },
                gid := a1,
                pk := v1,
                key := pk,
                digests := v2,
                steer := t,
                nonce := s,
                pad := s1
              },
            i := i9,
            piece := w,
            keys := w1
          } a2 i11 p1.c w2
      let s2 := alloc.vec.Vec.deref z
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let i13 ← params.RESPONSE
      let i14 ← i13 * m
      let s4 ← pack.put s2 23#u32 s3 i14
      let out1 := deref_mut_back s4
      ok (cont (iter1, out1))

/-- [all_live::party::{all_live::party::Signer}::respond_body]: loop 0:
    Source: 'all-live/src/party.rs' -/
@[rust_loop]
def _root_.all_live.party.Signer.respond_body_loop
  (iter : core.ops.range.Range Std.Usize) (p : params.Pieces) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.I32 5#usize) (i2 : Std.I32) (i3 : Std.U64)
  (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64) (i7 : Std.Usize) (i8 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v2 : alloc.vec.Vec Std.U8) (t : steer.Table) (s : gauss.Shape)
  (s1 : gauss.Shape) (i9 : Std.U16) (w : wipe.Wiped piece.Pair)
  (w1 : wipe.Wiped (alloc.vec.Vec Std.U8)) (a2 : Array Std.U8 64#usize)
  (v3 : alloc.vec.Vec (wipe.Wiped piece.Pair))
  (v4 : alloc.vec.Vec (Option steer.Pick)) (list : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.Signer.respond_body_loop.body p i i1 a i2 i3 i4
      i5 i6 i7 i8 v a1 v1 pk v2 t s s1 i9 w w1 a2 v3 v4 list iter1 out1)
    (iter, out)

/-- [all_live::party::{all_live::party::Signer}::respond_body]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.respond_body
  (self : party.Signer) (f : party.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← party.Signer.owns self f.owner
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← party.wanted request self.g.row.attempts
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some list =>
      let v := f.bits
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref list
      let b ← party.accepted s s1
      if b
      then
        let i := alloc.vec.Vec.len list
        let i1 ← params.RESPONSE
        let i2 ← i1 * i
        let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
        let i3 := alloc.vec.Vec.len list
        let out1 ←
          party.Signer.respond_body_loop { start := 0#usize, «end» := i3 }
            self.g.row.kind self.g.row.t self.g.row.n self.g.row.weights
            self.g.row.dense self.g.row.variance self.g.row.bound
            self.g.row.bits self.g.row.hidden self.g.row.attempts
            self.g.row.cells self.g.row.table self.g.gid self.g.pk self.g.key
            self.g.digests self.g.steer self.g.nonce self.g.pad self.i
            self.piece self.keys f.label f.nonces f.picks list out
        ok (core.result.Result.Ok out1)
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [all_live::party::{all_live::party::Signer}::respond]:
    Source: 'all-live/src/party.rs' -/
def _root_.all_live.party.Signer.respond
  (self : party.Signer) (f : party.Flagged) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  party.Signer.respond_body self f request

end all_live
