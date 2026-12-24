-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Arith
import Rust.Graupel.Funs.Commit
import Rust.Graupel.Funs.CoreSrcSliceCmp
import Rust.Graupel.Funs.Engine
import Rust.Graupel.Funs.Fips
import Rust.Graupel.Funs.Gate
import Rust.Graupel.Funs.Hash
import Rust.Graupel.Funs.Key
import Rust.Graupel.Funs.Lock
import Rust.Graupel.Funs.Pads
import Rust.Graupel.Funs.Pick
import Rust.Graupel.Funs.Sampler
import Rust.Graupel.Funs.Session
import Rust.Graupel.Funs.Sharing
import Rust.Graupel.Funs.Wire
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::party::STACK]
    Source: 'graupel/core/src/party.rs' -/
@[global_simps, irreducible]
def _root_.graupel.party.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [graupel::party::{graupel::party::Signer}::coins]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.coins
  (self : party.Signer) (purpose : Slice Std.U8) (attempt : Std.Usize)
  (view : Array Std.U8 64#usize) (source : Option (Array Std.U8 64#usize))
  (length : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.coin_key
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      48#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.fresh
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  hash.draw s self.party s1 purpose attempt view source length

/-- [graupel::party::{graupel::party::Signer}::erase]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.erase (self : party.Signer) : Result party.Signer := do
  let w ← sharing.Weighted.erase self.share
  let p ← pads.Pads.erase self.pads
  let (a, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.coin_key
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) a
  let (a2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.fresh
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) a2
  let z := deref_mut_back a1
  let z1 := deref_mut_back1 a3
  ok { self with share := w, pads := p, coin_key := z, fresh := z1 }

/-- [graupel::party::{graupel::party::Signer}::check_table]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.check_table
  {E : Type} (self : party.Signer) (table1 : table.Table E) :
  Result (core.result.Result Unit Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 table1.hash
      self.table
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.WrongTable)

/-- [graupel::party::{graupel::party::Signer}::check_list]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.Signer.check_list_loop.body
  (own : Slice Std.U8) (listed : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (wrong : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrong)
  | some k =>
    let i ← Slice.index_usize listed k
    let i1 ← Slice.index_usize own k
    let i2 ← lift (i ^^^ i1)
    let wrong1 ← lift (wrong ||| i2)
    ok (cont (iter1, wrong1))

/-- [graupel::party::{graupel::party::Signer}::check_list]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.Signer.check_list_loop
  (iter : core.ops.range.Range Std.Usize) (own : Slice Std.U8)
  (listed : Slice Std.U8) (wrong : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, wrong1) => party.Signer.check_list_loop.body own listed iter1
      wrong1)
    (iter, wrong)

/-- [graupel::party::{graupel::party::Signer}::check_list]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.check_list
  (self : party.Signer) (list : Slice Std.U8) (own : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len list
  let i1 := Slice.len own
  let i2 := alloc.vec.Vec.len self.task.signers
  let i3 ← i1 * i2
  if i != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 := Slice.len own
    let listed ← wire.piece list i4 self.place
    let i5 := Slice.len own
    let wrong ←
      party.Signer.check_list_loop { start := 0#usize, «end» := i5 } own listed
        0#u8
    let i6 ← core.hint.black_box wrong
    let b ← ct.open core.core.marker.CopyBool (i6 = 0#u8)
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.OwnEntryChanged)

/-- [graupel::party::place_of]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.place_of_loop.body
  (signers : Slice Std.U8) (party1 : Std.U8) (place : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len signers
  if place < i
  then
    let i1 ← Slice.index_usize signers place
    if i1 != party1
    then let place1 ← place + 1#usize
         ok (cont place1)
    else ok (done place)
  else ok (done place)

/-- [graupel::party::place_of]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.place_of_loop
  (signers : Slice Std.U8) (party1 : Std.U8) (place : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun place1 => party.place_of_loop.body signers party1 place1)
    place

/-- [graupel::party::place_of]:
    Source: 'graupel/core/src/party.rs' -/
@[reducible]
def _root_.graupel.party.place_of
  (signers : Slice Std.U8) (party1 : Std.U8) : Result Std.Usize := do
  party.place_of_loop signers party1 0#usize

/-- [graupel::party::start]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.start
  {E : Type} (share : key.KeyShare) (table1 : table.Table E)
  (task : Slice Std.U8) (seed : Array Std.U8 48#usize) :
  Result (core.result.Result (party.CoinCommitted × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← session.Task.decode share.group task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.signers
    let place ← party.place_of s share.party
    let i := alloc.vec.Vec.len val.signers
    if place = i
    then ok (core.result.Result.Err Abort.BadTask)
    else
      let a ← key.GroupKey.id share.group
      let pk ← fips.PublicKey.decode share.group.public_key
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) share.share
      let s1 := alloc.vec.Vec.deref v
      let s2 := alloc.vec.Vec.deref val.signers
      let w ← sharing.Weighted.new table1.ring s1 s2 share.party
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) share.pair_keys
      let s3 := alloc.vec.Vec.deref v1
      let s4 := alloc.vec.Vec.deref val.signers
      let p ← pads.Pads.new s3 s4 place
      let a1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) share.coin_key
      let s5 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
      let z ← key.held 32#usize s5
      let s6 ← lift (Array.to_slice seed)
      let z1 ← key.held 48#usize s6
      let v2 ←
        if share.mark
        then
          do
          let v3 ← key.KeyShare.report share
          let s7 := alloc.vec.Vec.deref v3
          session.key_file_form s7
        else ok (alloc.vec.Vec.new Std.U8)
      let r1 ←
        party.Signer.check_table
          {
            task := val,
            key_id := a,
            place,
            party := share.party,
            key := pk,
            table := share.group.table,
            share := w,
            pads := p,
            coin_key := z,
            fresh := z1,
            key_file := v2
          } table1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s7 ←
          lift (Array.to_slice
            (Array.make 4#usize [ 99#u8, 111#u8, 105#u8, 110#u8 ]))
        let opener ←
          party.Signer.coins
            {
              task := val,
              key_id := a,
              place,
              party := share.party,
              key := pk,
              table := share.group.table,
              share := w,
              pads := p,
              coin_key := z,
              fresh := z1,
              key_file := v2
            } s7 0#usize val.id none commit.OPENER
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) opener
        let s8 := alloc.vec.Vec.deref v3
        let commitment ← hash.commit_coin val.id share.party s8
        let s9 ← lift (Array.to_slice commitment)
        let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
        ok (core.result.Result.Ok
          ({
             signer :=
               {
                 task := val,
                 key_id := a,
                 place,
                 party := share.party,
                 key := pk,
                 table := share.group.table,
                 share := w,
                 pads := p,
                 coin_key := z,
                 fresh := z1,
                 key_file := v2
               },
             commitment,
             opener
           }, v4))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (party.CoinCommitted × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.CoinCommitted × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [graupel::party::{graupel::party::CoinCommitted}::open_coin]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.CoinCommitted.open_coin
  (self : party.CoinCommitted) (commitments : Slice Std.U8) :
  Result (core.result.Result (party.CoinOpened × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let s ← lift (Array.to_slice self.commitment)
  let r ← party.Signer.check_list self.signer commitments s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.opener
    let s1 := alloc.vec.Vec.deref v
    let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 commitments
    ok (core.result.Result.Ok
      ({ signer := self.signer, commitments := v1, opener := self.opener },
      message))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (party.CoinOpened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [graupel::party::commitment_share]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.commitment_share
  (key1 : fips.PublicKey) (y : Slice Std.U64)
  (y_prime : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) y_prime
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let z ← fips.PublicKey.times_a key1 y
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v1
  let i ← fips.Q
  let s2 ← arith.add_all s s1 i
  let v2 := deref_mut_back1 s2
  ok (deref_mut_back v2)

/-- [graupel::party::add_rounded]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.add_rounded_loop.body
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (hidden : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hidden)
  | some k =>
    let i ← Slice.index_usize hidden k
    let i1 ← Slice.index_usize w k
    let i2 ← pick.round_w i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_add i i3)
    let i5 ← pick.ROUNDED
    let i6 ← i5 - 1#u64
    let i7 ← lift (i4 &&& i6)
    let s ← Slice.update hidden k i7
    ok (cont (iter1, s))

/-- [graupel::party::add_rounded]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.add_rounded_loop
  (iter : core.ops.range.Range Std.Usize) (hidden : Slice Std.U64)
  (w : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, hidden1) => party.add_rounded_loop.body w iter1 hidden1)
    (iter, hidden)

/-- [graupel::party::add_rounded]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.add_rounded
  (hidden : Slice Std.U64) (w : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len hidden
  party.add_rounded_loop { start := 0#usize, «end» := i } hidden w

/-- [graupel::party::{graupel::party::Signer}::batch_id]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.Signer.batch_id_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (engine1 : E)
  (blocks : Slice Clause0_Block) (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) (pass : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digests, pass))
  | some j =>
    let pass1 : Bool ←
      if pass
      then
        do
        let t ← Slice.index_usize blocks j
        let v ← engineEngineInst.bounds engine1 t
        let s := alloc.vec.Vec.deref v
        gate.bounds_pass s
      else ok false
    let t ← Slice.index_usize blocks j
    let a ← engineEngineInst.digest engine1 t
    let digests1 ← alloc.vec.Vec.push digests a
    ok (cont (iter1, digests1, pass1))

/-- [graupel::party::{graupel::party::Signer}::batch_id]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.Signer.batch_id_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize) (engine1 : E)
  (blocks : Slice Clause0_Block)
  (digests : alloc.vec.Vec (Array Std.U8 64#usize)) (pass : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, digests1, pass1) => party.Signer.batch_id_loop.body
      engineEngineInst engine1 blocks iter1 digests1 pass1)
    (iter, digests, pass)

/-- [graupel::party::{graupel::party::Signer}::batch_id]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.batch_id
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (self : party.Signer)
  (engine1 : E) (session1 : Array Std.U8 64#usize)
  (blocks : Slice Clause0_Block) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let i := Slice.len blocks
  let digests := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len blocks
  let (digests1, pass) ←
    party.Signer.batch_id_loop engineEngineInst
      { start := 0#usize, «end» := i1 } engine1 blocks digests true
  if pass
  then
    let s := alloc.vec.Vec.deref digests1
    let a ← hash.batch session1 s
    ok (core.result.Result.Ok a)
  else ok (core.result.Result.Err Abort.NoiseTooLarge)

/-- [graupel::party::{graupel::party::Signer}::convert]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.convert
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (self : party.Signer)
  (batch : Array Std.U8 64#usize) (attempt : Std.Usize) (x : Slice Std.U128)
  (ciphertexts : Clause0_Attempt) (entries : party.Entries) :
  Result ((party.Own E Clause0_Block Clause0_Attempt) × party.Entries)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 121#u8 ]))
  let i ← sampler.BYTES
  let i1 ← fips.LEN_L
  let i2 ← i * i1
  let y_coins ← party.Signer.coins self s attempt batch none i2
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) y_coins
  let s1 := alloc.vec.Vec.deref v
  let i3 ← fips.LEN_L
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U128) x { «end» := i3 }
  let n ← sampler.DITHER_Y
  let i4 ← fips.Q
  let y ← sampler.round_noisily s1 n s2 i4
  let s3 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        121#u8, 45#u8, 112#u8, 114#u8, 105#u8, 109#u8, 101#u8
        ]))
  let i5 ← sampler.BYTES
  let i6 ← fips.LEN_K
  let i7 ← i5 * i6
  let y_prime_coins ← party.Signer.coins self s3 attempt batch none i7
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) y_prime_coins
  let s4 := alloc.vec.Vec.deref v1
  let i8 ← fips.LEN_L
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U128) x
      { start := i8 }
  let n1 ← sampler.DITHER_Y_PRIME
  let i9 ← fips.Q
  let y_prime ← sampler.round_noisily s4 n1 s5 i9
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) y
  let s6 := alloc.vec.Vec.deref v2
  let w ← party.commitment_share self.key s6 y_prime
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) w
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let i10 ← fips.Q
  let s8 ← pads.Pads.add self.pads hash.label.PAD_W batch attempt none s7 i10
  let s9 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 111#u8, 112#u8, 101#u8, 110#u8, 101#u8, 114#u8 ]))
  let opener ← party.Signer.coins self s9 attempt batch none commit.OPENER
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) opener
  let s10 := alloc.vec.Vec.deref v4
  let (commitment, hidden) ← hash.commit_w batch attempt self.party s10
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) hidden
  let (s11, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let v6 := deref_mut_back1 s8
  let w1 := deref_mut_back v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) w1
  let s12 := alloc.vec.Vec.deref v7
  let s13 ← party.add_rounded s11 s12
  let s14 ← lift (Array.to_slice commitment)
  let v8 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entries.commitments s14
  let v9 := deref_mut_back3 s13
  let hidden1 := deref_mut_back2 v9
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) hidden1
  let s15 := alloc.vec.Vec.deref v10
  let i11 ← pick.ROUNDED
  let v11 ← wire.write entries.hidden s15 i11
  ok ({ y, opener, ciphertexts }, { commitments := v8, hidden := v11 })

/-- [graupel::party::{graupel::party::Signer}::convert_block]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.Signer.convert_block_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (t : session.Task)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.U8)
  (pk : fips.PublicKey) (a1 : Array Std.U8 64#usize) (w : sharing.Weighted)
  (p : pads.Pads) (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize)) (v : alloc.vec.Vec Std.U8)
  (engine1 : E) (batch : Array Std.U8 64#usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  (iter : core.ops.range.Range Std.Usize) (block : Clause0_Block)
  (own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (entries : party.Entries) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Block ×
    (alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt)) ×
    party.Entries) (Clause0_Block × (alloc.vec.Vec (party.Own E Clause0_Block
    Clause0_Attempt)) × party.Entries))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (block, own, entries))
  | some k =>
    let (ciphertexts, block1) ← engineEngineInst.attempt engine1 block k
    let attempt := alloc.vec.Vec.len own
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U128.Insts.ZeroizeDefaultIsZeroes)) x
    let i2 ← engine.NONCE
    let i3 ← i2 * k
    let i4 ← k + 1#usize
    let i5 ← engine.NONCE
    let i6 ← i5 * i4
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U128)
        v1 { start := i3, «end» := i6 }
    let (o1, entries1) ←
      party.Signer.convert engineEngineInst
        {
          task := t,
          key_id := a,
          place := i,
          party := i1,
          key := pk,
          table := a1,
          share := w,
          pads := p,
          coin_key := z,
          fresh := z1,
          key_file := v
        } batch attempt s ciphertexts entries
    let own1 ← alloc.vec.Vec.push own o1
    ok (cont (iter1, block1, own1, entries1))

/-- [graupel::party::{graupel::party::Signer}::convert_block]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.Signer.convert_block_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize) (t : session.Task)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.U8)
  (pk : fips.PublicKey) (a1 : Array Std.U8 64#usize) (w : sharing.Weighted)
  (p : pads.Pads) (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize)) (v : alloc.vec.Vec Std.U8)
  (engine1 : E) (batch : Array Std.U8 64#usize) (block : Clause0_Block)
  (own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (entries : party.Entries) (x : zeroize.Zeroizing (alloc.vec.Vec Std.U128)) :
  Result (Clause0_Block × (alloc.vec.Vec (party.Own E Clause0_Block
    Clause0_Attempt)) × party.Entries)
  := do
  loop
    (fun (iter1, block1, own1, entries1) =>
      party.Signer.convert_block_loop.body engineEngineInst t a i i1 pk a1 w p
      z z1 v engine1 batch x iter1 block1 own1 entries1)
    (iter, block, own, entries)

/-- [graupel::party::{graupel::party::Signer}::convert_block]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.convert_block
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (self : party.Signer)
  (engine1 : E) (batch : Array Std.U8 64#usize) (block : Clause0_Block)
  (own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (entries : party.Entries) :
  Result (Clause0_Block × (alloc.vec.Vec (party.Own E Clause0_Block
    Clause0_Attempt)) × party.Entries)
  := do
  let s ← sharing.Weighted.impl.slots self.share
  let b ← sharing.Weighted.impl.first self.share
  let x ← engineEngineInst.nonce_shares engine1 block s b
  party.Signer.convert_block_loop engineEngineInst
    { start := 0#usize, «end» := graupel_fhe.generator.ATTEMPTS } self.task
    self.key_id self.place self.party self.key self.table self.share 
    self.pads self.coin_key self.fresh self.key_file engine1 batch block own
    entries x

/-- [graupel::party::{graupel::party::CoinOpened}::commit_nonces]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.CoinOpened.commit_nonces_loop0.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (table1 : table.Table E)
  (coin : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec Clause0_Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Block)) ((table.Table E) × (alloc.vec.Vec Clause0_Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (table1, blocks))
  | some j =>
    let a ← hash.block_id coin j
    let v ← engine.public_vectors a
    let s := alloc.vec.Vec.deref v
    let t ← engineEngineInst.evaluate table1.engine s
    let blocks1 ← alloc.vec.Vec.push blocks t
    ok (cont (iter1, blocks1))

/-- [graupel::party::{graupel::party::CoinOpened}::commit_nonces]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.CoinOpened.commit_nonces_loop0
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize) (table1 : table.Table E)
  (coin : Array Std.U8 64#usize) (blocks : alloc.vec.Vec Clause0_Block) :
  Result ((table.Table E) × (alloc.vec.Vec Clause0_Block))
  := do
  loop
    (fun (iter1, blocks1) => party.CoinOpened.commit_nonces_loop0.body
      engineEngineInst table1 coin iter1 blocks1)
    (iter, blocks)

/-- [graupel::party::{graupel::party::CoinOpened}::commit_nonces]: loop body 1:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.CoinOpened.commit_nonces_loop1.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (t : E)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (i1 : Std.Usize) (i2 : Std.U8)
  (pk : fips.PublicKey) (a2 : Array Std.U8 64#usize) (w : sharing.Weighted)
  (p : pads.Pads) (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize)) (v1 : alloc.vec.Vec Std.U8)
  (batch : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec Clause0_Block)
  (own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (entries : party.Entries) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Block) × (alloc.vec.Vec (party.Own E Clause0_Block
    Clause0_Attempt)) × party.Entries) ((alloc.vec.Vec (party.Own E
    Clause0_Block Clause0_Attempt)) × party.Entries))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, entries))
  | some j =>
    let (t1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Block) blocks j
    let (t2, own1, entries1) ←
      party.Signer.convert_block engineEngineInst
        {
          task := { id := a, blocks := i, signers := v },
          key_id := a1,
          place := i1,
          party := i2,
          key := pk,
          table := a2,
          share := w,
          pads := p,
          coin_key := z,
          fresh := z1,
          key_file := v1
        } t batch t1 own entries
    let blocks1 := index_mut_back t2
    ok (cont (iter1, blocks1, own1, entries1))

/-- [graupel::party::{graupel::party::CoinOpened}::commit_nonces]: loop 1:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.CoinOpened.commit_nonces_loop1
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize) (t : E) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (i1 : Std.Usize) (i2 : Std.U8) (pk : fips.PublicKey)
  (a2 : Array Std.U8 64#usize) (w : sharing.Weighted) (p : pads.Pads)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (z1 : zeroize.Zeroizing (Array Std.U8 48#usize)) (v1 : alloc.vec.Vec Std.U8)
  (blocks : alloc.vec.Vec Clause0_Block) (batch : Array Std.U8 64#usize)
  (own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (entries : party.Entries) :
  Result ((alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt)) ×
    party.Entries)
  := do
  loop
    (fun (iter1, blocks1, own1, entries1) =>
      party.CoinOpened.commit_nonces_loop1.body engineEngineInst t a i v a1 i1
      i2 pk a2 w p z z1 v1 batch iter1 blocks1 own1 entries1)
    (iter, blocks, own, entries)

/-- [graupel::party::{graupel::party::CoinOpened}::commit_nonces]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.CoinOpened.commit_nonces
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (self : party.CoinOpened)
  (table1 : table.Table E) (openers : Slice Std.U8) :
  Result (core.result.Result ((party.NoncesCommitted E Clause0_Block
    Clause0_Attempt) × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← party.Signer.check_table self.signer table1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.opener
    let s := alloc.vec.Vec.deref v
    let r1 ← party.Signer.check_list self.signer openers s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 := alloc.vec.Vec.deref self.commitments
      let r2 ← session.Task.coin self.signer.task s1 openers
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref self.signer.task.signers
        let s3 := alloc.vec.Vec.deref self.commitments
        let session1 ← hash.session self.signer.task.id s2 s3 val
        let blocks :=
          alloc.vec.Vec.with_capacity Clause0_Block self.signer.task.blocks
        let (table2, blocks1) ←
          party.CoinOpened.commit_nonces_loop0 engineEngineInst
            { start := 0#usize, «end» := self.signer.task.blocks } table1 val
            blocks
        let s4 := alloc.vec.Vec.deref blocks1
        let r3 ←
          party.Signer.batch_id engineEngineInst self.signer table2.engine
            session1 s4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i := alloc.vec.Vec.len blocks1
          let i1 ← graupel_fhe.generator.ATTEMPTS * i
          let own :=
            alloc.vec.Vec.with_capacity (party.Own E Clause0_Block
              Clause0_Attempt) i1
          let i2 := alloc.vec.Vec.len blocks1
          let (own1, entries) ←
            party.CoinOpened.commit_nonces_loop1 engineEngineInst
              { start := 0#usize, «end» := i2 } table2.engine
              self.signer.task.id self.signer.task.blocks
              self.signer.task.signers self.signer.key_id self.signer.place
              self.signer.party self.signer.key self.signer.table
              self.signer.share self.signer.pads self.signer.coin_key
              self.signer.fresh self.signer.key_file blocks1 val1 own
              {
                commitments := (alloc.vec.Vec.new Std.U8),
                hidden := (alloc.vec.Vec.new Std.U8)
              }
          let s5 ← lift (Array.to_slice val1)
          let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
          let s6 := alloc.vec.Vec.deref entries.commitments
          let message1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message s6
          let s7 := alloc.vec.Vec.deref entries.hidden
          let message2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s7
          ok (core.result.Result.Ok
            ({
               signer := self.signer,
               batch := val1,
               commitments := entries.commitments,
               own := own1
             }, message2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((party.NoncesCommitted E Clause0_Block Clause0_Attempt) ×
            (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((party.NoncesCommitted E Clause0_Block Clause0_Attempt) ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((party.NoncesCommitted E Clause0_Block Clause0_Attempt) ×
        (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((party.NoncesCommitted E Clause0_Block Clause0_Attempt) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame Abort) residual

/-- [graupel::party::{graupel::party::NoncesCommitted<E, Clause0_Block, Clause0_Attempt>}::finish]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.NoncesCommitted.finish_loop.body
  (s : party.Signer) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  («public» : alloc.vec.Vec session.Prepared) (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    session.Prepared) × Bool) (party.Signer × (alloc.vec.Vec session.Prepared)
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, «public», read))
  | some i =>
    let prepared ← session.Prepared.read s.task reply i
    let read1 ← if read
                then core.result.Result.is_ok prepared
                else ok false
    match prepared with
    | core.result.Result.Ok prepared1 =>
      let public1 ← alloc.vec.Vec.push «public» prepared1
      ok (cont (iter1, public1, read1))
    | core.result.Result.Err _ => ok (cont (iter1, «public», read1))

/-- [graupel::party::{graupel::party::NoncesCommitted<E, Clause0_Block, Clause0_Attempt>}::finish]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.NoncesCommitted.finish_loop
  (iter : core.ops.range.Range Std.Usize) (s : party.Signer)
  (reply : Slice Std.U8) («public» : alloc.vec.Vec session.Prepared)
  (read : Bool) :
  Result (party.Signer × (alloc.vec.Vec session.Prepared) × Bool)
  := do
  loop
    (fun (iter1, public1, read1) => party.NoncesCommitted.finish_loop.body s
      reply iter1 public1 read1)
    (iter, «public», read)

/-- [graupel::party::{graupel::party::NoncesCommitted<E, Clause0_Block, Clause0_Attempt>}::finish]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.NoncesCommitted.finish
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.NoncesCommitted E Clause0_Block Clause0_Attempt)
  (reply : Slice Std.U8) :
  Result (core.result.Result (party.Batch E Clause0_Block Clause0_Attempt)
    Abort)
  := do
  let i := alloc.vec.Vec.len self.own
  let «public» := alloc.vec.Vec.with_capacity session.Prepared i
  let i1 := alloc.vec.Vec.len self.own
  let (s, public1, read) ←
    party.NoncesCommitted.finish_loop { start := 0#usize, «end» := i1 }
      self.signer reply «public» true
  if read
  then
    let i2 := alloc.vec.Vec.len self.own
    let i3 ← commit.COMMITMENT * i2
    let i4 := alloc.vec.Vec.len s.task.signers
    let listed ← i3 * i4
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := listed }
    let s2 := alloc.vec.Vec.deref self.commitments
    let r ← party.Signer.check_list s s1 s2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let offsets ← pick.Offsets.new s.key
      let s3 := alloc.vec.Vec.deref s.task.signers
      let view ← hash.view_bodies self.batch s3 reply
      let i5 := alloc.vec.Vec.len self.own
      let used ← alloc.vec.from_elem core.clone.CloneBool false i5
      ok (core.result.Result.Ok
        {
          signer := s,
          offsets,
          id := self.batch,
          view,
          «public» := public1,
          own := self.own,
          used
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (party.Batch E Clause0_Block Clause0_Attempt) (core.convert.FromSame
        Abort) residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::party::gated]: loop body 1:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.gated_loop0_loop0.body
  (openers : Slice Std.U8) (k : Std.Usize)
  (mask : zeroize.Zeroizing (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← commit.OPENER * k
    let i1 ← i + b
    let i2 ← Slice.index_usize openers i1
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 48#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) mask
    let i3 ← Array.index_usize a b
    let i4 ← lift (i2 ^^^ i3)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [graupel::party::gated]: loop 1:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.gated_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (openers : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) (k : Std.Usize)
  (mask : zeroize.Zeroizing (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.gated_loop0_loop0.body openers k mask iter1
      out1)
    (iter, out)

/-- [graupel::party::gated]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.gated_loop0.body
  (i : Std.U8) (view : Array Std.U8 64#usize) (attempts : Slice Std.U8)
  (openers : Slice Std.U8) (key1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let i1 ← Slice.index_usize attempts k
    let i2 ← lift (UScalar.cast .Usize i1)
    let a1 ← hash.view_mask view i s i2
    let mask ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 48#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let out1 ←
      party.gated_loop0_loop0 { start := 0#usize, «end» := commit.OPENER }
        openers out k mask
    ok (cont (iter1, out1))

/-- [graupel::party::gated]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.gated_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8)
  (view : Array Std.U8 64#usize) (attempts : Slice Std.U8)
  (openers : Slice Std.U8) (key1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.gated_loop0.body i view attempts openers key1
      iter1 out1)
    (iter, out)

/-- [graupel::party::gated]: loop body 2:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.gated_loop1.body
  (i : Std.Usize) (p : pads.Pads) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some other =>
    if other != i
    then
      let a ← pads.Pads.gate p other view other
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [graupel::party::gated]: loop 2:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.gated_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (p : pads.Pads)
  (view : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.gated_loop1.body i p view iter1 out1)
    (iter, out)

/-- [graupel::party::gated]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.gated
  (signer : party.Signer) (view : Array Std.U8 64#usize)
  (attempts : Slice Std.U8) (openers : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let key1 ← pads.Pads.gate_key signer.pads view
  let i := Slice.len openers
  let i1 := alloc.vec.Vec.len signer.task.signers
  let i2 ← pads.GATE * i1
  let i3 ← i + i2
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let i4 := Slice.len attempts
  let out1 ←
    party.gated_loop0 { start := 0#usize, «end» := i4 } signer.party view
      attempts openers key1 out
  let i5 := alloc.vec.Vec.len signer.task.signers
  party.gated_loop1 { start := 0#usize, «end» := i5 } signer.place signer.pads
    view out1

/-- [graupel::party::{impl core::clone::Clone for graupel::party::Approval}::clone]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.Insts.CoreCloneClone.clone
  (self : party.Approval) : Result party.Approval := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.key
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.signers
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.formatted
  ok { key := a, signers := v, formatted := v1 }

/-- Trait implementation: [graupel::party::{impl core::clone::Clone for graupel::party::Approval}]
    Source: 'graupel/core/src/party.rs' -/
@[reducible]
def _root_.graupel.party.Approval.Insts.CoreCloneClone : core.clone.Clone party.Approval := {
  clone := party.Approval.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [graupel::party::{impl core::marker::StructuralPartialEq for graupel::party::Approval}]
    Source: 'graupel/core/src/party.rs' -/
@[reducible]
def _root_.graupel.party.Approval.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq party.Approval := {
}

/-- [graupel::party::{impl core::cmp::PartialEq<graupel::party::Approval> for graupel::party::Approval}::eq]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.Insts.CoreCmpPartialEqApproval.eq
  (self : party.Approval) (other : party.Approval) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.key
      other.key
  if b
  then
    let b1 ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.signers
        other.signers
    if b1
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.formatted
        other.formatted
    else ok false
  else ok false

/-- Trait implementation: [graupel::party::{impl core::cmp::PartialEq<graupel::party::Approval> for graupel::party::Approval}]
    Source: 'graupel/core/src/party.rs' -/
@[reducible]
impl_def party.Approval.Insts.CoreCmpPartialEqApproval : core.cmp.PartialEq
  party.Approval party.Approval := {
  eq := party.Approval.Insts.CoreCmpPartialEqApproval.eq
  ne := core.cmp.PartialEq.ne.trait_default
    party.Approval.Insts.CoreCmpPartialEqApproval
}

/-- [graupel::party::{impl core::cmp::Eq for graupel::party::Approval}::assert_fields_are_eq]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.Insts.CoreCmpEq.assert_fields_are_eq
  (self : party.Approval) : Result Unit := do
  ok ()

/-- Trait implementation: [graupel::party::{impl core::cmp::Eq for graupel::party::Approval}]
    Source: 'graupel/core/src/party.rs' -/
@[reducible]
def _root_.graupel.party.Approval.Insts.CoreCmpEq : core.cmp.Eq party.Approval := {
  partialEqInst := party.Approval.Insts.CoreCmpPartialEqApproval
  assert_fields_are_eq := party.Approval.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [graupel::party::{graupel::party::Approval}::message]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.message
  (key1 : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result party.Approval Abort)
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
  let r ← session.formatted context message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok { key := key1, signers := v, formatted := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Approval (core.convert.FromSame Abort) residual

/-- [graupel::party::{graupel::party::Approval}::key_file]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.key_file
  (share : key.KeyShare) (signers : Slice Std.U8) :
  Result (core.result.Result party.Approval Abort)
  := do
  let b ← key.KeyShare.marked share
  if b
  then
    let gk ← key.KeyShare.impl.group share
    let a ← key.GroupKey.id gk
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
    let v1 ← key.KeyShare.report share
    let s := alloc.vec.Vec.deref v1
    let v2 ← session.key_file_form s
    ok (core.result.Result.Ok { key := a, signers := v, formatted := v2 })
  else ok (core.result.Result.Err Abort.NotMarked)

/-- [graupel::party::{graupel::party::Approval}::names]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.names
  (self : party.Approval) (key1 : Array Std.U8 64#usize)
  (signers : Slice Std.U8) :
  Result Bool
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.key ()
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) key1 ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        self.signers ()
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 signers
  else ok false

/-- [graupel::party::{graupel::party::Approval}::is_key_file]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.is_key_file (self : party.Approval) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.formatted
  if b
  then ok false
  else
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.formatted 0#usize
    ok (i = 255#u8)

/-- [graupel::party::{graupel::party::Approval}::formatted]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Approval.impl.formatted
  (self : party.Approval) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.formatted)

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::wipe]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.wipe
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) (i : Std.Usize) :
  Result (party.Batch E Clause0_Block Clause0_Attempt)
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (party.Own E
      Clause0_Block Clause0_Attempt)) self.own i
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) o.y
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let z := deref_mut_back v1
  let v2 := index_mut_back { o with y := z }
  let (o1, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (party.Own E
      Clause0_Block Clause0_Attempt)) v2 i
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) o1.opener
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) v3
  let z1 := deref_mut_back1 v4
  let v5 := index_mut_back1 { o1 with opener := z1 }
  ok { self with own := v5 }

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::spent]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.Batch.spent_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (spent : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spent)
  | some k =>
    if spent
    then
      let spent1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v k
      ok (cont (iter1, spent1))
    else ok (cont (iter1, false))

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::spent]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.Batch.spent_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (spent : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, spent1) => party.Batch.spent_loop.body v iter1 spent1)
    (iter, spent)

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::spent]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.spent
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.used
  party.Batch.spent_loop { start := 0#usize, «end» := i } self.used true

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::rest]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.rest
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) :
  Result (party.Batch E Clause0_Block Clause0_Attempt)
  := do
  let b ← party.Batch.spent engineEngineInst self
  if b
  then let s ← party.Signer.erase self.signer
       ok { self with signer := s }
  else ok self

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::id]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.impl.id
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) :
  Result (Array Std.U8 64#usize)
  := do
  ok self.id

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::all_unused]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.Batch.all_unused_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type}
  (self : party.Batch E Clause0_Block Clause0_Attempt)
  (attempts : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (unused : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unused)
  | some k =>
    if unused
    then
      let i ← Slice.index_usize attempts k
      let i1 ← lift (UScalar.cast .Usize i)
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
          self.used i1
      ok (cont (iter1, ¬ b))
    else ok (cont (iter1, false))

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::all_unused]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.Batch.all_unused_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type}
  (iter : core.ops.range.Range Std.Usize)
  (self : party.Batch E Clause0_Block Clause0_Attempt)
  (attempts : Slice Std.U8) (unused : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, unused1) => party.Batch.all_unused_loop.body self attempts
      iter1 unused1)
    (iter, unused)

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::all_unused]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.all_unused
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt)
  (attempts : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len attempts
  party.Batch.all_unused_loop { start := 0#usize, «end» := i } self attempts
    true

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::refusal]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.refusal
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) (request : Slice Std.U8)
  (approval : party.Approval) :
  Result (Option Abort)
  := do
  let i := Slice.len request
  if i < 64#usize
  then ok (some Abort.WrongBatch)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
        { «end» := 64#usize }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.id ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok (some Abort.WrongBatch)
    else
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 approval.key
          self.signer.key_id
      if b1
      then ok (some Abort.NotApproved)
      else
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8
            approval.signers self.signer.task.signers
        if b2
        then ok (some Abort.NotApproved)
        else
          let b3 ← party.Approval.is_key_file approval
          if b3
          then
            let b4 ← alloc.vec.Vec.is_empty Global self.signer.key_file
            if b4
            then ok (some Abort.NotMarked)
            else
              let b5 ← party.Approval.is_key_file approval
              if b5
              then
                let b6 ←
                  alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8
                    approval.formatted self.signer.key_file
                if b6
                then ok (some Abort.NotApproved)
                else
                  let s2 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      request { start := 64#usize }
                  let i1 := alloc.vec.Vec.len self.used
                  let b7 ← session.valid_request s2 i1
                  if b7
                  then
                    let s3 ←
                      core.slice.index.Slice.index
                        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                        request { start := 64#usize }
                    let b8 ← party.Batch.all_unused engineEngineInst self s3
                    if b8
                    then ok none
                    else ok (some Abort.AttemptUsed)
                  else ok (some Abort.Malformed)
              else
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    request { start := 64#usize }
                let i1 := alloc.vec.Vec.len self.used
                let b6 ← session.valid_request s2 i1
                if b6
                then
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      request { start := 64#usize }
                  let b7 ← party.Batch.all_unused engineEngineInst self s3
                  if b7
                  then ok none
                  else ok (some Abort.AttemptUsed)
                else ok (some Abort.Malformed)
          else
            let b4 ← party.Approval.is_key_file approval
            if b4
            then
              let b5 ←
                alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8
                  approval.formatted self.signer.key_file
              if b5
              then ok (some Abort.NotApproved)
              else
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    request { start := 64#usize }
                let i1 := alloc.vec.Vec.len self.used
                let b6 ← session.valid_request s2 i1
                if b6
                then
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      request { start := 64#usize }
                  let b7 ← party.Batch.all_unused engineEngineInst self s3
                  if b7
                  then ok none
                  else ok (some Abort.AttemptUsed)
                else ok (some Abort.Malformed)
            else
              let s2 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  request { start := 64#usize }
              let i1 := alloc.vec.Vec.len self.used
              let b5 ← session.valid_request s2 i1
              if b5
              then
                let s3 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    request { start := 64#usize }
                let b6 ← party.Batch.all_unused engineEngineInst self s3
                if b6
                then ok none
                else ok (some Abort.AttemptUsed)
              else ok (some Abort.Malformed)

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::key]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.key
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) :
  Result (Array Std.U8 64#usize)
  := do
  ok self.signer.key_id

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::signers]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.signers
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) :
  Result (Slice Std.U8)
  := do
  ok (alloc.vec.Vec.deref self.signer.task.signers)

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::open_w]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.Batch.open_w_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type}
  (v : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (listed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec Bool)
  (openers : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Bool) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, openers))
  | some k =>
    let i ← Slice.index_usize listed k
    let i1 ← lift (UScalar.cast .Usize i)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1
        i1
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) openers
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (party.Own E
        Clause0_Block Clause0_Attempt)) v i1
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) o1.opener
    let s := alloc.vec.Vec.deref v3
    let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
    let openers1 := deref_mut_back v4
    let v5 := index_mut_back true
    ok (cont (iter1, v5, openers1))

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::open_w]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.Batch.open_w_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type}
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (v1 : alloc.vec.Vec Bool) (listed : Slice Std.U8)
  (openers : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Bool) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v2, openers1) => party.Batch.open_w_loop.body v listed iter1
      v2 openers1)
    (iter, v1, openers)

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::open_w]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.open_w
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) (request : Slice Std.U8)
  (approval : party.Approval) :
  Result (core.result.Result ((party.WOpened E Clause0_Block Clause0_Attempt) ×
    (alloc.vec.Vec Std.U8)) (party.Refused E Clause0_Block Clause0_Attempt))
  := do
  let o ← party.Batch.refusal engineEngineInst self request approval
  match o with
  | none =>
    let listed ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := 64#usize }
    let s := alloc.vec.Vec.deref approval.formatted
    let mu ← fips.PublicKey.mu self.signer.key s
    let i := Slice.len listed
    let i1 ← commit.OPENER * i
    let v := alloc.vec.Vec.with_capacity Std.U8 i1
    let openers ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i2 := Slice.len listed
    let (v1, openers1) ←
      party.Batch.open_w_loop { start := 0#usize, «end» := i2 } self.own
        self.used listed openers
    let view ← hash.opening_view self.view listed mu
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) openers1
    let s1 := alloc.vec.Vec.deref v2
    let reply ← party.gated self.signer view listed s1
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 listed
    ok (core.result.Result.Ok
      ({
         batch := { self with used := v1 },
         mu,
         view,
         openers := openers1,
         attempts := v3
       }, reply))
  | some abort => ok (core.result.Result.Err { batch := self, abort })

/-- [graupel::party::numbers]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.numbers_loop.body
  (live : Slice party.Live) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let l ← Slice.index_usize live k
    let i ← lift (UScalar.cast .U8 l.number)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [graupel::party::numbers]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (live : Slice party.Live)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.numbers_loop.body live iter1 out1)
    (iter, out)

/-- [graupel::party::numbers]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.numbers
  (live : Slice party.Live) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len live
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len live
  party.numbers_loop { start := 0#usize, «end» := i1 } live out

/-- [graupel::party::{graupel::party::Signer}::v_share]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Signer.v_share
  {E : Type} (self : party.Signer) (table1 : table.Table E)
  (view : Array Std.U8 64#usize) (live : party.Live)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let z ← sharing.Weighted.phase self.share table1.ring live.statistic
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let phase ← graupel_fhe.opening.Ring.fractions table1.ring s 1#usize
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 118#u8 ]))
  let i ← sampler.BYTES
  let coins ← party.Signer.coins self s1 live.number view (some live.source) i
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let s2 := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) phase
  let s3 := alloc.vec.Vec.deref v2
  let n ← sampler.FLOOD
  let i1 ← session.V_SHARE
  let v3 ← sampler.round_noisily s2 n s3 i1
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v3
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let i2 ← session.V_SHARE
  let s5 ←
    pads.Pads.add self.pads hash.label.PAD_V view live.number (some
      live.source) s4 i2
  let v5 := deref_mut_back1 s5
  let v6 := deref_mut_back v5
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v6
  let s6 := alloc.vec.Vec.deref v7
  let i3 ← session.V_SHARE
  wire.write out s6 i3

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::wipe]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.WOpened.wipe
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.WOpened E Clause0_Block Clause0_Attempt) («at» : Std.Usize) :
  Result (party.WOpened E Clause0_Block Clause0_Attempt)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.attempts «at»
  let i1 ← lift (UScalar.cast .Usize i)
  let b ← party.Batch.wipe engineEngineInst self.batch i1
  ok { self with batch := b }

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::open_one]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.WOpened.open_one
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.WOpened E Clause0_Block Clause0_Attempt)
  (openers : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.attempts «at»
  let i1 ← lift (UScalar.cast .Usize i)
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      session.Prepared) self.batch.public i1
  let i2 := alloc.vec.Vec.len self.attempts
  session.Prepared.open_w p self.batch.signer.task self.batch.id openers i2
    «at»

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::open_all]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.WOpened.open_all_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (b : party.Batch E Clause0_Block Clause0_Attempt) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8) (openers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (opened : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U16)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, opened))
  | some «at» =>
    let w ←
      party.WOpened.open_one engineEngineInst
        { batch := b, mu := a, view := a1, openers := z, attempts := v }
        openers «at»
    let opened1 ← if opened
                  then core.result.Result.is_ok w
                  else ok false
    match w with
    | core.result.Result.Ok w1 =>
      let all1 ← alloc.vec.Vec.push all w1
      ok (cont (iter1, all1, opened1))
    | core.result.Result.Err _ => ok (cont (iter1, all, opened1))

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::open_all]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.WOpened.open_all_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (b : party.Batch E Clause0_Block Clause0_Attempt) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (v : alloc.vec.Vec Std.U8) (openers : Slice Std.U8)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (opened : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U16)) × Bool)
  := do
  loop
    (fun (iter1, all1, opened1) => party.WOpened.open_all_loop.body
      engineEngineInst b a a1 z v openers iter1 all1 opened1)
    (iter, all, opened)

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::open_all]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.WOpened.open_all
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.WOpened E Clause0_Block Clause0_Attempt)
  (openers : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U16)) Abort)
  := do
  let i := alloc.vec.Vec.len self.attempts
  let all := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U16) i
  let i1 := alloc.vec.Vec.len self.attempts
  let (all1, opened) ←
    party.WOpened.open_all_loop engineEngineInst
      { start := 0#usize, «end» := i1 } self.batch self.mu self.view
      self.openers self.attempts openers all true
  if opened
  then ok (core.result.Result.Ok all1)
  else ok (core.result.Result.Err Abort.BadOpening)

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::attempt]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.WOpened.attempt
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.WOpened E Clause0_Block Clause0_Attempt)
  (table1 : table.Table E) (view : Array Std.U8 64#usize) («at» : Std.Usize)
  (w : Slice Std.U16) (message : alloc.vec.Vec Std.U8) :
  Result ((Option party.Live) × (alloc.vec.Vec Std.U8))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.attempts «at»
  let i1 ← lift (UScalar.cast .Usize i)
  let o ← pick.pick self.batch.offsets self.mu w
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (party.Own E
        Clause0_Block Clause0_Attempt)) self.batch.own i1
    let a ← pick.autocorrelation val.c
    let statistic ←
      engineEngineInst.statistic table1.engine o1.ciphertexts val.c a
    let source ← engine.ciphertext_hash table1.ring statistic
    let message1 ←
      party.Signer.v_share self.batch.signer table1 view
        { number := i1, pick := val, statistic, source } message
    ok (some { number := i1, pick := val, statistic, source }, message1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        party.Live residual
    ok (o1, message)

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::share_statistic]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.WOpened.share_statistic_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (table1 : table.Table E)
  (opened : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (view : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : party.WOpened E Clause0_Block Clause0_Attempt)
  (live : alloc.vec.Vec party.Live) (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (party.WOpened E
    Clause0_Block Clause0_Attempt) × (alloc.vec.Vec party.Live) ×
    (alloc.vec.Vec Std.U8)) ((party.WOpened E Clause0_Block Clause0_Attempt) ×
    (alloc.vec.Vec party.Live) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, live, message))
  | some «at» =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) opened «at»
    let s := alloc.vec.Vec.deref v
    let (o1, message1) ←
      party.WOpened.attempt engineEngineInst self table1 view «at» s message
    match o1 with
    | none =>
      let self1 ← party.WOpened.wipe engineEngineInst self «at»
      ok (cont (iter1, self1, live, message1))
    | some attempt =>
      let live1 ← alloc.vec.Vec.push live attempt
      ok (cont (iter1, self, live1, message1))

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::share_statistic]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.WOpened.share_statistic_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (self : party.WOpened E Clause0_Block Clause0_Attempt)
  (table1 : table.Table E) (opened : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (view : Array Std.U8 64#usize) (live : alloc.vec.Vec party.Live)
  (message : alloc.vec.Vec Std.U8) :
  Result ((party.WOpened E Clause0_Block Clause0_Attempt) × (alloc.vec.Vec
    party.Live) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, live1, message1) =>
      party.WOpened.share_statistic_loop.body engineEngineInst table1 opened
      view iter1 self1 live1 message1)
    (iter, self, live, message)

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::share_statistic]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.WOpened.share_statistic
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.WOpened E Clause0_Block Clause0_Attempt)
  (table1 : table.Table E) (openers : Slice Std.U8) :
  Result (core.result.Result ((party.StatisticShared E Clause0_Block
    Clause0_Attempt) × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← party.Signer.check_table self.batch.signer table1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.openers
    let s := alloc.vec.Vec.deref v
    let r1 ← party.Signer.check_list self.batch.signer openers s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← party.WOpened.open_all engineEngineInst self openers
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref self.attempts
        let s2 := alloc.vec.Vec.deref self.batch.signer.task.signers
        let view ← hash.view_openers self.view s1 s2 openers
        let i := alloc.vec.Vec.len self.attempts
        let (self1, live, message) ←
          party.WOpened.share_statistic_loop engineEngineInst
            { start := 0#usize, «end» := i } self table1 val view
            (alloc.vec.Vec.new party.Live) (alloc.vec.Vec.new Std.U8)
        ok (core.result.Result.Ok ({ batch := self1.batch, view, live },
          message))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((party.StatisticShared E Clause0_Block Clause0_Attempt) ×
          (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((party.StatisticShared E Clause0_Block Clause0_Attempt) ×
        (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((party.StatisticShared E Clause0_Block Clause0_Attempt) × (alloc.vec.Vec
      Std.U8)) (core.convert.FromSame Abort) residual

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::abandon]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.WOpened.abandon_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (self : party.WOpened E Clause0_Block Clause0_Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (party.WOpened E
    Clause0_Block Clause0_Attempt)) (party.WOpened E Clause0_Block
    Clause0_Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some «at» =>
    let self1 ← party.WOpened.wipe engineEngineInst self «at»
    ok (cont (iter1, self1))

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::abandon]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.WOpened.abandon_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (self : party.WOpened E Clause0_Block Clause0_Attempt) :
  Result (party.WOpened E Clause0_Block Clause0_Attempt)
  := do
  loop
    (fun (iter1, self1) => party.WOpened.abandon_loop.body engineEngineInst
      iter1 self1)
    (iter, self)

/-- [graupel::party::{graupel::party::WOpened<E, Clause0_Block, Clause0_Attempt>}::abandon]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.WOpened.abandon
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.WOpened E Clause0_Block Clause0_Attempt) :
  Result (party.Batch E Clause0_Block Clause0_Attempt)
  := do
  let i := alloc.vec.Vec.len self.attempts
  let self1 ←
    party.WOpened.abandon_loop engineEngineInst
      { start := 0#usize, «end» := i } self
  party.Batch.rest engineEngineInst self1.batch

/-- [graupel::party::add_nonce]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.add_nonce_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (raised : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done raised)
  | some k =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) raised
    let i ← Slice.index_usize y k
    let i1 ← i <<< session.GUARD
    let v1 ← alloc.vec.Vec.push v i1
    let raised1 := deref_mut_back v1
    ok (cont (iter1, raised1))

/-- [graupel::party::add_nonce]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.add_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U64)
  (raised : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, raised1) => party.add_nonce_loop.body y iter1 raised1)
    (iter, raised)

/-- [graupel::party::add_nonce]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.add_nonce
  (z : Slice Std.U64) (y : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len y
  let v := alloc.vec.Vec.with_capacity Std.U64 i
  let raised ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len y
  let raised1 ← party.add_nonce_loop { start := 0#usize, «end» := i1 } y raised
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) raised1
  let s := alloc.vec.Vec.deref v1
  let i2 ← session.Z_SHARE
  arith.add_all z s i2

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::lock_products]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.lock_products
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) (table1 : table.Table E)
  (live : party.Live) (v : Std.U64) :
  Result (Array graupel_fhe.opening.Ciphertext 5#usize)
  := do
  let delta ← lock.difference table1.ring live.statistic v
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (party.Own E
      Clause0_Block Clause0_Attempt)) self.own live.number
  let a ← gate.refused_cells v
  let reject ← engineEngineInst.reject_bit table1.engine o.ciphertexts a
  let b ← sharing.Weighted.impl.first self.signer.share
  engineEngineInst.lock_products table1.engine delta reject b

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::lock_share]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.lock_share
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) (table1 : table.Table E)
  (view : Array Std.U8 64#usize) (live : party.Live) (v : Std.U64)
  (products : Array graupel_fhe.opening.Ciphertext 5#usize)
  (source : Array Std.U8 64#usize) (unlock_key : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.signer.task.signers
  let layout ← lock.Layout.of i
  let lambda ←
    lock.share table1.ring self.signer.share products
      {
        batch := self.id,
        attempt := live.number,
        c_tilde := live.pick.c_tilde,
        v
      } layout.count
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 111#u8, 99#u8, 107#u8 ]))
  let i1 ← sampler.BYTES
  let i2 ← i1 * layout.count
  let coins ←
    party.Signer.coins self.signer s live.number view (some source) i2
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let s1 := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) lambda
  let s2 := alloc.vec.Vec.deref v2
  let n ← sampler.LOCK_NOISE
  let i3 ← lock.MODULUS
  let x ← sampler.round_noisily s1 n s2 i3
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s4 ← lock.Layout.add_key layout self.signer.place unlock_key s3
  let v4 := deref_mut_back1 s4
  let x1 := deref_mut_back v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let i4 ← lock.MODULUS
  let s6 ←
    pads.Pads.add self.signer.pads hash.label.PAD_LOCK view live.number (some
      source) s5 i4
  let v6 := deref_mut_back3 s6
  let x2 := deref_mut_back2 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x2
  let s7 := alloc.vec.Vec.deref v7
  let i5 ← lock.MODULUS
  wire.write out s7 i5

/-- [graupel::party::{graupel::party::Batch<E, Clause0_Block, Clause0_Attempt>}::z_share]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.Batch.z_share
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.Batch E Clause0_Block Clause0_Attempt) (table1 : table.Table E)
  (view : Array Std.U8 64#usize) (live : party.Live)
  (unlock_key : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let product ←
    graupel_fhe.opening.Ring.times_x table1.ring live.pick.c table1.signing_row
  let z ← sharing.Weighted.phase self.signer.share table1.ring product
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let i ← fips.LEN_L
  let phase ← graupel_fhe.opening.Ring.fractions table1.ring s i
  let source ← engine.ciphertext_hash table1.ring product
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 122#u8 ]))
  let i1 ← sampler.BYTES
  let i2 ← fips.LEN_L
  let i3 ← i1 * i2
  let coins ←
    party.Signer.coins self.signer s1 live.number view (some source) i3
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let s2 := alloc.vec.Vec.deref v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes)) phase
  let s3 := alloc.vec.Vec.deref v2
  let n ← sampler.FLOOD
  let i4 ← session.Z_SHARE
  let z1 ← sampler.round_noisily s2 n s3 i4
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z1
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (party.Own E
      Clause0_Block Clause0_Attempt)) self.own live.number
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) o.y
  let s5 := alloc.vec.Vec.deref v4
  let s6 ← party.add_nonce s4 s5
  let v5 := deref_mut_back1 s6
  let z2 := deref_mut_back v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z2
  let (s7, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
  let i5 ← session.Z_SHARE
  let s8 ←
    pads.Pads.add self.signer.pads hash.label.PAD_Z view live.number (some
      source) s7 i5
  let v7 := deref_mut_back3 s8
  let z3 := deref_mut_back2 v7
  let (v8, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z3
  let (s9, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v8)
  let z4 ← session.z_mask self.id live.number self.signer.party unlock_key
  let v9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z4
  let s10 := alloc.vec.Vec.deref v9
  let i6 ← session.Z_SHARE
  let s11 ← arith.add_all s9 s10 i6
  let v10 := deref_mut_back5 s11
  let z5 := deref_mut_back4 v10
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z5
  let s12 := alloc.vec.Vec.deref v11
  let i7 ← session.Z_SHARE
  wire.write out s12 i7

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::respond]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.StatisticShared.respond_loop0.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt) (s : party.Signer)
  (o : pick.Offsets) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec session.Prepared)
  (v1 : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec party.Live)
  (table1 : table.Table E) (returned : alloc.vec.Vec Std.U64)
  (view : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (message : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done message)
  | some k =>
    let live ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Live) v3
        k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        returned k
    let products ←
      party.Batch.lock_products engineEngineInst
        {
          signer := s,
          offsets := o,
          id := a,
          view := a1,
          «public» := v,
          own := v1,
          used := v2
        } table1 live i
    let source ← engine.lock_hash table1.ring live.source products
    let s1 ←
      lift (Array.to_slice
        (Array.make 6#usize [ 117#u8, 110#u8, 108#u8, 111#u8, 99#u8, 107#u8 ]))
    let unlock_key ←
      party.Signer.coins s s1 live.number view (some source) lock.UNLOCK_KEY
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        returned k
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) unlock_key
    let s2 := alloc.vec.Vec.deref v4
    let message1 ←
      party.Batch.lock_share engineEngineInst
        {
          signer := s,
          offsets := o,
          id := a,
          view := a1,
          «public» := v,
          own := v1,
          used := v2
        } table1 view live i1 products source s2 message
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) unlock_key
    let s3 := alloc.vec.Vec.deref v5
    let message2 ←
      party.Batch.z_share engineEngineInst
        {
          signer := s,
          offsets := o,
          id := a,
          view := a1,
          «public» := v,
          own := v1,
          used := v2
        } table1 view live s3 message1
    ok (cont (iter1, message2))

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::respond]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.StatisticShared.respond_loop0
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize) (s : party.Signer) (o : pick.Offsets)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec session.Prepared)
  (v1 : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt))
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec party.Live)
  (table1 : table.Table E) (returned : alloc.vec.Vec Std.U64)
  (view : Array Std.U8 64#usize) (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message1) => party.StatisticShared.respond_loop0.body
      engineEngineInst s o a a1 v v1 v2 v3 table1 returned view iter1 message1)
    (iter, message)

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::respond]: loop body 1:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.StatisticShared.respond_loop1.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (v : alloc.vec.Vec party.Live) (iter : core.ops.range.Range Std.Usize)
  (b : party.Batch E Clause0_Block Clause0_Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (party.Batch E
    Clause0_Block Clause0_Attempt)) (party.Batch E Clause0_Block
    Clause0_Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Live) v
        k
    let b1 ← party.Batch.wipe engineEngineInst b l.number
    ok (cont (iter1, b1))

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::respond]: loop 1:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.StatisticShared.respond_loop1
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (b : party.Batch E Clause0_Block Clause0_Attempt)
  (v : alloc.vec.Vec party.Live) :
  Result (party.Batch E Clause0_Block Clause0_Attempt)
  := do
  loop
    (fun (iter1, b1) => party.StatisticShared.respond_loop1.body
      engineEngineInst v iter1 b1)
    (iter, b)

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::respond]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.StatisticShared.respond
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.StatisticShared E Clause0_Block Clause0_Attempt)
  (table1 : table.Table E) (reply : Slice Std.U8) :
  Result (core.result.Result ((party.Batch E Clause0_Block Clause0_Attempt) ×
    (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← party.Signer.check_table self.batch.signer table1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len self.live
    let r1 ← session.read_values reply i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self.live
      let v ← party.numbers s
      let s1 := alloc.vec.Vec.deref v
      let view ← hash.view_values self.view s1 reply
      let i1 := alloc.vec.Vec.len self.live
      let message ←
        party.StatisticShared.respond_loop0 engineEngineInst
          { start := 0#usize, «end» := i1 } self.batch.signer
          self.batch.offsets self.batch.id self.batch.view self.batch.public
          self.batch.own self.batch.used self.live table1 val view
          (alloc.vec.Vec.new Std.U8)
      let i2 := alloc.vec.Vec.len self.live
      let b ←
        party.StatisticShared.respond_loop1 engineEngineInst
          { start := 0#usize, «end» := i2 } self.batch self.live
      let b1 ← party.Batch.rest engineEngineInst b
      ok (core.result.Result.Ok (b1, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((party.Batch E Clause0_Block Clause0_Attempt) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((party.Batch E Clause0_Block Clause0_Attempt) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::abandon]: loop body 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop_body]
def _root_.graupel.party.StatisticShared.abandon_loop.body
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (v : alloc.vec.Vec party.Live) (iter : core.ops.range.Range Std.Usize)
  (b : party.Batch E Clause0_Block Clause0_Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (party.Batch E
    Clause0_Block Clause0_Attempt)) (party.Batch E Clause0_Block
    Clause0_Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some k =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Live) v
        k
    let b1 ← party.Batch.wipe engineEngineInst b l.number
    ok (cont (iter1, b1))

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::abandon]: loop 0:
    Source: 'graupel/core/src/party.rs' -/
@[rust_loop]
def _root_.graupel.party.StatisticShared.abandon_loop
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (iter : core.ops.range.Range Std.Usize)
  (b : party.Batch E Clause0_Block Clause0_Attempt)
  (v : alloc.vec.Vec party.Live) :
  Result (party.Batch E Clause0_Block Clause0_Attempt)
  := do
  loop
    (fun (iter1, b1) => party.StatisticShared.abandon_loop.body
      engineEngineInst v iter1 b1)
    (iter, b)

/-- [graupel::party::{graupel::party::StatisticShared<E, Clause0_Block, Clause0_Attempt>}::abandon]:
    Source: 'graupel/core/src/party.rs' -/
def _root_.graupel.party.StatisticShared.abandon
  {E : Type} {Clause0_Block : Type} {Clause0_Attempt : Type} (engineEngineInst
  : engine.Engine E Clause0_Block Clause0_Attempt)
  (self : party.StatisticShared E Clause0_Block Clause0_Attempt) :
  Result (party.Batch E Clause0_Block Clause0_Attempt)
  := do
  let i := alloc.vec.Vec.len self.live
  let b ←
    party.StatisticShared.abandon_loop engineEngineInst
      { start := 0#usize, «end» := i } self.batch self.live
  party.Batch.rest engineEngineInst b

end graupel
