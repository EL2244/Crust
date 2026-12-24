-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Commit
import Rust.Graupel.Funs.CoreSrcSliceCmp
import Rust.Graupel.Funs.Fips
import Rust.Graupel.Funs.Gate
import Rust.Graupel.Funs.Key
import Rust.Graupel.Funs.Lock
import Rust.Graupel.Funs.Pick
import Rust.Graupel.Funs.Wire
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::session::rising]: loop body 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.rising_loop.body
  (numbers : Slice Std.U8) (most : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rises : Bool) (floor : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rises)
  | some k =>
    let (iter2, rises1) ←
      if rises
      then
        do
        let i ← Slice.index_usize numbers k
        let i1 ← lift (UScalar.cast .Usize i)
        let b : Bool ←
          if floor <= i1
          then
            do
            let i2 ← Slice.index_usize numbers k
            let i3 ← lift (UScalar.cast .Usize i2)
            ok (i3 <= most)
          else ok false
        ok (iter1, b)
      else ok (iter1, false)
    let i ← Slice.index_usize numbers k
    let i1 ← lift (UScalar.cast .Usize i)
    let floor1 ← i1 + 1#usize
    ok (cont (iter2, rises1, floor1))

/-- [graupel::session::rising]: loop 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.rising_loop
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.U8)
  (most : Std.Usize) (rises : Bool) (floor : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, rises1, floor1) => session.rising_loop.body numbers most iter1
      rises1 floor1)
    (iter, rises, floor)

/-- [graupel::session::rising]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.rising
  (numbers : Slice Std.U8) (least : Std.Usize) (most : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len numbers
  session.rising_loop { start := 0#usize, «end» := i } numbers most true least

/-- [graupel::session::MAX_BLOCKS]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.graupel.session.MAX_BLOCKS : Std.Usize := 8#usize

/-- [graupel::session::{graupel::session::Task}::decode]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.Task.decode
  (key1 : key.GroupKey) (bytes : Slice Std.U8) :
  Result (core.result.Result session.Task Abort)
  := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .Usize key1.threshold)
  let i2 ← 65#usize + i1
  if i < i2
  then ok (core.result.Result.Err Abort.BadTask)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 64#usize }
    let a ← key.GroupKey.id key1
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s s1
    if b
    then ok (core.result.Result.Err Abort.BadTask)
    else
      let i3 ← Slice.index_usize bytes 64#usize
      let blocks ← lift (UScalar.cast .Usize i3)
      let signers ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
          { start := 65#usize }
      if blocks < 1#usize
      then ok (core.result.Result.Err Abort.BadTask)
      else
        if blocks > session.MAX_BLOCKS
        then ok (core.result.Result.Err Abort.BadTask)
        else
          let i4 ← lift (UScalar.cast .Usize key1.parties)
          let b1 ← session.rising signers 1#usize i4
          if b1
          then
            let a1 ← hash.task bytes
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
            ok (core.result.Result.Ok { id := a1, blocks, signers := v })
          else ok (core.result.Result.Err Abort.BadTask)

/-- [graupel::session::{graupel::session::Task}::encode]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.Task.encode
  (key1 : key.GroupKey) (blocks : Std.U8) (signers : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← key.GroupKey.id key1
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let out1 ← alloc.vec.Vec.push out blocks
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 signers

/-- [graupel::session::{graupel::session::Task}::coin]: loop body 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.Task.coin_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (commitments : Slice Std.U8) (openers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (opened : Bool)
  (pieces : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U8)) (Bool × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (opened, pieces))
  | some place =>
    let party1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        place
    let opener ← wire.piece openers commit.OPENER place
    let opened1 : Bool ←
      if opened
      then
        do
        let a1 ← hash.commit_coin a party1 opener
        let s ← wire.piece commitments commit.COMMITMENT place
        let r ← commit.check a1 s
        core.result.Result.is_ok r
      else ok false
    let a1 ← hash.coin_piece a party1 opener
    let s ← lift (Array.to_slice a1)
    let pieces1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pieces s
    ok (cont (iter1, opened1, pieces1))

/-- [graupel::session::{graupel::session::Task}::coin]: loop 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.Task.coin_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (commitments : Slice Std.U8)
  (openers : Slice Std.U8) (opened : Bool) (pieces : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, opened1, pieces1) => session.Task.coin_loop.body a v
      commitments openers iter1 opened1 pieces1)
    (iter, opened, pieces)

/-- [graupel::session::{graupel::session::Task}::coin]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.Task.coin
  (self : session.Task) (commitments : Slice Std.U8) (openers : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let i := Slice.len commitments
  let i1 := alloc.vec.Vec.len self.signers
  let i2 ← commit.COMMITMENT * i1
  if i != i2
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i3 := Slice.len openers
    let i4 := alloc.vec.Vec.len self.signers
    let i5 ← commit.OPENER * i4
    if i3 != i5
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i6 := alloc.vec.Vec.len self.signers
      let i7 ← 64#usize * i6
      let pieces := alloc.vec.Vec.with_capacity Std.U8 i7
      let i8 := alloc.vec.Vec.len self.signers
      let (opened, pieces1) ←
        session.Task.coin_loop { start := 0#usize, «end» := i8 } self.id
          self.signers commitments openers true pieces
      if opened
      then
        let s := alloc.vec.Vec.deref self.signers
        let s1 := alloc.vec.Vec.deref pieces1
        let a ← hash.coin self.id s commitments s1
        ok (core.result.Result.Ok a)
      else ok (core.result.Result.Err Abort.BadOpening)

/-- [graupel::session::{graupel::session::Task}::attempts]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.Task.attempts (self : session.Task) : Result Std.Usize := do
  graupel_fhe.generator.ATTEMPTS * self.blocks

/-- [graupel::session::W_BYTES]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.graupel.session.W_BYTES : Result Std.Usize := do
  let i ← fips.LEN_K
  let i1 ← pick.ROUNDED
  wire.length i i1

/-- [graupel::session::prefixed]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.prefixed
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len context
  let i1 ← 2#usize + i
  let i2 := Slice.len message
  let i3 ← i1 + i2
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let out1 ← alloc.vec.Vec.push out 0#u8
  let i4 := Slice.len context
  let i5 ← lift (UScalar.cast .U8 i4)
  let out2 ← alloc.vec.Vec.push out1 i5
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 context
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 message

/-- [graupel::session::formatted]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.formatted
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else let v ← session.prefixed context message
       ok (core.result.Result.Ok v)

/-- [graupel::session::valid_request]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.valid_request
  (attempts : Slice Std.U8) (size : Std.Usize) : Result Bool := do
  let b ← core.slice.Slice.is_empty attempts
  if b
  then ok false
  else let i ← size - 1#usize
       session.rising attempts 0#usize i

/-- [graupel::session::key_file_form]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.key_file_form
  (report : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 65#usize
  let out1 ← alloc.vec.Vec.push out 255#u8
  let a ← hash.report report
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [graupel::session::uncover]: loop body 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.uncover_loop.body
  (stream : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (w : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i ← Slice.index_usize w k
    let i1 ← Slice.index_usize stream k
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← lift (core.num.U16.wrapping_sub i i2)
    let s ← Slice.update w k i3
    ok (cont (iter1, s))

/-- [graupel::session::uncover]: loop 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.uncover_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U16)
  (stream : Slice Std.U64) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, w1) => session.uncover_loop.body stream iter1 w1)
    (iter, w)

/-- [graupel::session::uncover]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.uncover
  (w : Slice Std.U16) (stream : Slice Std.U64) : Result (Slice Std.U16) := do
  let i := Slice.len w
  session.uncover_loop { start := 0#usize, «end» := i } w stream

/-- [graupel::session::{graupel::session::Prepared}::open_w]: loop body 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.Prepared.open_w_loop0.body
  (self : session.Prepared) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (session.Prepared × (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, w))
  | some k =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) self.sum
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v k
    let i1 ← lift (UScalar.cast .U16 i)
    let w1 ← alloc.vec.Vec.push w i1
    ok (cont (iter1, w1))

/-- [graupel::session::{graupel::session::Prepared}::open_w]: loop 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.Prepared.open_w_loop0
  (iter : core.ops.range.Range Std.Usize) (self : session.Prepared)
  (w : alloc.vec.Vec Std.U16) :
  Result (session.Prepared × (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, w1) => session.Prepared.open_w_loop0.body self iter1 w1)
    (iter, w)

/-- [graupel::session::{graupel::session::Prepared}::open_w]: loop body 1:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.Prepared.open_w_loop1.body
  (self : session.Prepared) (v : alloc.vec.Vec Std.U8)
  (batch : Array Std.U8 64#usize) (openers : Slice Std.U8) (count : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec Std.U16) (opened : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Bool) ((alloc.vec.Vec Std.U16) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, opened))
  | some place =>
    let party1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        place
    let i ← count * place
    let i1 ← i + «at»
    let opener ← wire.piece openers commit.OPENER i1
    let (due, «hiding») ← hash.commit_w batch self.number party1 opener
    let opened1 : Bool ←
      if opened
      then
        do
        let s := alloc.vec.Vec.deref self.commitments
        let s1 ← wire.piece s commit.COMMITMENT place
        let r ← commit.check due s1
        core.result.Result.is_ok r
      else ok false
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) «hiding»
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← session.uncover s s1
    let w1 := deref_mut_back s2
    ok (cont (iter1, w1, opened1))

/-- [graupel::session::{graupel::session::Prepared}::open_w]: loop 1:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.Prepared.open_w_loop1
  (iter : core.ops.range.Range Std.Usize) (self : session.Prepared)
  (v : alloc.vec.Vec Std.U8) (batch : Array Std.U8 64#usize)
  (openers : Slice Std.U8) (count : Std.Usize) («at» : Std.Usize)
  (w : alloc.vec.Vec Std.U16) (opened : Bool) :
  Result ((alloc.vec.Vec Std.U16) × Bool)
  := do
  loop
    (fun (iter1, w1, opened1) => session.Prepared.open_w_loop1.body self v
      batch openers count «at» iter1 w1 opened1)
    (iter, w, opened)

/-- [graupel::session::{graupel::session::Prepared}::open_w]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.Prepared.open_w
  (self : session.Prepared) (task : session.Task)
  (batch : Array Std.U8 64#usize) (openers : Slice Std.U8) (count : Std.Usize)
  («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let i ← fips.LEN_K
  let w := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← fips.LEN_K
  let (self1, w1) ←
    session.Prepared.open_w_loop0 { start := 0#usize, «end» := i1 } self w
  let i2 := alloc.vec.Vec.len task.signers
  let (w2, opened) ←
    session.Prepared.open_w_loop1 { start := 0#usize, «end» := i2 } self1
      task.signers batch openers count «at» w1 true
  if opened
  then ok (core.result.Result.Ok w2)
  else ok (core.result.Result.Err Abort.BadOpening)

/-- [graupel::session::{graupel::session::Prepared}::read]: loop body 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.Prepared.read_loop.body
  (reply : Slice Std.U8) (i : Std.Usize) (attempts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (commitments : alloc.vec.Vec Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done commitments)
  | some place =>
    let i1 ← attempts * place
    let i2 ← i1 + i
    let s ← wire.piece reply commit.COMMITMENT i2
    let commitments1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 commitments s
    ok (cont (iter1, commitments1))

/-- [graupel::session::{graupel::session::Prepared}::read]: loop 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.Prepared.read_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (i : Std.Usize) (attempts : Std.Usize) (commitments : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, commitments1) => session.Prepared.read_loop.body reply i
      attempts iter1 commitments1)
    (iter, commitments)

/-- [graupel::session::{graupel::session::Prepared}::read]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.Prepared.read
  (task : session.Task) (reply : Slice Std.U8) (i : Std.Usize) :
  Result (core.result.Result session.Prepared Abort)
  := do
  let signers := alloc.vec.Vec.len task.signers
  let attempts ← session.Task.attempts task
  let i1 := Slice.len reply
  let i2 ← commit.COMMITMENT * signers
  let i3 ← session.W_BYTES
  let i4 ← i2 + i3
  let i5 ← attempts * i4
  if i1 != i5
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i6 ← commit.COMMITMENT * signers
    let commitments := alloc.vec.Vec.with_capacity Std.U8 i6
    let commitments1 ←
      session.Prepared.read_loop { start := 0#usize, «end» := signers } reply i
        attempts commitments
    let i7 ← commit.COMMITMENT * signers
    let i8 ← i7 * attempts
    let sums ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := i8 }
    let i9 ← session.W_BYTES
    let s ← wire.piece sums i9 i
    let i10 ← fips.LEN_K
    let i11 ← pick.ROUNDED
    let r ← wire.read s i10 i11
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok
        { number := i, commitments := commitments1, sum := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Prepared (core.convert.FromSame Abort) residual

/-- [graupel::session::V_BYTES]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.graupel.session.V_BYTES : Result Std.Usize := do
  let i ← gate.P4
  wire.length 1#usize i

/-- [graupel::session::GUARD]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible] def _root_.graupel.session.GUARD : Std.U32 := 8#u32

/-- [graupel::session::V_SHARE]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.graupel.session.V_SHARE : Result Std.U64 := do let i ← gate.P4
                                                          i <<< session.GUARD

/-- [graupel::session::V_SHARE_BYTES]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.graupel.session.V_SHARE_BYTES : Result Std.Usize := do
  let i ← session.V_SHARE
  wire.length 1#usize i

/-- [graupel::session::lock_bytes]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.lock_bytes (signers : Std.Usize) : Result Std.Usize := do
  let l ← lock.Layout.of signers
  let i ← lock.MODULUS
  wire.length l.count i

/-- [graupel::session::Z_SHARE]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.graupel.session.Z_SHARE : Result Std.U64 := do let i ← fips.Q
                                                          i <<< session.GUARD

/-- [graupel::session::Z_BYTES]
    Source: 'graupel/core/src/session.rs' -/
@[global_simps, irreducible]
def _root_.graupel.session.Z_BYTES : Result Std.Usize := do
  let i ← fips.LEN_L
  let i1 ← session.Z_SHARE
  wire.length i i1

/-- [graupel::session::z_mask]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.z_mask
  (batch : Array Std.U8 64#usize) (attempt : Std.Usize) (party1 : Std.U8)
  (unlock_key : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let i ← session.Z_SHARE
  hash.mask_z batch attempt party1 unlock_key i

/-- [graupel::session::read_values]: loop body 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop_body]
def _root_.graupel.session.read_values_loop.body
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U64) (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, read))
  | some k =>
    let i ← session.V_BYTES
    let s ← wire.piece reply i k
    let i1 ← gate.P4
    let r ← wire.read s 1#usize i1
    match r with
    | core.result.Result.Ok value =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) value
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
          0#usize
      let values1 ← alloc.vec.Vec.push values i2
      ok (cont (iter1, values1, read))
    | core.result.Result.Err _ => ok (cont (iter1, values, false))

/-- [graupel::session::read_values]: loop 0:
    Source: 'graupel/core/src/session.rs' -/
@[rust_loop]
def _root_.graupel.session.read_values_loop
  (iter : core.ops.range.Range Std.Usize) (reply : Slice Std.U8)
  (values : alloc.vec.Vec Std.U64) (read : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, values1, read1) => session.read_values_loop.body reply iter1
      values1 read1)
    (iter, values, read)

/-- [graupel::session::read_values]:
    Source: 'graupel/core/src/session.rs' -/
def _root_.graupel.session.read_values
  (reply : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let i := Slice.len reply
  let i1 ← session.V_BYTES
  let i2 ← i1 * count
  if i != i2
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let values := alloc.vec.Vec.with_capacity Std.U64 count
    let (values1, read) ←
      session.read_values_loop { start := 0#usize, «end» := count } reply
        values true
    if read
    then ok (core.result.Result.Ok values1)
    else ok (core.result.Result.Err Abort.Malformed)

end graupel
