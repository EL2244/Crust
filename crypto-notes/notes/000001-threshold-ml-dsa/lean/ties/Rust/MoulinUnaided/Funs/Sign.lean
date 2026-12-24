-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.AllocSrcVecMod
import Rust.MoulinUnaided.Funs.Binding
import Rust.MoulinUnaided.Funs.Online
import Rust.MoulinUnaided.Funs.Share
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::sign::formatted]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.formatted
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok none
  else
    let i1 := Slice.len context
    let i2 ← lift (UScalar.cast .U8 i1)
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u8, i2 ] : Array Std.U8
        2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret context
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 message
    ok (some ret2)

/-- [moulin_unaided::sign::HASHES]
    Source: 'moulin/unaided/src/sign.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.sign.HASHES : Array Std.U8 10#usize :=
  Array.make 10#usize [
    6#u8, 9#u8, 96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 2#u8
    ]

/-- [moulin_unaided::sign::strong]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.strong (named : Slice Std.U8) : Result Bool := do
  let i := Slice.len named
  if i < 11#usize
  then ok false
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) named
        { «end» := 10#usize }
    let s1 ← lift (Array.to_slice sign.HASHES)
    let b ← moulin_mpc.channel.same s s1
    if b
    then
      let id ← Slice.index_usize named 10#usize
      let i1 := Slice.len named
      let size ← i1 - 11#usize
      if size = 48#usize
      then
        if id = 2#u8
        then ok true
        else
          if id = 9#u8
          then ok true
          else
            if size = 64#usize
            then
              if id = 3#u8
              then ok true
              else if id = 10#u8
                   then ok true
                   else ok (id = 12#u8)
            else ok false
      else
        if size = 64#usize
        then
          if id = 3#u8
          then ok true
          else if id = 10#u8
               then ok true
               else ok (id = 12#u8)
        else ok false
    else ok false

/-- [moulin_unaided::sign::framed]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.framed (message : Slice Std.U8) : Result Bool := do
  let i := Slice.len message
  if i < 2#usize
  then ok false
  else
    let i1 ← Slice.index_usize message 0#usize
    if i1 > 1#u8
    then ok false
    else
      let i2 := Slice.len message
      let i3 ← i2 - 2#usize
      let i4 ← Slice.index_usize message 1#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      if i3 < i5
      then ok false
      else
        let i6 ← Slice.index_usize message 0#usize
        if i6 = 0#u8
        then ok true
        else
          let i7 ← Slice.index_usize message 1#usize
          let i8 ← lift (UScalar.cast .Usize i7)
          let i9 ← 2#usize + i8
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
              { start := i9 }
          sign.strong s

/-- [moulin_unaided::sign::reversed]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.reversed_loop.body
  {T : Type} (values : alloc.vec.Vec T) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((alloc.vec.Vec T) × (alloc.vec.Vec T)) (alloc.vec.Vec
    T))
  := do
  let (o, values1) ← alloc.vec.Vec.pop Global values
  match o with
  | none => ok (done out)
  | some value =>
    let out1 ← alloc.vec.Vec.push out value
    ok (cont (values1, out1))

/-- [moulin_unaided::sign::reversed]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.reversed_loop
  {T : Type} (values : alloc.vec.Vec T) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (values1, out1) => sign.reversed_loop.body values1 out1)
    (values, out)

/-- [moulin_unaided::sign::reversed]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.reversed
  {T : Type} (values : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := do
  let i := alloc.vec.Vec.len values
  let out := alloc.vec.Vec.with_capacity T i
  sign.reversed_loop values out

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::key_file]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.impl.key_file
  (self : sign.Prepared) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.key_file)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::sid]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.sid
  (self : sign.Prepared) : Result (Array Std.U8 64#usize) := do
  ok self.channel.sid

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::signers]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.signers (self : sign.Prepared) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.channel.parties.signers)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::is_left]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.is_left
  (self : sign.Prepared) (number : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.attempts
  if number < i
  then
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        online.Attempt)) self.attempts number
    ok (core.option.Option.is_some o)
  else ok false

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::left]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Prepared.left_loop.body
  (c : moulin_mpc.channel.Channel) (l : online.Loaded)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Option online.Attempt))
  (iter : core.ops.range.Range Std.Usize) (left : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some number =>
    let b ←
      sign.Prepared.is_left
        {
          channel := c,
          loaded := l,
          key_share := s,
          key_file := v,
          attempts := v1
        } number
    if b
    then
      let i ← lift (UScalar.cast .U8 number)
      let left1 ← alloc.vec.Vec.push left i
      ok (cont (iter1, left1))
    else ok (cont (iter1, left))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::left]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Prepared.left_loop
  (iter : core.ops.range.Range Std.Usize) (c : moulin_mpc.channel.Channel)
  (l : online.Loaded)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (Option online.Attempt))
  (left : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, left1) => sign.Prepared.left_loop.body c l s v v1 iter1 left1)
    (iter, left)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::left]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.left
  (self : sign.Prepared) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.attempts
  sign.Prepared.left_loop { start := 0#usize, «end» := i } self.channel
    self.loaded self.key_share self.key_file self.attempts (alloc.vec.Vec.new
    Std.U8)

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::coordinator_result]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.coordinator_result
  (self : sign.Signing) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    moulin_mpc.error.Abort) × sign.Signing)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
      Std.U8)) self.signatures
  ok (core.result.Result.Ok v, { self with signatures := v1 })

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::party_result]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.party_result
  (self : sign.Signing) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × sign.Signing)
  := do
  ok (core.result.Result.Ok (), self)

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::hand_out]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.hand_out
  (self : sign.Signing) (s : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  ok (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::assemble]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.assemble
  (self : sign.Signing) (k : Std.Usize) (loaded : online.Loaded)
  (sums : Slice moulin_core.field.Fp) :
  Result sign.Signing
  := do
  let z := Array.repeat 1280#usize moulin_core.field.Fp.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut z)
  let i ← moulin_core.fips.LEN_L
  let i1 ← i * k
  let i2 ← k + 1#usize
  let i3 ← moulin_core.fips.LEN_L
  let i4 ← i3 * i2
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) sums { start := i1, «end» := i4 }
  let s2 ←
    core.slice.Slice.copy_from_slice moulin_core.field.Fp.Insts.CoreMarkerCopy
      s s1
  let sc ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      online.SentCheck) self.checked k
  let z1 := to_slice_mut_back s2
  let o ← online.assemble sc loaded.key self.mu z1
  match o with
  | none => ok self
  | some signature =>
    let v ← alloc.vec.Vec.push self.signatures signature
    ok { self with signatures := v }

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::padded]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.padded
  (self : sign.Signing)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_mpc.channel.Round × sign.Signing)
  := do
  let i ← self.round + 1#u8
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← binding.pad_online self.channel i s
  let v1 := deref_mut_back1 s1
  let values1 := deref_mut_back v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let i1 := alloc.vec.Vec.len v2
  let f ← moulin_mpc.wire.Field.values i1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
      moulin_mpc.wire.Field 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let s2 := alloc.vec.Vec.deref v3
  let v4 ←
    moulin_core.pack.write_values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v4 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let r ← moulin_mpc.channel.Round.new ret ret1
  ok (r, { self with round := i })

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::respond]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Signing.respond_loop.body
  (sums : Slice moulin_core.field.Fp)
  (share1 : moulin_core.secret.Secret (Array moulin_core.field.Fq 1280#usize))
  (checked : alloc.vec.Vec online.SentCheck)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec online.SentCheck) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.Usize) (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, checked1) ← alloc.vec.Vec.pop Global checked
  match o with
  | none => ok (done values)
  | some attempt =>
    let f ← Slice.index_usize sums «at»
    let i ← «at» + 1#usize
    let f1 ← Slice.index_usize sums i
    let i1 ← «at» + 2#usize
    let f2 ← Slice.index_usize sums i1
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 1280#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)) share1
    let s ← online.respond attempt (Array.make 3#usize [ f, f1, f2 ]) a
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let values1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values s1
    let at1 ← «at» + moulin_mpc.mac.KEYS
    ok (cont (checked1, values1, at1))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::respond]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Signing.respond_loop
  (checked : alloc.vec.Vec online.SentCheck)
  (sums : Slice moulin_core.field.Fp)
  (share1 : moulin_core.secret.Secret (Array moulin_core.field.Fq 1280#usize))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  («at» : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (checked1, values1, at1) => sign.Signing.respond_loop.body sums share1
      checked1 values1 at1)
    (checked, values, «at»)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::respond]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.respond
  (self : sign.Signing) (key_share : Slice moulin_core.field.Fq)
  (sums : Slice moulin_core.field.Fp) :
  Result (moulin_mpc.session.Next × sign.Signing)
  := do
  let count := alloc.vec.Vec.len self.checked
  if self.channel.is_party
  then
    let (v, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault online.SentCheck)
        self.checked
    let checked ← sign.reversed v
    let a := Array.repeat 1280#usize moulin_core.field.Fq.ZERO
    let share1 ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
        1280#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)) a
    let i ← moulin_core.fips.LEN_L
    let i1 ← i * count
    let v2 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
    let values ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let (a1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 1280#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)) share1
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let s1 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.Fq.Insts.CoreMarkerCopy s key_share
    let a2 := to_slice_mut_back s1
    let share2 := deref_mut_back a2
    let values1 ← sign.Signing.respond_loop checked sums share2 values 0#usize
    let (r, self1) ← sign.Signing.padded { self with checked := v1 } values1
    ok (moulin_mpc.session.Next.Last r, self1)
  else
    let i ← self.round + 1#u8
    let i1 ← moulin_core.fips.LEN_L
    let i2 ← i1 * count
    let f ← moulin_mpc.wire.Field.values i2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ← moulin_mpc.channel.Round.silent ret
    ok (moulin_mpc.session.Next.Last r, { self with round := i })

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::open_check]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Signing.open_check_loop.body
  (loaded : online.Loaded) (sums : Slice moulin_core.field.Fp)
  (picked : alloc.vec.Vec online.SentV) (v : alloc.vec.Vec online.SentCheck)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((alloc.vec.Vec online.SentV) × (alloc.vec.Vec
    online.SentCheck) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) ((alloc.vec.Vec online.SentCheck) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, picked1) ← alloc.vec.Vec.pop Global picked
  match o with
  | none => ok (done (v, shares))
  | some attempt =>
    let i := alloc.vec.Vec.len v
    let f ← Slice.index_usize sums i
    let (attempt1, share1) ← online.open_check attempt loaded.params f
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 3#usize (zeroize.Zeroize.Blanket
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)) share1
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice moulin_core.field.Fp)) a ()
    let shares1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares s
    let v1 ← alloc.vec.Vec.push v attempt1
    ok (cont (picked1, v1, shares1))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::open_check]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Signing.open_check_loop
  (picked : alloc.vec.Vec online.SentV) (v : alloc.vec.Vec online.SentCheck)
  (loaded : online.Loaded) (sums : Slice moulin_core.field.Fp)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec online.SentCheck) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (picked1, v1, shares1) => sign.Signing.open_check_loop.body loaded
      sums picked1 v1 shares1)
    (picked, v, shares)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::open_check]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.open_check
  (self : sign.Signing) (loaded : online.Loaded)
  (sums : Slice moulin_core.field.Fp) :
  Result (moulin_mpc.session.Next × sign.Signing)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault online.SentV)
      self.picked
  let picked ← sign.reversed v
  let i := alloc.vec.Vec.len picked
  let i1 ← moulin_mpc.mac.KEYS * i
  let v2 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let (v3, shares1) ←
    sign.Signing.open_check_loop picked self.checked loaded sums shares
  let (r, self1) ←
    sign.Signing.padded { self with picked := v1, checked := v3 } shares1
  ok (moulin_mpc.session.Next.Round r, self1)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::pick]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.pick
  (self : sign.Signing) (attempt : online.SentW) (loaded : online.Loaded)
  (sums : Slice moulin_core.field.Fp)
  (shares : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((alloc.vec.Vec Std.U8) × sign.Signing × (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let w := Array.repeat 768#usize moulin_core.field.Fp.ZERO
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let s1 ←
    core.slice.Slice.copy_from_slice moulin_core.field.Fp.Insts.CoreMarkerCopy
      s sums
  let w1 := to_slice_mut_back s1
  let o ← online.open_v attempt loaded self.mu w1
  match o with
  | none => ok (alloc.vec.Vec.new Std.U8, self, shares)
  | some p =>
    let (attempt1, share1) := p
    let p1 ← online.SentV.impl.pick attempt1
    let i ← lift (UScalar.cast .U16 p1.offset)
    let a ← lift (core.num.U16.to_le_bytes i)
    let s2 ← lift (Array.to_slice a)
    let bytes ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
        Std.U8) s2
    let p2 ← online.SentV.impl.pick attempt1
    let s3 ← lift (Array.to_slice p2.ctilde)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s3
    let shares1 ← alloc.vec.Vec.push shares share1
    let v ← alloc.vec.Vec.push self.picked attempt1
    ok (bytes1, { self with picked := v }, shares1)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::open_v]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Signing.open_v_loop.body
  (loaded : online.Loaded) (sums : Slice moulin_core.field.Fp)
  (opened : alloc.vec.Vec online.SentW) (self : sign.Signing)
  (picks : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((alloc.vec.Vec online.SentW) × sign.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp))) (sign.Signing × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))))
  := do
  let (o, opened1) ← alloc.vec.Vec.pop Global opened
  match o with
  | none => ok (done (self, picks, shares))
  | some attempt =>
    let i := alloc.vec.Vec.len picks
    let i1 ← online.PACKED
    let «at» ← i1 * i
    let i2 ← online.PACKED
    let i3 ← «at» + i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := «at», «end» := i3 }
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (v1, self1, v2) ← sign.Signing.pick self attempt loaded s v
    let picks1 ← alloc.vec.Vec.push picks v1
    let shares1 := deref_mut_back v2
    ok (cont (opened1, self1, picks1, shares1))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::open_v]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Signing.open_v_loop
  (opened : alloc.vec.Vec online.SentW) (self : sign.Signing)
  (loaded : online.Loaded) (sums : Slice moulin_core.field.Fp)
  (picks : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (sign.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (opened1, self1, picks1, shares1) => sign.Signing.open_v_loop.body
      loaded sums opened1 self1 picks1 shares1)
    (opened, self, picks, shares)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Signing}::open_v]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.open_v
  (self : sign.Signing) (loaded : online.Loaded)
  (sums : Slice moulin_core.field.Fp) :
  Result (moulin_mpc.session.Next × sign.Signing)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault online.SentW)
      self.opened
  let opened ← sign.reversed v
  let i := alloc.vec.Vec.len opened
  let v2 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let (self1, picks, shares1) ←
    sign.Signing.open_v_loop opened { self with opened := v1 } loaded sums
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) shares
  let s := alloc.vec.Vec.deref picks
  let c ← binding.bind_picks self1.channel s
  let b ← alloc.vec.Vec.is_empty Global self1.picked
  if b
  then ok (moulin_mpc.session.Next.Done, { self1 with channel := c })
  else
    let (r, self2) ← sign.Signing.padded { self1 with channel := c } shares1
    ok (moulin_mpc.session.Next.Round r, self2)

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::step]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop.body
  (l : online.Loaded) (sums : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (self : sign.Signing) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Signing)
    sign.Signing)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let s := alloc.vec.Vec.deref sums
    let self1 ← sign.Signing.assemble self k l s
    ok (cont (iter1, self1))

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::step]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop
  (iter : core.ops.range.Range Std.Usize) (self : sign.Signing)
  (l : online.Loaded) (sums : alloc.vec.Vec moulin_core.field.Fp) :
  Result sign.Signing
  := do
  loop
    (fun (iter1, self1) =>
      sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop.body
      l sums iter1 self1)
    (iter, self)

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::step]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step
  (self : sign.Signing) (batch1 : sign.Prepared)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    sign.Signing)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      batch1.channel.sid self.channel.sid
  let own : Bool ←
    if b
    then ok (batch1.channel.place = self.channel.place)
    else ok false
  let b1 : Bool ←
    if own
    then ok (batch1.channel.is_party = self.channel.is_party)
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let sums ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    if self.round = 1#u8
    then
      let s := alloc.vec.Vec.deref sums
      let (n, self1) ← sign.Signing.open_v self batch1.loaded s
      ok (core.result.Result.Ok n, self1)
    else
      if self.round = 2#u8
      then
        let s := alloc.vec.Vec.deref sums
        let (n, self1) ← sign.Signing.open_check self batch1.loaded s
        ok (core.result.Result.Ok n, self1)
      else
        if self.round = 3#u8
        then
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes)
              batch1.key_share
          let s := alloc.vec.Vec.deref v
          let s1 := alloc.vec.Vec.deref sums
          let (n, self1) ← sign.Signing.respond self s s1
          ok (core.result.Result.Ok n, self1)
        else
          let i := alloc.vec.Vec.len self.checked
          let self1 ←
            sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step_loop
              { start := 0#usize, «end» := i } self batch1.loaded sums
          ok (core.result.Result.Ok moulin_mpc.session.Next.Done, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, self)

/-- [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}::channel]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.channel
  (self : sign.Signing) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    sign.Signing))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [moulin_unaided::sign::{impl moulin_mpc::session::Session<moulin_unaided::sign::Prepared, (), alloc::vec::Vec<alloc::vec::Vec<u8>>> for moulin_unaided::sign::Signing}]
    Source: 'moulin/unaided/src/sign.rs' -/
@[reducible]
def _root_.moulin_unaided.sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8 :
  moulin_mpc.session.Session sign.Signing sign.Prepared Unit (alloc.vec.Vec
  (alloc.vec.Vec Std.U8)) := {
  channel :=
    sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.channel
  served := moulin_mpc.session.Session.served.default Unit (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))
  step := sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.step
  hand_out :=
    sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.hand_out
  party_result :=
    sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.party_result
  coordinator_result :=
    sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8.coordinator_result
}

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::take]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.take
  (self : sign.Prepared) (number : Std.Usize)
  (opened : alloc.vec.Vec online.SentW)
  (shares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (sign.Prepared × (alloc.vec.Vec online.SentW) × (alloc.vec.Vec
    moulin_core.field.Fp))
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      online.Attempt)) self.attempts number
  let (o1, o2) := core.option.Option.take o
  match o1 with
  | none =>
    let v := index_mut_back o2
    ok ({ self with attempts := v }, opened, shares)
  | some attempt =>
    let (attempt1, share1) ← online.open_w attempt
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share1
    let s := alloc.vec.Vec.deref v
    let shares1 ←
      alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
        shares s
    let opened1 ← alloc.vec.Vec.push opened attempt1
    let v1 := index_mut_back o2
    ok ({ self with attempts := v1 }, opened1, shares1)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::spend]: loop body 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Prepared.spend_loop0.body
  (self : sign.Prepared) (numbers : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (left : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let b ← sign.Prepared.is_left self i2
    ok (cont (iter1, left && b))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::spend]: loop 0:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Prepared.spend_loop0
  (iter : core.ops.range.Range Std.Usize) (self : sign.Prepared)
  (numbers : alloc.vec.Vec Std.U8) (left : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, left1) => sign.Prepared.spend_loop0.body self numbers iter1
      left1)
    (iter, left)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::spend]: loop body 1:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.sign.Prepared.spend_loop1.body
  (numbers : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : sign.Prepared) (opened : alloc.vec.Vec online.SentW)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Prepared ×
    (alloc.vec.Vec online.SentW) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) (sign.Prepared × (alloc.vec.Vec online.SentW) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, opened, shares))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
    let (self1, opened1, v1) ← sign.Prepared.take self i2 opened v
    let shares1 := deref_mut_back v1
    ok (cont (iter1, self1, opened1, shares1))

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::spend]: loop 1:
    Source: 'moulin/unaided/src/sign.rs' -/
@[rust_loop]
def _root_.moulin_unaided.sign.Prepared.spend_loop1
  (iter : core.ops.range.Range Std.Usize) (self : sign.Prepared)
  (numbers : alloc.vec.Vec Std.U8) (opened : alloc.vec.Vec online.SentW)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (sign.Prepared × (alloc.vec.Vec online.SentW) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, self1, opened1, shares1) => sign.Prepared.spend_loop1.body
      numbers iter1 self1 opened1 shares1)
    (iter, self, opened, shares)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::spend]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.spend
  (self : sign.Prepared) (listed : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (sign.Signing × moulin_mpc.channel.Round)
    moulin_mpc.error.Abort) × sign.Prepared)
  := do
  let o ← moulin_mpc.task.rising listed
  match o with
  | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Request, self)
  | some numbers =>
    let b ← alloc.vec.Vec.is_empty Global numbers
    let i := alloc.vec.Vec.len numbers
    let left ←
      sign.Prepared.spend_loop0 { start := 0#usize, «end» := i } self numbers
        (¬ b)
    let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Request left
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len numbers
      let i2 ← online.PACKED
      let i3 ← i2 * i1
      let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i3
      let shares ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
      let i4 := alloc.vec.Vec.len numbers
      let (self1, opened, shares1) ←
        sign.Prepared.spend_loop1 { start := 0#usize, «end» := i4 } self
          numbers (alloc.vec.Vec.new online.SentW) shares
      let channel ←
        moulin_mpc.channel.Channel.branch self1.channel listed message
      let mu ← moulin_core.fips.PublicKey.mu self1.loaded.key message
      let (first, signing) ←
        sign.Signing.padded
          {
            channel,
            mu,
            round := 0#u8,
            opened,
            picked := (alloc.vec.Vec.new online.SentV),
            checked := (alloc.vec.Vec.new online.SentCheck),
            signatures := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          } shares1
      ok (core.result.Result.Ok (signing, first), self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sign.Signing × moulin_mpc.channel.Round) (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1, self)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::request]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.request
  (self : sign.Prepared) (numbers : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result ((moulin_mpc.session.Coordinator sign.Signing) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort) × sign.Prepared)
  := do
  let r ←
    moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn (¬
      self.channel.is_party)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len numbers
    let r1 ←
      moulin_mpc.error.check moulin_mpc.error.Abort.Request (i < 256#usize)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let listed ← moulin_mpc.task.counted numbers
      let s := alloc.vec.Vec.deref listed
      let (r2, self1) ← sign.Prepared.spend self s message
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (signing, first) := val
        let c ←
          moulin_mpc.session.Coordinator.begin
            sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8
            signing first
        let s1 ← lift (Array.to_slice self1.channel.sid)
        let s2 := alloc.vec.Vec.deref listed
        let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, message ]))
        let s4 ← moulin_core.hash.encode s3
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s4
        let s5 := alloc.vec.Vec.deref v
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        ok (core.result.Result.Ok (c, v1), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Coordinator sign.Signing) × (alloc.vec.Vec
            Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Coordinator sign.Signing) × (alloc.vec.Vec
          Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Coordinator sign.Signing) × (alloc.vec.Vec
        Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::start]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.start
  (self : sign.Prepared) (request : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result ((moulin_mpc.session.Party sign.Signing) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort) × sign.Prepared)
  := do
  let r ←
    moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn
      self.channel.is_party
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← moulin_core.hash.spans request 3#usize
    match o with
    | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Request, self)
    | some parts =>
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) parts 0#usize
      let s1 ← moulin_core.hash.Span.of s request
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.channel.sid
          ()
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
      let b1 : Bool ←
        if b
        then
          do
          let s3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) parts 2#usize
          let s4 ← moulin_core.hash.Span.of s3 request
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s4 message
        else ok false
      let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Request b1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) parts 1#usize
        let s4 ← moulin_core.hash.Span.of s3 request
        let (r2, self1) ← sign.Prepared.spend self s4 message
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (signing, first) := val
          let r3 ←
            moulin_mpc.session.Party.begin
              sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8
              signing first
          ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((moulin_mpc.session.Party sign.Signing) × (alloc.vec.Vec
              Std.U8)) (core.convert.FromSame moulin_mpc.error.Abort) residual
          ok (r3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((moulin_mpc.session.Party sign.Signing) × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party sign.Signing) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::sign]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.sign
  (self : sign.Prepared) (sharing : Slice Std.U8) (request : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result ((moulin_mpc.session.Party sign.Signing) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort) × sign.Prepared)
  := do
  let b ← sign.framed message
  let (self1, b1) ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref self.key_file
      let b2 ← moulin_mpc.channel.same sharing s
      ok (self, b2)
    else ok (self, false)
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Request b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    sign.Prepared.start self1 request message
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party sign.Signing) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::sign_key_file]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.sign_key_file
  (self : sign.Prepared) (mark : share.Mark) (request : Slice Std.U8) :
  Result ((core.result.Result ((moulin_mpc.session.Party sign.Signing) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort) × sign.Prepared)
  := do
  let r ←
    moulin_mpc.error.check moulin_mpc.error.Abort.OutOfTurn
      self.channel.is_party
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.key_file
    let i ← moulin_mpc.channel.Channel.index self.channel
    let b ← share.Mark.fits mark s i
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Request b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 := alloc.vec.Vec.deref self.key_file
      let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let s2 := alloc.vec.Vec.deref message
      sign.Prepared.start self request s2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((moulin_mpc.session.Party sign.Signing) × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party sign.Signing) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::from_parts]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.from_parts
  (channel : moulin_mpc.channel.Channel) (loaded : online.Loaded)
  (key_share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  (key_file : alloc.vec.Vec Std.U8)
  (attempts : alloc.vec.Vec (Option online.Attempt)) :
  Result sign.Prepared
  := do
  ok { channel, loaded, key_share, key_file, attempts }

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::channel]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.impl.channel
  (self : sign.Prepared) : Result moulin_mpc.channel.Channel := do
  ok self.channel

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::channel_mut]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.channel_mut
  (self : sign.Prepared) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel →
    sign.Prepared))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::loaded]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.impl.loaded
  (self : sign.Prepared) : Result online.Loaded := do
  ok self.loaded

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::key_share]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.impl.key_share
  (self : sign.Prepared) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))
  := do
  ok self.key_share

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::attempts]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.impl.attempts
  (self : sign.Prepared) : Result (Slice (Option online.Attempt)) := do
  ok (alloc.vec.Vec.deref self.attempts)

/-- [moulin_unaided::sign::{moulin_unaided::sign::Prepared}::attempts_mut]:
    Source: 'moulin/unaided/src/sign.rs' -/
def _root_.moulin_unaided.sign.Prepared.attempts_mut
  (self : sign.Prepared) :
  Result ((alloc.vec.Vec (Option online.Attempt)) × (alloc.vec.Vec (Option
    online.Attempt) → sign.Prepared))
  := do
  let back := fun v => { self with attempts := v }
  ok (self.attempts, back)

end moulin_unaided
