-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Blame
import Rust.Nilas.Funs.Certificate
import Rust.Nilas.Funs.Challenge
import Rust.Nilas.Funs.Commit
import Rust.Nilas.Funs.CoreSrcOption
import Rust.Nilas.Funs.Ledger
import Rust.Nilas.Funs.Lib
import Rust.Nilas.Funs.List
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.Vector
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::coordinator::{impl core::clone::Clone for nilas::coordinator::Fault}::clone]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Fault.Insts.CoreCloneClone.clone
  (self : coordinator.Fault) : Result coordinator.Fault := do
  ok self

/-- Trait implementation: [nilas::coordinator::{impl core::clone::Clone for nilas::coordinator::Fault}]
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
def _root_.nilas.coordinator.Fault.Insts.CoreCloneClone : core.clone.Clone coordinator.Fault
  := {
  clone := coordinator.Fault.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nilas::coordinator::{impl core::marker::Copy for nilas::coordinator::Fault}]
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
def _root_.nilas.coordinator.Fault.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Fault
  := {
  cloneInst := coordinator.Fault.Insts.CoreCloneClone
}

/-- [nilas::coordinator::{impl core::fmt::Debug for nilas::coordinator::Fault}::fmt]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Fault.Insts.CoreFmtDebug.fmt
  (self : coordinator.Fault) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (core.option.Option.Insts.CoreFmtDebug core.fmt.DebugU8)
      self.party
  let dyn1 := Dyn.mk _ (core.fmt.DebugShared Abort.Insts.CoreFmtDebug) self.why
  core.fmt.Formatter.debug_struct_field2_finish f (Rust.toStr "Fault") (Rust.toStr
    "party") dyn (Rust.toStr "why") dyn1

/-- Trait implementation: [nilas::coordinator::{impl core::fmt::Debug for nilas::coordinator::Fault}]
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
def _root_.nilas.coordinator.Fault.Insts.CoreFmtDebug : core.fmt.Debug coordinator.Fault
  := {
  fmt := coordinator.Fault.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nilas::coordinator::{impl core::marker::StructuralPartialEq for nilas::coordinator::Fault}]
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
def _root_.nilas.coordinator.Fault.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Fault := {
}

/-- [nilas::coordinator::{impl core::cmp::PartialEq<nilas::coordinator::Fault> for nilas::coordinator::Fault}::eq]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Fault.Insts.CoreCmpPartialEqFault.eq
  (self : coordinator.Fault) (other : coordinator.Fault) : Result Bool := do
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
      self.party other.party
  if b
  then Abort.Insts.CoreCmpPartialEqAbort.eq self.why other.why
  else ok false

/-- Trait implementation: [nilas::coordinator::{impl core::cmp::PartialEq<nilas::coordinator::Fault> for nilas::coordinator::Fault}]
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Fault.Insts.CoreCmpPartialEqFault : core.cmp.PartialEq
  coordinator.Fault coordinator.Fault := {
  eq := coordinator.Fault.Insts.CoreCmpPartialEqFault.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Fault.Insts.CoreCmpPartialEqFault
}

/-- [nilas::coordinator::{impl core::cmp::Eq for nilas::coordinator::Fault}::assert_fields_are_eq]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Fault.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Fault) : Result Unit := do
  ok ()

/-- Trait implementation: [nilas::coordinator::{impl core::cmp::Eq for nilas::coordinator::Fault}]
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
def _root_.nilas.coordinator.Fault.Insts.CoreCmpEq : core.cmp.Eq coordinator.Fault := {
  partialEqInst := coordinator.Fault.Insts.CoreCmpPartialEqFault
  assert_fields_are_eq :=
    coordinator.Fault.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nilas::coordinator::own]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.own (why : Abort) : Result coordinator.Fault := do
  ok { party := none, why }

/-- [nilas::coordinator::blame]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.blame
  (party1 : Std.U8) (why : Abort) : Result coordinator.Fault := do
  ok { party := (some party1), why }

/-- [nilas::coordinator::first]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.first
  (bad : Option Std.U8) (good : Bool) (party1 : Std.U8) :
  Result (Option Std.U8)
  := do
  let b := core.option.Option.is_none bad
  if b
  then if good
       then ok bad
       else ok (some party1)
  else ok bad

/-- [nilas::coordinator::unless]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.unless
  {T : Type} (bad : Option Std.U8) (why : Abort) (value : T) :
  Result (core.result.Result T coordinator.Fault)
  := do
  match bad with
  | none => ok (core.result.Result.Ok value)
  | some party1 =>
    let f ← coordinator.blame party1 why
    ok (core.result.Result.Err f)

/-- [nilas::coordinator::lengths]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.lengths_loop.body
  (signers : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bad : Option Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.U8))
    (Option Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v ← Slice.index_usize replies j
    let i := alloc.vec.Vec.len v
    let i1 ← Slice.index_usize signers j
    let bad1 ← coordinator.first bad (i = len) i1
    ok (cont (iter1, bad1))

/-- [nilas::coordinator::lengths]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.lengths_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (bad : Option Std.U8) :
  Result (Option Std.U8)
  := do
  loop
    (fun (iter1, bad1) => coordinator.lengths_loop.body signers replies len
      iter1 bad1)
    (iter, bad)

/-- [nilas::coordinator::lengths]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.lengths
  (signers : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result (core.result.Result Std.Usize coordinator.Fault)
  := do
  let i := Slice.len replies
  let i1 := Slice.len signers
  if i != i1
  then let f ← coordinator.own Abort.Malformed
       ok (core.result.Result.Err f)
  else
    let i2 := Slice.len signers
    let bad ←
      coordinator.lengths_loop { start := 0#usize, «end» := i2 } signers
        replies len none
    let i3 := Slice.len signers
    coordinator.unless bad Abort.Malformed i3

/-- [nilas::coordinator::joined]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.joined_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize replies j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := len }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nilas::coordinator::joined]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.joined_loop.body replies len iter1 out1)
    (iter, out)

/-- [nilas::coordinator::joined]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.joined
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.joined_loop { start := 0#usize, «end» := i } replies len
    (alloc.vec.Vec.new Std.U8)

/-- [nilas::coordinator::padded]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.padded_loop.body
  (commitments : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize))) (alloc.vec.Vec (Array (Array Std.U32
    256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize commitments j
    let s := alloc.vec.Vec.deref v
    let a ← vector.get_vector s 64#usize bits
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [nilas::coordinator::padded]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.padded_loop
  (iter : core.ops.range.Range Std.Usize)
  (commitments : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32)
  (out : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.padded_loop.body commitments bits iter1
      out1)
    (iter, out)

/-- [nilas::coordinator::padded]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.padded
  (commitments : Slice (alloc.vec.Vec Std.U8)) (bits : Std.U32) :
  Result (alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let i := Slice.len commitments
  coordinator.padded_loop { start := 0#usize, «end» := i } commitments bits
    (alloc.vec.Vec.new (Array (Array Std.U32 256#usize) 6#usize))

/-- [nilas::coordinator::{nilas::coordinator::Origin}::differs]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Origin.differs
  (self : coordinator.Origin) (group : list.Group) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.list.hash
      self.list
  if b
  then ok true
  else
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.basis.rho
      self.rho

/-- [nilas::coordinator::{nilas::coordinator::Opening}::new]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Opening.new_loop0.body
  (signers : Slice Std.U8)
  (bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (iter : core.ops.range.Range Std.Usize) (bad : Option Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.U8))
    (Option Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) bodies j
    let s ← lift (Array.to_slice a)
    let b ← vector.below_q s suite.K
    let i ← Slice.index_usize signers j
    let bad1 ← coordinator.first bad b i
    ok (cont (iter1, bad1))

/-- [nilas::coordinator::{nilas::coordinator::Opening}::new]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Opening.new_loop0
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U8)
  (bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (bad : Option Std.U8) :
  Result (Option Std.U8)
  := do
  loop
    (fun (iter1, bad1) => coordinator.Opening.new_loop0.body signers bodies
      iter1 bad1)
    (iter, bad)

/-- [nilas::coordinator::{nilas::coordinator::Opening}::new]: loop body 1:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Opening.new_loop1.body
  (bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (r : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) bodies j
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) r j
    let sum1 ← vector.add_rotated sum a i
    ok (cont (iter1, sum1))

/-- [nilas::coordinator::{nilas::coordinator::Opening}::new]: loop 1:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Opening.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (r : alloc.vec.Vec Std.U16) (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, sum1) => coordinator.Opening.new_loop1.body bodies r iter1
      sum1)
    (iter, sum)

/-- [nilas::coordinator::{nilas::coordinator::Opening}::new]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Opening.new
  (group : list.Group) (signers : Slice Std.U8)
  (offers : Slice (alloc.vec.Vec Std.U8)) (salt : Array Std.U8 32#usize)
  (terms : certificate.Terms) :
  Result (core.result.Result (coordinator.Opening × (alloc.vec.Vec Std.U8))
    coordinator.Fault)
  := do
  let i := Slice.len signers
  if i != group.list.t
  then let f ← coordinator.own Abort.SignerSet
       ok (core.result.Result.Err f)
  else
    let b ← list.List.rising group.list signers
    if b
    then
      let b1 ← certificate.Terms.fit terms group.list
      if b1
      then
        let i1 ← vector.packed_len suite.K vector.Q_BITS
        let i2 ← 64#usize + i1
        let r ← coordinator.lengths signers offers i2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let digests ← coordinator.joined offers 64#usize
          let bodies ← coordinator.padded offers vector.Q_BITS
          let s ← lift (Array.to_slice suite.KEY)
          let s1 := alloc.vec.Vec.deref digests
          let v ← certificate.Terms.encode terms
          let s2 := alloc.vec.Vec.deref v
          let kid ← commit.key_id s group.list.hash signers s1 salt s2
          let s3 ← lift (Array.to_slice suite.TURN)
          let r1 ← commit.turns s3 kid group.list.t
          let bad ←
            coordinator.Opening.new_loop0
              { start := 0#usize, «end» := group.list.t } signers bodies none
          let a := Array.repeat 256#usize 0#u32
          let a1 := Array.repeat 6#usize a
          let r2 ← coordinator.unless bad Abort.Malformed a1
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let sum ←
              coordinator.Opening.new_loop1
                { start := 0#usize, «end» := group.list.t } bodies r1 val
            let request ← certificate.Terms.encode terms
            let request1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request
                signers
            let s4 := alloc.vec.Vec.deref digests
            let request2 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request1 s4
            let s5 ← lift (Array.to_slice salt)
            let request3 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request2 s5
            let s6 ← lift (Array.to_slice sum)
            let request4 ← vector.put_polys request3 s6 suite.K vector.Q_BITS
            let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
            let t ← certificate.Terms.Insts.CoreCloneClone.clone terms
            ok (core.result.Result.Ok
              ({
                 origin := { list := group.list.hash, rho := group.basis.rho },
                 signers := v1,
                 terms := t,
                 kid,
                 digests,
                 bodies
               }, request4))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (coordinator.Opening × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame coordinator.Fault) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Opening × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame coordinator.Fault) residual
      else let f ← coordinator.own Abort.Terms
           ok (core.result.Result.Err f)
    else let f ← coordinator.own Abort.SignerSet
         ok (core.result.Result.Err f)

/-- [nilas::coordinator::{nilas::coordinator::Opening}::kid]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Opening.impl.kid
  (self : coordinator.Opening) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [nilas::coordinator::{nilas::coordinator::Opening}::accepts]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Opening.accepts
  (self : coordinator.Opening) (group : list.Group) (place : Std.Usize)
  (opening : Slice Std.U8) :
  Result Bool
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then ok false
  else
    let i := alloc.vec.Vec.len self.signers
    if place >= i
    then ok false
    else
      let i1 := Slice.len opening
      if i1 != 48#usize
      then ok false
      else
        let s ← lift (Array.to_slice suite.SHARE)
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            self.signers place
        let (digest, _) ← commit.pad_mod_q s group.list.hash i2 opening
        let s1 := alloc.vec.Vec.deref self.digests
        let i3 ← 64#usize * place
        commit.digest_at s1 i3 digest

/-- [nilas::coordinator::{nilas::coordinator::Opening}::finish]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Opening.finish_loop.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (group : list.Group) (openings : Slice (alloc.vec.Vec Std.U8))
  (r : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (key : Array (Array Std.U32 256#usize) 6#usize) (bad : Option Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize)) × (Array (Array Std.U32 256#usize)
    6#usize) × (Option Std.U8)) (list.Group × (alloc.vec.Vec (Array (Array
    Std.U32 256#usize) 6#usize)) × (Array (Array Std.U32 256#usize) 6#usize) ×
    (Option Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group, shares, key, bad))
  | some j =>
    let s ← lift (Array.to_slice suite.SHARE)
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let v3 ← Slice.index_usize openings j
    let s1 := alloc.vec.Vec.deref v3
    let (digest, pad) ← commit.pad_mod_q s group.list.hash i s1
    let s2 := alloc.vec.Vec.deref v1
    let i1 ← 64#usize * j
    let b ← commit.digest_at s2 i1 digest
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let bad1 ← coordinator.first bad b i2
    let a := Array.repeat 256#usize 0#u32
    let share := Array.repeat 6#usize a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) v2 j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) r j
    let share1 ← vector.add_rotated share a1 i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) r j
    let i5 ← vector.negated i4
    let share2 ← vector.add_rotated share1 pad i5
    let key1 ← vector.add_rotated key share2 0#u16
    let shares1 ← alloc.vec.Vec.push shares share2
    ok (cont (iter1, shares1, key1, bad1))

/-- [nilas::coordinator::{nilas::coordinator::Opening}::finish]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Opening.finish_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (group : list.Group) (openings : Slice (alloc.vec.Vec Std.U8))
  (r : alloc.vec.Vec Std.U16)
  (shares : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (key : Array (Array Std.U32 256#usize) 6#usize) (bad : Option Std.U8) :
  Result (list.Group × (alloc.vec.Vec (Array (Array Std.U32 256#usize)
    6#usize)) × (Array (Array Std.U32 256#usize) 6#usize) × (Option Std.U8))
  := do
  loop
    (fun (iter1, shares1, key1, bad1) => coordinator.Opening.finish_loop.body v
      v1 v2 group openings r iter1 shares1 key1 bad1)
    (iter, shares, key, bad)

/-- [nilas::coordinator::{nilas::coordinator::Opening}::finish]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Opening.finish
  (self : coordinator.Opening) (group : list.Group)
  (openings : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Key × (alloc.vec.Vec Std.U8))
    coordinator.Fault)
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then let f ← coordinator.own Abort.List
       ok (core.result.Result.Err f)
  else
    let s := alloc.vec.Vec.deref self.signers
    let r ← coordinator.lengths s openings 48#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ← lift (Array.to_slice suite.TURN)
      let r1 ← commit.turns s1 self.kid val
      let a := Array.repeat 256#usize 0#u32
      let key := Array.repeat 6#usize a
      let (group1, shares, key1, bad) ←
        coordinator.Opening.finish_loop { start := 0#usize, «end» := val }
          self.signers self.digests self.bodies group openings r1
          (alloc.vec.Vec.new (Array (Array Std.U32 256#usize) 6#usize)) key
          none
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 suite.PK_LEN
      let r2 ← coordinator.unless bad Abort.Opening v
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (s2, _) ← lift (Array.to_slice_mut key1)
        let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val1)
        let (_, s4) ← mldsa.sign.split_public suite.SET group1.basis.rho s2 s3
        let val2 := deref_mut_back s4
        let s5 := alloc.vec.Vec.deref val2
        let o ← mldsa.verify.PublicKey.expand suite.SET s5
        match o with
        | none =>
          let f ← coordinator.own Abort.Malformed
          ok (core.result.Result.Err f)
        | some expanded =>
          let ledger1 ← ledger.Ledger.empty
          let v1 ← coordinator.joined openings 48#usize
          ok (core.result.Result.Ok
            ({
               origin := self.origin,
               signers := self.signers,
               terms := self.terms,
               kid := self.kid,
               shares,
               pk := val2,
               expanded,
               ledger := ledger1
             }, v1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Key × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          coordinator.Fault) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Key × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        coordinator.Fault) residual

/-- [nilas::coordinator::{nilas::coordinator::Session}::accepts]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Session.accepts
  (self : coordinator.Session) (group : list.Group) (key : coordinator.Key)
  (place : Std.Usize) (opening : Slice Std.U8) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.kid key.kid
  if b
  then ok false
  else
    let b1 ← coordinator.Origin.differs key.origin group
    if b1
    then ok false
    else
      let i := alloc.vec.Vec.len key.signers
      if place >= i
      then ok false
      else
        let i1 := Slice.len opening
        if i1 != 48#usize
        then ok false
        else
          let s ← lift (Array.to_slice suite.NONCE)
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
              key.signers place
          let (digest, _) ←
            commit.pad_bits s key.kid i2 opening group.row.w_bits
          let s1 := alloc.vec.Vec.deref self.digests
          let i3 ← 64#usize * place
          commit.digest_at s1 i3 digest

/-- [nilas::coordinator::{nilas::coordinator::Session}::answer]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Session.answer_loop.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U16) (bits : Std.U32)
  (v2 : alloc.vec.Vec Std.U8) (a : Array Std.U8 64#usize)
  (openings : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (opened : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (sum : Array (Array Std.U32 256#usize) 6#usize) (bad : Option Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 256#usize) 6#usize)) × (Array (Array Std.U32 256#usize)
    6#usize) × (Option Std.U8)) ((alloc.vec.Vec (Array (Array Std.U32
    256#usize) 6#usize)) × (Array (Array Std.U32 256#usize) 6#usize) × (Option
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (opened, sum, bad))
  | some j =>
    let s ← lift (Array.to_slice suite.NONCE)
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 j
    let v3 ← Slice.index_usize openings j
    let s1 := alloc.vec.Vec.deref v3
    let (digest, pad) ← commit.pad_bits s a i s1 bits
    let s2 := alloc.vec.Vec.deref v
    let i1 ← 64#usize * j
    let b ← commit.digest_at s2 i1 digest
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 j
    let bad1 ← coordinator.first bad b i2
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (Array Std.U32 256#usize) 6#usize)) opened j
    let a2 ← vector.add_rotated_bits a1 pad 256#u16 bits
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1 j
    let i4 ← vector.negated i3
    let sum1 ← vector.add_rotated_bits sum pad i4 bits
    let opened1 := index_mut_back a2
    ok (cont (iter1, opened1, sum1, bad1))

/-- [nilas::coordinator::{nilas::coordinator::Session}::answer]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Session.answer_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U16) (bits : Std.U32) (v2 : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (openings : Slice (alloc.vec.Vec Std.U8))
  (opened : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (sum : Array (Array Std.U32 256#usize) 6#usize) (bad : Option Std.U8) :
  Result ((alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)) × (Array
    (Array Std.U32 256#usize) 6#usize) × (Option Std.U8))
  := do
  loop
    (fun (iter1, opened1, sum1, bad1) => coordinator.Session.answer_loop.body v
      v1 bits v2 a openings iter1 opened1 sum1 bad1)
    (iter, opened, sum, bad)

/-- [nilas::coordinator::{nilas::coordinator::Session}::answer]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Session.answer
  (self : coordinator.Session) (group : list.Group) (key : coordinator.Key)
  (openings : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Asked × (alloc.vec.Vec Std.U8))
    coordinator.Fault)
  := do
  let b ← coordinator.Origin.differs key.origin group
  if b
  then let f ← coordinator.own Abort.List
       ok (core.result.Result.Err f)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.kid
        key.kid
    if b1
    then let f ← coordinator.own Abort.List
         ok (core.result.Result.Err f)
    else
      let s := alloc.vec.Vec.deref key.signers
      let r ← coordinator.lengths s openings 48#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (opened, sum, bad) ←
          coordinator.Session.answer_loop { start := 0#usize, «end» := val }
            self.digests self.spins group.row.w_bits key.signers key.kid
            openings self.bodies self.sum none
        let a ← vector.dec_vector sum group.row.w_bits
        let r1 ← coordinator.unless bad Abort.Opening a
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let challenge1 ←
            challenge.Challenge.new val1 group.basis.column group.row.radius
              self.mu
          let v ← coordinator.joined openings 48#usize
          ok (core.result.Result.Ok
            ({
               kid := self.kid,
               opened,
               spins := self.spins,
               challenge := challenge1
             }, v))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Asked × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            coordinator.Fault) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.Asked × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          coordinator.Fault) residual

/-- [nilas::coordinator::add_response]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.add_response_loop.body
  (z : Array (Array Std.I32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize sum i
    let a1 ← Array.index_usize z i
    let a2 ← mldsa.ring.lifted a1
    let a3 ← mldsa.ring.add_assign a a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [nilas::coordinator::add_response]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.add_response_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 5#usize)
  (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, sum1) => coordinator.add_response_loop.body z iter1 sum1)
    (iter, sum)

/-- [nilas::coordinator::add_response]:
    Source: 'nilas/src/coordinator.rs' -/
@[reducible]
def _root_.nilas.coordinator.add_response
  (sum : Array (Array Std.U32 256#usize) 5#usize)
  (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  coordinator.add_response_loop { start := 0#usize, «end» := suite.L } sum z

/-- [nilas::coordinator::{nilas::coordinator::Key}::kid]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.impl.kid
  (self : coordinator.Key) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [nilas::coordinator::{nilas::coordinator::Key}::public_key]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.public_key
  (self : coordinator.Key) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [nilas::coordinator::{nilas::coordinator::Key}::accepts_vouch]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.accepts_vouch
  (self : coordinator.Key) (group : list.Group) (place : Std.Usize)
  (vouch : Slice Std.U8) :
  Result Bool
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then ok false
  else
    let i := alloc.vec.Vec.len self.signers
    if place >= i
    then ok false
    else
      let s := alloc.vec.Vec.deref self.signers
      let s1 := alloc.vec.Vec.deref self.pk
      let v ← certificate.statement group.list s s1 self.terms
      let s2 ← lift (Array.to_slice suite.VOUCH)
      let i1 ← place + 1#usize
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.signers { start := place, «end» := i1 }
      let s4 := alloc.vec.Vec.deref v
      let o ← certificate.false_vouch s2 group.list s3 s4 vouch
      ok (core.option.Option.is_none o)

/-- [nilas::coordinator::{nilas::coordinator::Key}::accepts_response]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.accepts_response
  (self : coordinator.Key) (group : list.Group) (asked : coordinator.Asked)
  (place : Std.Usize) (response : Slice Std.U8) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 asked.kid
      self.kid
  if b
  then ok false
  else
    let b1 ← coordinator.Origin.differs self.origin group
    if b1
    then ok false
    else
      let i := alloc.vec.Vec.len self.signers
      if place >= i
      then ok false
      else
        let i1 := Slice.len response
        let i2 ← vector.packed_len suite.L group.row.z_bits
        if i1 != i2
        then ok false
        else
          let z ← vector.get_response response group.row.z_bits
          let a ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              (Array Std.U32 256#usize) 6#usize)) asked.opened place
          let w ← vector.dec_vector a group.row.w_bits
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
              asked.spins place
          let a1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              (Array Std.U32 256#usize) 6#usize)) self.shares place
          let a2 ← blame.gap group.basis.a w i3 asked.challenge.c a1 z
          blame.plausible group.row asked.challenge.c z a2

/-- [nilas::coordinator::{nilas::coordinator::Key}::certificate]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.certificate
  (self : coordinator.Key) (group : list.Group)
  (vouches : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) coordinator.Fault)
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then let f ← coordinator.own Abort.List
       ok (core.result.Result.Err f)
  else
    let len ← mldsa.params.Set.sig_len group.list.set
    let s := alloc.vec.Vec.deref self.signers
    let r ← coordinator.lengths s vouches len
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let all ← coordinator.joined vouches len
      let s1 := alloc.vec.Vec.deref self.signers
      let s2 := alloc.vec.Vec.deref self.pk
      let v ← certificate.statement group.list s1 s2 self.terms
      let s3 ← lift (Array.to_slice suite.VOUCH)
      let s4 := alloc.vec.Vec.deref self.signers
      let s5 := alloc.vec.Vec.deref v
      let s6 := alloc.vec.Vec.deref all
      let o ← certificate.false_vouch s3 group.list s4 s5 s6
      match o with
      | none =>
        let s7 := alloc.vec.Vec.deref self.signers
        let s8 := alloc.vec.Vec.deref self.pk
        let out ← certificate.head s7 s8 self.terms
        let s9 := alloc.vec.Vec.deref all
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
        ok (core.result.Result.Ok out1)
      | some j =>
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            self.signers j
        let f ← coordinator.blame i Abort.Vouch
        ok (core.result.Result.Err f)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame coordinator.Fault)
        residual

/-- [nilas::coordinator::{nilas::coordinator::Key}::spent]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.spent
  (self : coordinator.Key) (group : list.Group) : Result Bool := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then ok true
  else
    let i ← ledger.Ledger.headroom self.ledger group.row.budget
    ok (i < suite.RETIRE_BELOW)

/-- [nilas::coordinator::{nilas::coordinator::Key}::room_beside]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.room_beside
  (self : coordinator.Key) (group : list.Group) («open» : Std.U32) :
  Result Bool
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then ok false
  else
    let i ← ledger.Ledger.headroom self.ledger group.row.budget
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (UScalar.cast .U64 «open»)
    let i3 ← suite.WORST * i2
    let i4 ← lift (UScalar.cast .U64 suite.RETIRE_BELOW)
    let i5 ← i3 + i4
    ok (i1 >= i5)

/-- [nilas::coordinator::{nilas::coordinator::Key}::fits]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.fits
  (self : coordinator.Key) (group : list.Group) (asked : coordinator.Asked)
  («open» : Std.U32) :
  Result Bool
  := do
  let ledger1 ← ledger.Ledger.Insts.CoreCloneClone.clone self.ledger
  let b ← coordinator.Origin.differs self.origin group
  if b
  then ok false
  else
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 asked.kid
        self.kid
    if b1
    then
      if «open» <= group.row.cap
      then
        let (b2, _) ←
          ledger.Ledger.spend ledger1 asked.challenge.c «open» group.row.budget
        ok b2
      else ok false
    else ok false

/-- [nilas::coordinator::{nilas::coordinator::Key}::reveal]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Key.reveal_loop.body
  (bits : Std.U32)
  (bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (spins : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) bodies j
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) spins
        j
    let sum1 ← vector.add_rotated_bits sum a i bits
    ok (cont (iter1, sum1))

/-- [nilas::coordinator::{nilas::coordinator::Key}::reveal]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Key.reveal_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (spins : alloc.vec.Vec Std.U16)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, sum1) => coordinator.Key.reveal_loop.body bits bodies spins
      iter1 sum1)
    (iter, sum)

/-- [nilas::coordinator::{nilas::coordinator::Key}::reveal]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.reveal
  (self : coordinator.Key) (group : list.Group)
  (commitments : Slice (alloc.vec.Vec Std.U8)) (salt : Array Std.U8 32#usize)
  (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec Std.U8))
    coordinator.Fault)
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then let f ← coordinator.own Abort.List
       ok (core.result.Result.Err f)
  else
    let s := alloc.vec.Vec.deref self.signers
    let i ← vector.packed_len suite.K group.row.w_bits
    let i1 ← 64#usize + i
    let r ← coordinator.lengths s commitments i1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 := alloc.vec.Vec.deref self.pk
      let a ← challenge.key_hash s1
      let o ← challenge.message_hash a ctx message
      match o with
      | none =>
        let f ← coordinator.own Abort.Malformed
        ok (core.result.Result.Err f)
      | some mu =>
        let digests ← coordinator.joined commitments 64#usize
        let bodies ← coordinator.padded commitments group.row.w_bits
        let s2 ← lift (Array.to_slice suite.SPIN)
        let s3 := alloc.vec.Vec.deref digests
        let spins ← commit.spins s2 self.kid mu salt s3
        let a1 := Array.repeat 256#usize 0#u32
        let sum := Array.repeat 6#usize a1
        let i2 := alloc.vec.Vec.len bodies
        let sum1 ←
          coordinator.Key.reveal_loop { start := 0#usize, «end» := i2 }
            group.row.w_bits bodies spins sum
        let s4 ← lift (Array.to_slice salt)
        let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
        let s5 := alloc.vec.Vec.deref digests
        let request1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s5
        let s6 ← lift (Array.to_slice sum1)
        let request2 ← vector.put_polys request1 s6 suite.K group.row.w_bits
        let i3 := Slice.len ctx
        let i4 ← lift (UScalar.cast .U8 i3)
        let request3 ← alloc.vec.Vec.push request2 i4
        let request4 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request3 ctx
        let request5 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request4 message
        ok (core.result.Result.Ok
          ({ kid := self.kid, mu, digests, bodies, spins, sum := sum1 },
          request5))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Session × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        coordinator.Fault) residual

/-- [nilas::coordinator::{nilas::coordinator::Key}::culprit]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Key.culprit_loop.body
  (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (group : list.Group)
  (v2 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (v3 : alloc.vec.Vec Std.U16) (responses : Slice (alloc.vec.Vec Std.U8))
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (bad : Option Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.U8))
    (Option Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v4 ← Slice.index_usize responses j
    let s := alloc.vec.Vec.deref v4
    let z ← vector.get_response s group.row.z_bits
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) v2 j
    let w ← vector.dec_vector a group.row.w_bits
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v3 j
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 256#usize) 6#usize)) v1 j
    let e ← blame.gap group.basis.a w i c a1 z
    let b ← blame.plausible group.row c z e
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j
    let bad1 ← coordinator.first bad b i1
    ok (cont (iter1, bad1))

/-- [nilas::coordinator::{nilas::coordinator::Key}::culprit]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Key.culprit_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (group : list.Group)
  (v2 : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize))
  (v3 : alloc.vec.Vec Std.U16) (responses : Slice (alloc.vec.Vec Std.U8))
  (c : Array Std.U32 256#usize) (bad : Option Std.U8) :
  Result (Option Std.U8)
  := do
  loop
    (fun (iter1, bad1) => coordinator.Key.culprit_loop.body v v1 group v2 v3
      responses c iter1 bad1)
    (iter, bad)

/-- [nilas::coordinator::{nilas::coordinator::Key}::culprit]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.culprit
  (self : coordinator.Key) (group : list.Group) (asked : coordinator.Asked)
  (responses : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option Std.U8)
  := do
  let i := alloc.vec.Vec.len self.signers
  coordinator.Key.culprit_loop { start := 0#usize, «end» := i } self.signers
    self.shares group asked.opened asked.spins responses asked.challenge.c none

/-- [nilas::coordinator::{nilas::coordinator::Key}::combine]: loop body 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.nilas.coordinator.Key.combine_loop.body
  (i : Std.U32) (responses : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let v ← Slice.index_usize responses j
    let s := alloc.vec.Vec.deref v
    let a ← vector.get_response s i
    let z1 ← coordinator.add_response z a
    ok (cont (iter1, z1))

/-- [nilas::coordinator::{nilas::coordinator::Key}::combine]: loop 0:
    Source: 'nilas/src/coordinator.rs' -/
@[rust_loop]
def _root_.nilas.coordinator.Key.combine_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (responses : Slice (alloc.vec.Vec Std.U8))
  (z : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, z1) => coordinator.Key.combine_loop.body i responses iter1 z1)
    (iter, z)

/-- [nilas::coordinator::{nilas::coordinator::Key}::combine]:
    Source: 'nilas/src/coordinator.rs' -/
def _root_.nilas.coordinator.Key.combine
  (self : coordinator.Key) (group : list.Group) (asked : coordinator.Asked)
  (responses : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8))
    coordinator.Fault) × coordinator.Key)
  := do
  let b ← coordinator.Origin.differs self.origin group
  if b
  then let f ← coordinator.own Abort.List
       ok (core.result.Result.Err f, self)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 asked.kid
        self.kid
    if b1
    then let f ← coordinator.own Abort.List
         ok (core.result.Result.Err f, self)
    else
      let i := Slice.len responses
      let i1 := alloc.vec.Vec.len self.signers
      if i != i1
      then
        let f ← coordinator.own Abort.Malformed
        ok (core.result.Result.Err f, self)
      else
        let (charged, l) ←
          ledger.Ledger.spend self.ledger asked.challenge.c 0#u32
            group.row.budget
        let s := alloc.vec.Vec.deref self.signers
        let i2 ← vector.packed_len suite.L group.row.z_bits
        let r ← coordinator.lengths s responses i2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          if charged
          then
            let a := Array.repeat 256#usize 0#u32
            let z := Array.repeat 5#usize a
            let i3 := Slice.len responses
            let z1 ←
              coordinator.Key.combine_loop { start := 0#usize, «end» := i3 }
                group.row.z_bits responses z
            let kappa ← lift (UScalar.cast .Usize asked.challenge.kappa)
            let a1 ← Array.index_usize z1 0#usize
            let i4 ← Array.index_usize a1 kappa
            let i5 ← mldsa.ring.add i4 1#u32
            let (a2, index_mut_back) ← Array.index_mut_usize z1 0#usize
            let a3 ← Array.update a2 kappa i5
            let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 suite.SIG_LEN
            let s1 ← lift (Array.to_slice asked.challenge.c_tilde)
            let z2 := index_mut_back a3
            let s2 ← lift (Array.to_slice z2)
            let s3 ← lift (Array.to_slice asked.challenge.w1)
            let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
            let (b2, s5) ←
              mldsa.verify.PublicKey.assemble self.expanded s1 s2 s3 s4
            if b2
            then
              let sig1 := deref_mut_back s5
              ok (core.result.Result.Ok (some sig1), { self with ledger := l })
            else
              let o ←
                coordinator.Key.culprit { self with ledger := l } group asked
                  responses
              match o with
              | none =>
                ok (core.result.Result.Ok none, { self with ledger := l })
              | some party1 =>
                let f ← coordinator.blame party1 Abort.Response
                ok (core.result.Result.Err f, { self with ledger := l })
          else
            let f ← coordinator.own Abort.Budget
            ok (core.result.Result.Err f, { self with ledger := l })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              coordinator.Fault) residual
          ok (r1, { self with ledger := l })

end nilas
