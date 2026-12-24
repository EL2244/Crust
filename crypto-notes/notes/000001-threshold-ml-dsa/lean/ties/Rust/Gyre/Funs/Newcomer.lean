-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.CoreSrcSliceCmp
import Rust.Gyre.Funs.Finish
import Rust.Gyre.Funs.Member
import Rust.Gyre.Funs.Message
import Rust.Gyre.Funs.Poly
import Rust.Gyre.Funs.Task
import Rust.Gyre.Funs.Wire
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::newcomer::parcel_len]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.parcel_len : Result Std.Usize := do
  let i ← wire.packed_len circuit.N1
  let i1 ← ext.KEM_BYTES
  i1 + i

/-- [gyre::newcomer::receipt_statement]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.receipt_statement
  («name» : Array Std.U8 64#usize) (record : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice «name»)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice record)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s2 := alloc.vec.Vec.deref bytes1
  hash.digest message.OF_RECEIPT s2

/-- [gyre::newcomer::unpad]: loop body 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop_body]
def _root_.gyre.newcomer.unpad_loop.body
  (iter : core.ops.range.Range Std.Usize) (share : field.Shares)
  (pad : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done share)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) share
        c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) pad c
    let i2 ← mldsa.ring.sub i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        share c
    let v := index_mut_back i2
    ok (cont (iter1, v, pad))

/-- [gyre::newcomer::unpad]: loop 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop]
def _root_.gyre.newcomer.unpad_loop
  (iter : core.ops.range.Range Std.Usize) (share : field.Shares)
  (pad : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, share1, pad1) => newcomer.unpad_loop.body iter1 share1 pad1)
    (iter, share, pad)

/-- [gyre::newcomer::unpad]:
    Source: 'gyre/src/newcomer.rs' -/
@[reducible]
def _root_.gyre.newcomer.unpad
  (share : field.Shares) (pad : field.Shares) : Result field.Shares := do
  newcomer.unpad_loop { start := 0#usize, «end» := circuit.N1 } share pad

/-- [gyre::newcomer::gave]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.gave
  (task1 : task.Task) (giver : Std.U32) (bytes : Slice Std.U8)
  («at» : Std.Usize) (count : Std.Usize) :
  Result Bool
  := do
  let i ← 64#usize * count
  let «end» ← «at» + i
  let a ← task.Task.name task1
  let a1 ← wire.digest_at bytes 0#usize
  let a2 ← wire.digest_at bytes 64#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» }
  let what ← online.give_statement a a1 a2 s
  let i1 ← «end» + task.ID_SIG_BYTES
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «end», «end» := i1 }
  task.Committee.signed task1.committee giver message.GIVEN what s1

/-- [gyre::newcomer::unwrap]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.unwrap
  (task1 : task.Task) (count : Std.Usize) (party : Std.U32)
  (link : Array Std.U8 64#usize) (giver : Std.U32) (body : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Option field.Shares)
  := do
  let i ← 64#usize * count
  let i1 ← «at» + i
  let «from» ← i1 + task.ID_SIG_BYTES
  let i2 ← newcomer.parcel_len
  let i3 ← «from» + i2
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) body { start := «from», «end» := i3 }
  let a ← hash.digest message.OF_GIFT s
  let i4 ← lift (UScalar.cast .Usize party)
  let i5 ← i4 - 1#usize
  let i6 ← 64#usize * i5
  let i7 ← «at» + i6
  let a1 ← wire.digest_at body i7
  let named ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
  if named
  then
    let b ← newcomer.gave task1 giver body «at» count
    if b
    then
      let i8 ← ext.KEM_BYTES
      let i9 ← «from» + i8
      let o ← wire.unpack body i9 circuit.N1
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i10 ← ext.KEM_BYTES
        let i11 ← «from» + i10
        let ciphertext ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) body
            { start := «from», «end» := i11 }
        let z ← hash.link_kem_seed link
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let o1 ← ext.decapsulate a2 ciphertext
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a3 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) val1
          let a4 ← wire.digest_at body 0#usize
          let a5 ← wire.digest_at body 64#usize
          let pad ← hash.give_pad a3 ciphertext a4 a5 giver party
          let s1 ← newcomer.unpad val pad
          ok (some s1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            field.Shares residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          field.Shares residual
    else ok none
  else ok none

/-- [gyre::newcomer::take_gifts]: loop body 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop_body]
def _root_.gyre.newcomer.take_gifts_loop.body
  (k : task.Kind) (c : task.Committee) (o : Option task.Sharing)
  (i : Std.Usize) (i1 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (party : Std.U32) (link : Array Std.U8 64#usize)
  (body : Slice Std.U8) (count : Std.Usize) (givers : alloc.vec.Vec Std.U32)
  («from» : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U32)
  (shares : alloc.vec.Vec field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec field.Shares)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec field.Shares)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (parties, shares))
  | some k1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        givers k1
    let i3 ← k1 * size
    let i4 ← «from» + i3
    let o3 ←
      newcomer.unwrap
        {
          kind := k,
          committee := c,
          sharing := o,
          attempts := i,
          at_once := i1,
          form := f,
          target := o1
        } count party link i2 body i4
    match o3 with
    | none => ok (cont (iter1, parties, shares))
    | some share =>
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          givers k1
      let parties1 ← alloc.vec.Vec.push parties i5
      let shares1 ← alloc.vec.Vec.push shares share
      ok (cont (iter1, parties1, shares1))

/-- [gyre::newcomer::take_gifts]: loop 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop]
def _root_.gyre.newcomer.take_gifts_loop
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind) (c : task.Committee)
  (o : Option task.Sharing) (i : Std.Usize) (i1 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (party : Std.U32) (link : Array Std.U8 64#usize)
  (body : Slice Std.U8) (count : Std.Usize) (givers : alloc.vec.Vec Std.U32)
  («from» : Std.Usize) (size : Std.Usize) (parties : alloc.vec.Vec Std.U32)
  (shares : alloc.vec.Vec field.Shares) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares))
  := do
  loop
    (fun (iter1, parties1, shares1) => newcomer.take_gifts_loop.body k c o i i1
      f o1 party link body count givers «from» size iter1 parties1 shares1)
    (iter, parties, shares)

/-- [gyre::newcomer::take_gifts]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.take_gifts
  (me : task.Identity) (task1 : task.Task) (party : Std.U32)
  (link : Array Std.U8 64#usize) (held : Option task.Share)
  (body : Slice Std.U8) (hedge : Array Std.U8 64#usize) :
  Result (core.result.Result (task.Share × (alloc.vec.Vec Std.U8))
    message.Abort)
  := do
  let o ← core.option.Option.as_ref task1.target
  let r ← core.option.Option.ok_or o message.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← core.option.Option.as_ref task1.sharing
    let r1 ← core.option.Option.ok_or o1 message.Abort.OutOfTurn
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let count := alloc.vec.Vec.len val.keys
      let b ← task.Task.valid task1
      if b
      then
        if party = 0#u32
        then ok (core.result.Result.Err message.Abort.NotApproved)
        else
          let i ← lift (UScalar.cast .Usize party)
          if i > count
          then ok (core.result.Result.Err message.Abort.NotApproved)
          else
            let i1 ← lift (UScalar.cast .Usize party)
            let i2 ← i1 - 1#usize
            let v ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) val.keys i2
            let b1 ←
              alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 v
                me.public
            if b1
            then ok (core.result.Result.Err message.Abort.NotApproved)
            else
              let b2 := core.option.Option.is_some held
              if b2
              then ok (core.result.Result.Err message.Abort.NotApproved)
              else
                let z ← hash.link_kem_seed link
                let a ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (Array.Insts.ZeroizeZeroize 64#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    z
                let v1 ← ext.kem_key a
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1 ()
                let s1 ← task.Committee.link_key val party
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFullSlice Std.U8) s1 ()
                let b3 ←
                  core.cmp.PartialEq.ne.trait_default
                    (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s
                    s2
                if b3
                then ok (core.result.Result.Err message.Abort.NotApproved)
                else
                  let v2 ← task.Committee.parties task1.committee
                  let s3 := alloc.vec.Vec.deref v2
                  let o2 ← wire.parties_at body 128#usize s3
                  let r2 ← core.option.Option.ok_or o2 message.Abort.Malformed
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let i3 := alloc.vec.Vec.len val2
                    let «from» ← 129#usize + i3
                    let i4 ← 64#usize * count
                    let i5 ← i4 + task.ID_SIG_BYTES
                    let i6 ← newcomer.parcel_len
                    let size ← i5 + i6
                    let i7 := Slice.len body
                    let i8 := alloc.vec.Vec.len val2
                    let i9 ← i8 * size
                    let i10 ← «from» + i9
                    if i7 != i10
                    then ok (core.result.Result.Err message.Abort.Malformed)
                    else
                      let i11 := alloc.vec.Vec.len val2
                      let (parties, shares) ←
                        newcomer.take_gifts_loop
                          { start := 0#usize, «end» := i11 } task1.kind
                          task1.committee task1.sharing task1.attempts
                          task1.at_once task1.form task1.target party link body
                          count val2 «from» size (alloc.vec.Vec.new Std.U32)
                          (alloc.vec.Vec.new field.Shares)
                      let o3 ←
                        poly.decode parties shares task1.committee.f circuit.N1
                      let r3 ← core.option.Option.ok_or o3 message.Abort.TooFew
                      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                      match cf3 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        let (parties1, shares1) := val3
                        let i12 ← task1.committee.f + 1#usize
                        let s4 ←
                          alloc.vec.Vec.index
                            (core.slice.index.SliceIndexRangeToUsizeSlice
                            Std.U32) parties1 { «end» := i12 }
                        let v3 ← poly.weights s4 0#u32
                        let s5 := alloc.vec.Vec.deref v3
                        let s6 := alloc.vec.Vec.deref shares1
                        let s11 ← poly.combine s5 s6 circuit.N1
                        let a1 ← wire.digest_at body 0#usize
                        let a2 ← wire.digest_at body 64#usize
                        let k ← finish.Key.Insts.CoreCloneClone.clone val1.key
                        let sharing ← task.Sharing.made a1 a2 k
                        let a3 ← task.Committee.name val
                        let a4 ← newcomer.receipt_statement sharing.name a3
                        let receipt ←
                          task.Identity.sign_under me message.STORED a4 hedge
                        let a5 ← task.Committee.name val
                        let z1 ←
                          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize
                            64#usize (zeroize.Zeroize.Blanket
                            U8.Insts.ZeroizeDefaultIsZeroes)) link
                        ok (core.result.Result.Ok
                          ({
                             sharing,
                             committee := a5,
                             party,
                             form := task1.form,
                             s1 := s11,
                             link := z1
                           }, receipt))
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (task.Share × (alloc.vec.Vec Std.U8))
                          (core.convert.FromSame message.Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (task.Share × (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame message.Abort) residual
      else ok (core.result.Result.Err message.Abort.NotApproved)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (task.Share × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        message.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (task.Share × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      message.Abort) residual

/-- [gyre::newcomer::receive]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.receive
  (me : task.Identity) (task1 : task.Task) (party : Std.U32)
  (link : Array Std.U8 64#usize) (held : task.Held task.Share)
  (body : Slice Std.U8) (hedge : Array Std.U8 64#usize) :
  Result (core.result.Result (task.Share × (alloc.vec.Vec Std.U8))
    message.Abort)
  := do
  match held with
  | task.Held.Nothing =>
    newcomer.take_gifts me task1 party link none body hedge
  | task.Held.Whole share =>
    newcomer.take_gifts me task1 party link (some share) body hedge
  | task.Held.Damaged => ok (core.result.Result.Err message.Abort.NotApproved)

/-- [gyre::newcomer::all_gave]: loop body 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop_body]
def _root_.gyre.newcomer.all_gave_loop.body
  (task1 : task.Task) (proof : Slice Std.U8) (givers : Slice Std.U32)
  («from» : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let i ← Slice.index_usize givers k
    let i1 ← 64#usize * count
    let i2 ← i1 + task.ID_SIG_BYTES
    let i3 ← k * i2
    let i4 ← «from» + i3
    let b ← newcomer.gave task1 i proof i4 count
    if b
    then ok (cont (iter1, ok1))
    else ok (cont (iter1, false))

/-- [gyre::newcomer::all_gave]: loop 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop]
def _root_.gyre.newcomer.all_gave_loop
  (iter : core.ops.range.Range Std.Usize) (task1 : task.Task)
  (proof : Slice Std.U8) (givers : Slice Std.U32) («from» : Std.Usize)
  (count : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => newcomer.all_gave_loop.body task1 proof givers «from»
      count iter1 ok2)
    (iter, ok1)

/-- [gyre::newcomer::all_gave]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.all_gave
  (task1 : task.Task) (proof : Slice Std.U8) (givers : Slice Std.U32)
  («from» : Std.Usize) (count : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len givers
  newcomer.all_gave_loop { start := 0#usize, «end» := i } task1 proof givers
    «from» count true

/-- [gyre::newcomer::moved]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.moved
  (task1 : task.Task) (proof : Slice Std.U8) : Result Bool := do
  match task1.target with
  | none => ok false
  | some next =>
    match task1.sharing with
    | none => ok false
    | some old =>
      let b ← task.Task.valid task1
      if b
      then
        let v ← task.Committee.parties task1.committee
        let s := alloc.vec.Vec.deref v
        let o ← wire.parties_at proof 128#usize s
        match o with
        | none => ok false
        | some givers =>
          let i := alloc.vec.Vec.len givers
          let «from» ← 129#usize + i
          let count := alloc.vec.Vec.len next.keys
          let i1 := alloc.vec.Vec.len givers
          let i2 ← 64#usize * count
          let i3 ← i2 + task.ID_SIG_BYTES
          let i4 ← i1 * i3
          let receipts ← «from» + i4
          let i5 := alloc.vec.Vec.len givers
          let i6 ← task1.committee.f + 1#usize
          if i5 != i6
          then ok false
          else
            let i7 := Slice.len proof
            let i8 ← count * task.ID_SIG_BYTES
            let i9 ← receipts + i8
            if i7 != i9
            then ok false
            else
              let a ← wire.digest_at proof 0#usize
              let a1 ← wire.digest_at proof 64#usize
              let k ← finish.Key.Insts.CoreCloneClone.clone old.key
              let s1 ← task.Sharing.made a a1 k
              let v1 ← task.Committee.parties next
              let s2 := alloc.vec.Vec.deref v1
              let a2 ← task.Committee.name next
              let a3 ← newcomer.receipt_statement s1.name a2
              let b1 ←
                task.Committee.all_signed next s2 message.STORED a3 proof
                  receipts
              if b1
              then
                let s3 := alloc.vec.Vec.deref givers
                newcomer.all_gave task1 proof s3 «from» count
              else ok false
      else ok false

/-- [gyre::newcomer::may_erase]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.may_erase
  (share : task.Share) (task1 : task.Task) (proof : Slice Std.U8) :
  Result Bool
  := do
  match task1.sharing with
  | none => ok false
  | some old =>
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        share.sharing.name old.name
    if b
    then ok false
    else
      let a ← task.Committee.name task1.committee
      let b1 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
          share.committee a
      if b1
      then ok false
      else newcomer.moved task1 proof

/-- [gyre::newcomer::before]: loop body 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop_body]
def _root_.gyre.newcomer.before_loop.body
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (decided : Bool) (less : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done less)
  | some i =>
    if decided
    then ok (cont (iter1, true, less))
    else
      let i1 ← Array.index_usize a i
      let i2 ← Array.index_usize b i
      if i1 != i2
      then
        let i3 ← Array.index_usize a i
        let i4 ← Array.index_usize b i
        ok (cont (iter1, true, i3 < i4))
      else ok (cont (iter1, false, less))

/-- [gyre::newcomer::before]: loop 0:
    Source: 'gyre/src/newcomer.rs' -/
@[rust_loop]
def _root_.gyre.newcomer.before_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (b : Array Std.U8 32#usize) (decided : Bool) (less : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, decided1, less1) => newcomer.before_loop.body a b iter1
      decided1 less1)
    (iter, decided, less)

/-- [gyre::newcomer::before]:
    Source: 'gyre/src/newcomer.rs' -/
@[reducible]
def _root_.gyre.newcomer.before
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) : Result Bool := do
  newcomer.before_loop { start := 0#usize, «end» := 32#usize } a b false false

/-- [gyre::newcomer::may_erase_abandoned]:
    Source: 'gyre/src/newcomer.rs' -/
def _root_.gyre.newcomer.may_erase_abandoned
  (share : task.Share) (record : task.Committee) (task1 : task.Task)
  (proof : Slice Std.U8) :
  Result Bool
  := do
  match task1.sharing with
  | none => ok false
  | some old =>
    match task1.target with
    | none => ok false
    | some next =>
      let b ← task.Committee.valid record
      if b
      then
        let a ← task.Committee.name record
        let b1 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
            share.committee a
        if b1
        then ok false
        else
          let b2 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              record.origin old.name
          if b2
          then ok false
          else
            let b3 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                record.parent next.parent
            if b3
            then ok false
            else
              let b4 ← newcomer.before record.label next.label
              if b4
              then newcomer.moved task1 proof
              else ok false
      else ok false

end gyre
