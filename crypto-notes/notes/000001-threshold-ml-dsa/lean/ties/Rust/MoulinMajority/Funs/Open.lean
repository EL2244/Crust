-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::open::at_zero]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.at_zero
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (group1 : group.Group) (landed : wire.Landed) (n : Std.Usize) (v : Std.Usize)
  (places : Slice Std.Usize) (degree : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) Abort)
  := do
  let v1 ← group.Group.points group1 places
  let s := alloc.vec.Vec.deref v1
  let f ← moulin_core.shamir.Fit.at_zero moulin_corefieldScalarInst s degree
  let v2 ← wire.Landed.rows moulin_corefieldScalarInst landed n v places
  let s1 := alloc.vec.Vec.deref v2
  let o ← moulin_core.shamir.Fit.open moulin_corefieldScalarInst f s1
  match o with
  | none => ok (core.result.Result.Err Abort.Inconsistent)
  | some values => ok (core.result.Result.Ok values)

/-- [moulin_majority::open::fit_sum]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.fit_sum
  {F : Type} {W : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar
  F) (moulin_corefieldElementInst : moulin_core.field.Element W F) (r : W)
  (first : Slice F) (last : Slice F) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  let i := Slice.len last
  let i1 ← moulin_corefieldElementInst.DEGREE
  let i2 ← i - i1
  let (last1, blind) ← core.slice.Slice.split_at last i2
  let t ← moulin_corefieldElementInst.read blind 0#usize
  let t1 ←
    moulin_core.field.weigh moulin_corefieldScalarInst
      moulin_corefieldElementInst r first last1
  let t2 ← moulin_corefieldElementInst.coreopsarithAddInst.add t t1
  let s ← moulin_corefieldElementInst.values t2
  let v ←
    alloc.slice.Slice.to_vec
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v

/-- [moulin_majority::open::gathered_in]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.gathered_in
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (landed : wire.Landed) (v : Std.Usize)
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) Abort)
  := do
  let s := alloc.vec.Vec.deref ch.group.old
  let f ←
    moulin_core.shamir.Fit.coefficients moulin_corefieldScalarInst s ch.group.f
  let v1 ← group.Group.olds ch.group
  let s1 := alloc.vec.Vec.deref v1
  let v2 ← wire.Landed.rows moulin_corefieldScalarInst landed 0#usize v s1
  let s2 := alloc.vec.Vec.deref v2
  let o ← moulin_core.shamir.Fit.open moulin_corefieldScalarInst f s2
  match o with
  | none => ok (core.result.Result.Err Abort.Inconsistent)
  | some values =>
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
        values { «end» := count }
    let v3 ←
      alloc.slice.Slice.to_vec
        moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s3
    ok (core.result.Result.Ok v3)

/-- [moulin_majority::open::gathered]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.gathered
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (landed : wire.Landed) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) Abort)
  := do
  open.gathered_in moulin_corefieldScalarInst ch landed 0#usize count

/-- [moulin_majority::open::spread]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.spread
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) («name» : Slice Std.U8) (points : Slice F)
  (count : Std.Usize) :
  Result (((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F)))
  := do
  let olds ← group.Group.olds ch.group
  let s := alloc.vec.Vec.deref olds
  let s1 := alloc.vec.Vec.deref olds
  let v ← moulin_core.pack.Vector.of moulin_corefieldScalarInst count
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let field ← wire.Field.new ch.group wire.Route.Spread «name» s s1 s2
  let b ← channel.Channel.is_party ch
  let own ←
    if b
    then
      do
      let i ← group.Group.point ch.group ch.me
      let s3 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
      moulin_core.shamir.symbols moulin_corefieldScalarInst points s3
        ch.group.f
    else
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst)
        (alloc.vec.Vec.new F)
  let s3 ← channel.entry moulin_corefieldScalarInst points
  let p ← channel.single field s3
  ok (p, own)

/-- [moulin_majority::open::symbol_form]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.symbol_form
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (group1 : group.Group) (count : Std.Usize) :
  Result moulin_core.pack.Vector
  := do
  let i ← moulin_core.shamir.groups count group1.f
  moulin_core.pack.Vector.of moulin_corefieldScalarInst i

/-- [moulin_majority::open::opened]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.opened
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (fit : moulin_core.shamir.Fit F) (rows : Slice F) :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec F))
    Abort)
  := do
  let (values, misfit) ←
    moulin_core.shamir.Fit.read moulin_corefieldScalarInst fit rows
  let values1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) values
  let b := core.option.Option.is_none misfit
  if b
  then ok (core.result.Result.Ok values1)
  else ok (core.result.Result.Err Abort.Inconsistent)

/-- [moulin_majority::open::symbols_in]: loop body 0:
    Source: 'moulin/majority/src/open.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.open.symbols_in_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (i : Std.Usize) (landed : wire.Landed) (n : Std.Usize) (own : Slice F)
  (bytes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec F))) (moulin_core.secret.Secret
    (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i1 =>
    if i1 = i
    then
      let rows1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst rows own
      ok (cont (iter1, rows1))
    else
      let i2 ← if i1 < i
               then ok i1
               else i1 - 1#usize
      let i3 ← bytes + wire.TAG
      let s ← wire.Landed.piece landed n i2 i3
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
          { «end» := bytes }
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows
      let v1 ← moulin_core.pack.read_into moulin_corefieldScalarInst s1 v
      let rows1 := deref_mut_back v1
      ok (cont (iter1, rows1))

/-- [moulin_majority::open::symbols_in]: loop 0:
    Source: 'moulin/majority/src/open.rs' -/
@[rust_loop]
def _root_.moulin_majority.open.symbols_in_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (landed : wire.Landed) (n : Std.Usize) (own : Slice F) (bytes : Std.Usize)
  (rows : moulin_core.secret.Secret (alloc.vec.Vec F)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => open.symbols_in_loop.body moulin_corefieldScalarInst
      i landed n own bytes iter1 rows1)
    (iter, rows)

/-- [moulin_majority::open::symbols_in]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.symbols_in
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (landed : wire.Landed) (n : Std.Usize) (own : Slice F)
  :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec F))
    Abort)
  := do
  let b ← channel.Channel.is_party ch
  if b
  then
    let i := Slice.len own
    let v ← moulin_core.pack.Vector.of moulin_corefieldScalarInst i
    let bytes ← moulin_core.pack.Vector.len v
    let i1 := Slice.len own
    let i2 := alloc.vec.Vec.len ch.group.old
    let i3 ← i1 * i2
    let v1 := alloc.vec.Vec.with_capacity F i3
    let rows ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) v1
    let i4 := alloc.vec.Vec.len ch.group.old
    let rows1 ←
      open.symbols_in_loop moulin_corefieldScalarInst
        { start := 0#usize, «end» := i4 } ch.me landed n own bytes rows
    let s := alloc.vec.Vec.deref ch.group.old
    let f ←
      moulin_core.shamir.Fit.at_zero moulin_corefieldScalarInst s ch.group.f
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst) rows1
    let s1 := alloc.vec.Vec.deref v2
    open.opened moulin_corefieldScalarInst f s1
  else
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_corefieldScalarInst.zeroizeDefaultIsZeroesInst)
        (alloc.vec.Vec.new F)
    ok (core.result.Result.Ok s)

/-- [moulin_majority::open::own_symbols]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.own_symbols
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (landed : wire.Landed) (own : Slice F) :
  Result (core.result.Result (moulin_core.secret.Secret (alloc.vec.Vec F))
    Abort)
  := do
  open.symbols_in moulin_corefieldScalarInst ch landed 0#usize own

/-- [moulin_majority::open::listed]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.listed
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) (landed : wire.Landed) (v : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) Abort)
  := do
  let v1 ← group.Group.olds ch.group
  let s := alloc.vec.Vec.deref v1
  open.at_zero moulin_corefieldScalarInst ch.group landed 0#usize v s
    ch.group.f

/-- [moulin_majority::open::list]:
    Source: 'moulin/majority/src/open.rs' -/
def _root_.moulin_majority.open.list
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (ch : channel.Channel) («name» : Slice Std.U8) (points : Slice F)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  := do
  let v ← moulin_core.pack.Vector.of moulin_corefieldScalarInst count
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ← wire.Field.echo ch.group «name» s
  let s1 ← channel.entry moulin_corefieldScalarInst points
  channel.single f s1

end moulin_majority
