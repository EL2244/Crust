-- Written by code/translate.sh from the crate moulin-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajority.Funs
import Rust.MoulinMajorityErase.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_helped

variable [X : moulin_majority.Ext]

/-- [moulin_helped::deposit::Guard]
    Source: 'moulin/helped/src/deposit.rs' -/
structure deposit.Guard where
  random : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  term : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))

/-- [moulin_helped::deposit::Ready]
    Source: 'moulin/helped/src/deposit.rs' -/
structure deposit.Ready where
  batch : moulin_majority.sign.Batch
  signers : alloc.vec.Vec Std.Usize
  keys : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  gram : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  guards : alloc.vec.Vec (Option deposit.Guard)
  dropped : Bool
  set : alloc.vec.Vec Std.U8
  named : ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))

/-- [moulin_helped::coordinator::Batching]
    Source: 'moulin/helped/src/coordinator.rs' -/
structure coordinator.Batching where
  rounds : moulin_majority.coordinator.Preparing moulin_majority.prepare.Either
  task : moulin_majority.committee.Task

/-- [moulin_helped::coordinator::Prepared]
    Source: 'moulin/helped/src/coordinator.rs' -/
structure coordinator.Prepared where
  batch : moulin_majority.sign.Batch
  task : moulin_majority.committee.Task

/-- [moulin_helped::short::Live]
    Source: 'moulin/helped/src/short.rs' -/
structure short.Live where
  attempt : moulin_majority.sign.Attempt
  guard : deposit.Guard
  pick : moulin_core.pick.Pick
  number : Std.U8
  w : alloc.vec.Vec moulin_core.field.Fq

/-- [moulin_helped::short::Short]
    Source: 'moulin/helped/src/short.rs' -/
structure short.Short where
  ch : moulin_majority.channel.Channel
  mu : Array Std.U8 64#usize
  numbers : alloc.vec.Vec Std.U8
  context : Array Std.U8 64#usize
  waiting : alloc.vec.Vec (Option (moulin_majority.sign.Attempt ×
    deposit.Guard))
  live : alloc.vec.Vec short.Live
  last : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))

/-- [moulin_helped::coordinator::FourRounds]
    Source: 'moulin/helped/src/coordinator.rs' -/
structure coordinator.FourRounds where
  follower : short.Short
  set : alloc.vec.Vec Std.U8
  ended : Bool

/-- [moulin_helped::coordinator::Fallback]
    Source: 'moulin/helped/src/coordinator.rs' -/
structure coordinator.Fallback where
  limit : Std.Usize
  since : Std.Usize
  messages : alloc.vec.Vec (Array Std.U8 64#usize)
  counts : alloc.vec.Vec Std.Usize

/-- [moulin_helped::tags::Side]
    Source: 'moulin/helped/src/tags.rs' -/
structure tags.Side (F : Type) (N : Std.Usize) where
  held : moulin_core.secret.Secret (alloc.vec.Vec F)
  test : moulin_core.secret.Secret (alloc.vec.Vec F)
  sums : alloc.vec.Vec F
  dealt : moulin_core.secret.Secret (alloc.vec.Vec F)
  coin : moulin_majority.extension.Ext F N

/-- [moulin_helped::tags::TagTest]
    Source: 'moulin/helped/src/tags.rs' -/
structure tags.TagTest where
  p : tags.Side moulin_core.field.Fp 8#usize
  q : tags.Side moulin_core.field.Fq 16#usize
  step : Std.Usize

/-- [moulin_helped::reshare::Reshare]
    Source: 'moulin/helped/src/reshare.rs' -/
structure reshare.Reshare where
  ch : moulin_majority.channel.Channel
  task : moulin_majority.committee.Task
  next : moulin_majority.committee.Shared
  greeting : moulin_majority.pairs.Greeting
  own : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  held : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  test : Option tags.TagTest

/-- [moulin_helped::keygen::KeyGen]
    Source: 'moulin/helped/src/keygen.rs' -/
structure keygen.KeyGen where
  inner : moulin_majority.keygen.KeyGen
  testing : Option (moulin_majority.committee.Share × tags.TagTest)

/-- [moulin_helped::coordinator::Follower]
    Source: 'moulin/helped/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Follower where
| KeyGen : keygen.KeyGen → coordinator.Follower
| Reshare : reshare.Reshare → coordinator.Follower

/-- [moulin_helped::coordinator::Keying]
    Source: 'moulin/helped/src/coordinator.rs' -/
structure coordinator.Keying where
  follower : coordinator.Follower
  made : Option moulin_majority.committee.Shared
  ended : Bool

/-- [moulin_helped::deposit::Prepare]
    Source: 'moulin/helped/src/deposit.rs' -/
@[reducible]
def _root_.moulin_helped.deposit.Prepare :=
  moulin_majority.prepare.Prepare moulin_majority.prepare.Either

/-- [moulin_helped::deposit::Long]
    Source: 'moulin/helped/src/deposit.rs' -/
@[reducible]
def _root_.moulin_helped.deposit.Long := moulin_majority.sign.Signing

end moulin_helped
