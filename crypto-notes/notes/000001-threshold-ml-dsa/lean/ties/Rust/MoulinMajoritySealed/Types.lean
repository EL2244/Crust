-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajority.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : moulin_majority.Ext]

/-- [moulin_majority::sealed::chain::Stop]
    Source: 'moulin/majority/src/sealed/chain.rs' -/
@[discriminant isize]
inductive sealed.chain.Stop where
| Failed : coordinator.Failure → sealed.chain.Stop
| Hand : alloc.vec.Vec (alloc.vec.Vec Std.U8) → sealed.chain.Stop

/-- [moulin_majority::sealed::chain::Opened]
    Source: 'moulin/majority/src/sealed/chain.rs' -/
structure sealed.chain.Opened where
  messages : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))
  sums : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [moulin_majority::sealed::chain::Chain]
    Source: 'moulin/majority/src/sealed/chain.rs' -/
structure sealed.chain.Chain where
  on : Bool
  view : Array Std.U8 64#usize
  round : Std.Usize

/-- [moulin_majority::sealed::chain::Preparing]
    Source: 'moulin/majority/src/sealed/chain.rs' -/
structure sealed.chain.Preparing (P : Type) where
  inner : coordinator.Preparing P
  chain : sealed.chain.Chain
  ended : Bool

/-- [moulin_majority::sealed::chain::Keying]
    Source: 'moulin/majority/src/sealed/chain.rs' -/
structure sealed.chain.Keying where
  inner : coordinator.Keying
  group : moulin_majority.group.Group
  session : Array Std.U8 64#usize
  chain : sealed.chain.Chain

/-- [moulin_majority::sealed::Source]
    Source: 'moulin/majority/src/sealed/mod.rs' -/
structure sealed.Source where
  seed : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  hedge : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  period : Std.U64

/-- [moulin_majority::sealed::party::Layer]
    Source: 'moulin/majority/src/sealed/party.rs' -/
structure sealed.party.Layer where
  on : Bool
  due : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  secret : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_majority::sealed::party::Prepare]
    Source: 'moulin/majority/src/sealed/party.rs' -/
structure sealed.party.Prepare (P : Type) where
  inner : prepare.Prepare P
  layer : sealed.party.Layer
  failed : Bool

/-- [moulin_majority::sealed::party::KeyGen]
    Source: 'moulin/majority/src/sealed/party.rs' -/
structure sealed.party.KeyGen where
  inner : keygen.KeyGen
  layer : sealed.party.Layer

/-- [moulin_majority::sealed::party::Reshare]
    Source: 'moulin/majority/src/sealed/party.rs' -/
structure sealed.party.Reshare where
  inner : reshare.Reshare
  layer : sealed.party.Layer

end moulin_majority
