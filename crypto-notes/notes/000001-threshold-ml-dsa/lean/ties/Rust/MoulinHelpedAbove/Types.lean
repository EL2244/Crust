-- Written by code/translate.sh from the crate moulin-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinHelped.Funs
import Rust.MoulinMajoritySealed.Funs
import Rust.MoulinMajorityAbove.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_helped

variable [X : moulin_majority.Ext]

/-- [moulin_helped::sealed::Prepare]
    Source: 'moulin/helped/src/sealed.rs' -/
@[reducible]
def _root_.moulin_helped.sealed.Prepare :=
  moulin_majority.sealed.party.Prepare moulin_majority.prepare.Either

/-- [moulin_helped::sealed::Desk]
    Source: 'moulin/helped/src/sealed.rs' -/
structure sealed.Desk where
  rounds : moulin_majority.sealed.chain.Preparing
    moulin_majority.prepare.Either
  task : moulin_majority.committee.Task
  hand : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [moulin_helped::sealed::KeyGen]
    Source: 'moulin/helped/src/sealed.rs' -/
structure sealed.KeyGen where
  inner : keygen.KeyGen
  layer : moulin_majority.sealed.party.Layer

/-- [moulin_helped::sealed::Reshare]
    Source: 'moulin/helped/src/sealed.rs' -/
structure sealed.Reshare where
  inner : reshare.Reshare
  layer : moulin_majority.sealed.party.Layer
  idle : Bool

/-- [moulin_helped::sealed::Keying]
    Source: 'moulin/helped/src/sealed.rs' -/
structure sealed.Keying where
  inner : coordinator.Keying
  chain : moulin_majority.sealed.chain.Chain
  ended : Bool

end moulin_helped
