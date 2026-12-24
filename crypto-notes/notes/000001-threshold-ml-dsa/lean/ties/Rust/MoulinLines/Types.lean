-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinCore.Funs
import Rust.MoulinMajority.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [core::marker::PhantomData]
    Source: 'core/src/marker.rs' -/
@[reducible]
def _root_.moulin_lines.core.marker.PhantomData (T : Type) := Unit

/-- [moulin_lines::profile::Profile]
    Source: 'moulin/lines/src/profile.rs' -/
structure profile.Profile where
  prime : Std.Usize
  levels : Std.Usize
  directions : Std.Usize
  mixed : Std.Usize
  counts : Array Std.Usize 3#usize
  weights : Array (Array Std.U64 6#usize) 3#usize
  lengths : Array (Array Std.Usize 6#usize) 3#usize
  own_short : Std.U64
  own_long : Std.U64
  attempts : Std.Usize
  variance : Std.U64
  noise : Std.U64

/-- [moulin_lines::suite::Suite]
    Source: 'moulin/lines/src/suite.rs' -/
structure suite.Suite where
  profile : moulin_lines.profile.Profile
  params : moulin_core.params.Params
  thresholds : Array Std.U64 13#usize

/-- Trait declaration: [moulin_lines::suite::sealed::Sealed]
    Source: 'moulin/lines/src/suite.rs' -/
structure suite.sealed.Sealed (Self : Type) where

/-- Trait declaration: [moulin_lines::suite::Accepted]
    Source: 'moulin/lines/src/suite.rs' -/
structure suite.Accepted (Self : Type) where
  SUITE : Result suite.Suite
  sealedSealedInst : suite.sealed.Sealed Self

/-- [moulin_lines::batch::Lines]
    Source: 'moulin/lines/src/batch.rs' -/
structure batch.Lines (A : Type) where
  accepted : core.marker.PhantomData A
  engine : moulin_majority.engine.Engine
  signs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  coins : moulin_majority.coins.Coins
  images : alloc.vec.Vec moulin_core.field.Fq
  nonces : alloc.vec.Vec moulin_core.field.Fp
  correlations : alloc.vec.Vec moulin_core.field.Fp
  piece : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  binds : alloc.vec.Vec Std.U8
  outputs : moulin_majority.prepare.Outputs

/-- [moulin_lines::transform::Transform]
    Source: 'moulin/lines/src/transform.rs' -/
structure transform.Transform where
  roots : alloc.vec.Vec moulin_core.field.Fp
  inverses : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_lines::paley::Paley]
    Source: 'moulin/lines/src/paley.rs' -/
structure paley.Paley where
  order : Std.Usize
  pieces : Std.Usize
  transform : moulin_lines.transform.Transform
  windows : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_lines::packed::layout::Layout]
    Source: 'moulin/lines/src/packed/layout.rs' -/
structure packed.layout.Layout where
  k : Std.Usize
  d : Std.Usize
  groups : Std.Usize
  lines : Std.Usize
  b : Std.Usize
  width : Std.Usize
  roots : Std.Usize
  tied : Std.Usize
  each : Std.Usize
  candidates : Std.Usize
  pieces : Array Std.Usize 2#usize
  counts : Array Std.Usize 3#usize

/-- [moulin_lines::packed::desk::Desk]
    Source: 'moulin/lines/src/packed/desk.rs' -/
structure packed.desk.Desk where
  l : packed.layout.Layout
  covers : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize

/-- [moulin_lines::coordinator::Preparing]
    Source: 'moulin/lines/src/coordinator.rs' -/
structure coordinator.Preparing (P : Type) where
  task : moulin_majority.committee.Task
  on : moulin_majority.committee.Shared
  follower : moulin_majority.prepare.Prepare P
  strings : Array (Array Std.U8 64#usize) 2#usize
  nonces : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  seeds : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  commitments : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  digests : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))
  replies : alloc.vec.Vec moulin_majority.wire.Reply
  rounded : alloc.vec.Vec moulin_core.field.Fq
  binds : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  desk : Option packed.desk.Desk
  due : alloc.vec.Vec Std.U8
  ended : Bool

/-- [moulin_lines::suite::Of18]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Of18 := Unit

/-- [moulin_lines::suite::Of35]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Of35 := Unit

end moulin_lines
