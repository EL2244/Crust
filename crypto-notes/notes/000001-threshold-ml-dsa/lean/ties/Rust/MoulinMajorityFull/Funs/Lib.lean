-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::holds]:
    Source: 'moulin/majority-full/src/lib.rs' -/
def holds (test : Test) (holds1 : Bool) : Result Bool := do
  ok holds1

/-- [moulin_majority_full::check]:
    Source: 'moulin/majority-full/src/lib.rs' -/
def check
  (test : Test) (passes : Bool) : Result (core.result.Result Unit End) := do
  let b ← holds test passes
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (End.Failed test))

/-- [moulin_majority_full::{impl core::cmp::PartialEq<moulin_majority_full::Test> for moulin_majority_full::Test}::eq]:
    Source: 'moulin/majority-full/src/lib.rs' -/
def _root_.moulin_majority_full.Test.Insts.CoreCmpPartialEqTest.eq
  (self : Test) (other : Test) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_majority_full::{impl core::cmp::PartialEq<moulin_majority_full::Test> for moulin_majority_full::Test}]
    Source: 'moulin/majority-full/src/lib.rs' -/
@[reducible]
impl_def Test.Insts.CoreCmpPartialEqTest : core.cmp.PartialEq Test Test := {
  eq := Test.Insts.CoreCmpPartialEqTest.eq
  ne := core.cmp.PartialEq.ne.trait_default Test.Insts.CoreCmpPartialEqTest
}

/-- [moulin_majority_full::{impl core::cmp::PartialEq<moulin_majority_full::End> for moulin_majority_full::End}::eq]:
    Source: 'moulin/majority-full/src/lib.rs' -/
def _root_.moulin_majority_full.End.Insts.CoreCmpPartialEqEnd.eq
  (self : End) (other : End) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | End.Failed __self_0 =>
      match other with
      | End.Failed __arg1_0 =>
        Test.Insts.CoreCmpPartialEqTest.eq __self_0 __arg1_0
      | End.FewCandidates => ok true
      | End.Disk => ok true
      | End.Source => ok true
      | End.BadMessage => ok true
      | End.NoRun => ok true
      | End.Disclosed => ok true
    | End.FewCandidates => ok true
    | End.Disk => ok true
    | End.Source => ok true
    | End.BadMessage => ok true
    | End.NoRun => ok true
    | End.Disclosed => ok true
  else ok false

end moulin_majority_full
