-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::suite::{impl core::clone::Clone for moulin_lines::suite::Suite}::clone]:
    Source: 'moulin/lines/src/suite.rs' -/
def _root_.moulin_lines.suite.Suite.Insts.CoreCloneClone.clone
  (self : suite.Suite) : Result suite.Suite := do
  ok self

/-- Trait implementation: [moulin_lines::suite::{impl core::clone::Clone for moulin_lines::suite::Suite}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Suite.Insts.CoreCloneClone : core.clone.Clone suite.Suite := {
  clone := suite.Suite.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_lines::suite::{impl core::marker::Copy for moulin_lines::suite::Suite}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Suite.Insts.CoreMarkerCopy : core.marker.Copy suite.Suite := {
  cloneInst := suite.Suite.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_lines::suite::{impl core::marker::StructuralPartialEq for moulin_lines::suite::Suite}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Suite.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq suite.Suite := {
}

/-- [moulin_lines::suite::{impl core::cmp::PartialEq<moulin_lines::suite::Suite> for moulin_lines::suite::Suite}::eq]:
    Source: 'moulin/lines/src/suite.rs' -/
def _root_.moulin_lines.suite.Suite.Insts.CoreCmpPartialEqSuite.eq
  (self : suite.Suite) (other : suite.Suite) : Result Bool := do
  let b ←
    profile.Profile.Insts.CoreCmpPartialEqProfile.eq self.profile other.profile
  if b
  then
    let b1 ←
      moulin_core.params.Params.Insts.CoreCmpPartialEqParams.eq self.params
        other.params
    if b1
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
        self.thresholds other.thresholds
    else ok false
  else ok false

/-- Trait implementation: [moulin_lines::suite::{impl core::cmp::PartialEq<moulin_lines::suite::Suite> for moulin_lines::suite::Suite}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
impl_def suite.Suite.Insts.CoreCmpPartialEqSuite : core.cmp.PartialEq
  suite.Suite suite.Suite := {
  eq := suite.Suite.Insts.CoreCmpPartialEqSuite.eq
  ne := core.cmp.PartialEq.ne.trait_default
    suite.Suite.Insts.CoreCmpPartialEqSuite
}

/-- [moulin_lines::suite::{impl core::cmp::Eq for moulin_lines::suite::Suite}::assert_fields_are_eq]:
    Source: 'moulin/lines/src/suite.rs' -/
def _root_.moulin_lines.suite.Suite.Insts.CoreCmpEq.assert_fields_are_eq
  (self : suite.Suite) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_lines::suite::{impl core::cmp::Eq for moulin_lines::suite::Suite}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Suite.Insts.CoreCmpEq : core.cmp.Eq suite.Suite := {
  partialEqInst := suite.Suite.Insts.CoreCmpPartialEqSuite
  assert_fields_are_eq := suite.Suite.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_lines::suite::SUITE_18]
    Source: 'moulin/lines/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.suite.SUITE_18 : Result suite.Suite := do
  let i ← 715#u64 <<< 44#i32
  let g ← moulin_core.gauss.Gaussian.plus 20#usize i
  let i1 ← 925#u64 <<< 41#i32
  let g1 ← moulin_core.gauss.Gaussian.plus 19#usize i1
  ok
    {
      profile := profile.D18,
      params :=
        {
          id := 18#u32,
          signers := 128#u32,
          key := moulin_core.params.KeyDist.Fips204,
          scales := (Array.make 2#usize [ 5#i64, 20#i64 ]),
          lifts := (Array.make 2#usize [ 196608#u64, 49152#u64 ]),
          widths := (Array.make 2#usize [ 129339#u64, 20477#u64 ]),
          caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
          window :=
            (Array.make 2#usize [ 1348691429588#u64, 10692616742653#u64 ]),
          margin := 122#i32,
          dithers := (Array.make 2#usize [ g, g1 ])
        },
      thresholds :=
        (Array.make 13#usize [
          35171180431874#u64, 35157988778625#u64, 35131605498088#u64,
          35078839144703#u64, 34973308099424#u64, 34762259299995#u64,
          34340268004762#u64, 33497135030854#u64, 31817640115096#u64,
          28512002006738#u64, 22302893581649#u64, 14593915081228#u64,
          2585452528077#u64
          ])
    }

/-- [moulin_lines::suite::SUITE_35]
    Source: 'moulin/lines/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.suite.SUITE_35 : Result suite.Suite := do
  let i ← 506#u64 <<< 45#i32
  let g ← moulin_core.gauss.Gaussian.plus 20#usize i
  let i1 ← 505#u64 <<< 43#i32
  let g1 ← moulin_core.gauss.Gaussian.plus 19#usize i1
  ok
    {
      profile := profile.D35,
      params :=
        {
          id := 35#u32,
          signers := 128#u32,
          key := moulin_core.params.KeyDist.Fips204,
          scales := (Array.make 2#usize [ 5#i64, 20#i64 ]),
          lifts := (Array.make 2#usize [ 196608#u64, 49152#u64 ]),
          widths := (Array.make 2#usize [ 172539#u64, 41236#u64 ]),
          caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
          window :=
            (Array.make 2#usize [ 1288059903825#u64, 10805795590743#u64 ]),
          margin := 122#i32,
          dithers := (Array.make 2#usize [ g, g1 ])
        },
      thresholds :=
        (Array.make 13#usize [
          35169901046125#u64, 35155430008313#u64, 35126487966962#u64,
          35068604158426#u64, 34952838734651#u64, 34721325432219#u64,
          34258439147933#u64, 33333787853718#u64, 31493414357675#u64,
          27882808206866#u64, 21184173587000#u64, 12685793914977#u64,
          1985080093353#u64
          ])
    }

/-- Trait implementation: [moulin_lines::suite::{impl moulin_lines::suite::sealed::Sealed for moulin_lines::suite::Of18}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Of18.Insts.Moulin_linesSuiteSealedSealed : suite.sealed.Sealed
  suite.Of18 := {
}

/-- Trait implementation: [moulin_lines::suite::{impl moulin_lines::suite::sealed::Sealed for moulin_lines::suite::Of35}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Of35.Insts.Moulin_linesSuiteSealedSealed : suite.sealed.Sealed
  suite.Of35 := {
}

/-- [moulin_lines::suite::{impl moulin_lines::suite::Accepted for moulin_lines::suite::Of18}::SUITE]
    Source: 'moulin/lines/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.suite.Of18.Insts.Moulin_linesSuiteAccepted.SUITE : Result suite.Suite :=
  suite.SUITE_18

/-- Trait implementation: [moulin_lines::suite::{impl moulin_lines::suite::Accepted for moulin_lines::suite::Of18}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Of18.Insts.Moulin_linesSuiteAccepted : suite.Accepted suite.Of18 := {
  SUITE := suite.Of18.Insts.Moulin_linesSuiteAccepted.SUITE
  sealedSealedInst := suite.Of18.Insts.Moulin_linesSuiteSealedSealed
}

/-- [moulin_lines::suite::{impl moulin_lines::suite::Accepted for moulin_lines::suite::Of35}::SUITE]
    Source: 'moulin/lines/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.suite.Of35.Insts.Moulin_linesSuiteAccepted.SUITE : Result suite.Suite :=
  suite.SUITE_35

/-- Trait implementation: [moulin_lines::suite::{impl moulin_lines::suite::Accepted for moulin_lines::suite::Of35}]
    Source: 'moulin/lines/src/suite.rs' -/
@[reducible]
def _root_.moulin_lines.suite.Of35.Insts.Moulin_linesSuiteAccepted : suite.Accepted suite.Of35 := {
  SUITE := suite.Of35.Insts.Moulin_linesSuiteAccepted.SUITE
  sealedSealedInst := suite.Of35.Insts.Moulin_linesSuiteSealedSealed
}

end moulin_lines
