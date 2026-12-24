-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
import Rust.MoulinLines.Funs.CoreSrcArrayEquality
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::profile::KINDS]
    Source: 'moulin/lines/src/profile.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.profile.KINDS : Std.Usize := 3#usize

/-- [moulin_lines::profile::DIVISOR]
    Source: 'moulin/lines/src/profile.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.profile.DIVISOR : Std.U64 := 4#u64

/-- [moulin_lines::profile::SHORT]
    Source: 'moulin/lines/src/profile.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.profile.SHORT : Std.Usize := 4#usize

/-- [moulin_lines::profile::RUNS]
    Source: 'moulin/lines/src/profile.rs' -/
@[global_simps, irreducible] def _root_.moulin_lines.profile.RUNS : Std.Usize := 6#usize

/-- [moulin_lines::profile::{impl core::clone::Clone for moulin_lines::profile::Profile}::clone]:
    Source: 'moulin/lines/src/profile.rs' -/
def _root_.moulin_lines.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- Trait implementation: [moulin_lines::profile::{impl core::clone::Clone for moulin_lines::profile::Profile}]
    Source: 'moulin/lines/src/profile.rs' -/
@[reducible]
def _root_.moulin_lines.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_lines::profile::{impl core::marker::Copy for moulin_lines::profile::Profile}]
    Source: 'moulin/lines/src/profile.rs' -/
@[reducible]
def _root_.moulin_lines.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_lines::profile::{impl core::marker::StructuralPartialEq for moulin_lines::profile::Profile}]
    Source: 'moulin/lines/src/profile.rs' -/
@[reducible]
def _root_.moulin_lines.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- [moulin_lines::profile::{impl core::cmp::PartialEq<moulin_lines::profile::Profile> for moulin_lines::profile::Profile}::eq]:
    Source: 'moulin/lines/src/profile.rs' -/
def _root_.moulin_lines.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.own_short = other.own_short
  then
    if self.own_long = other.own_long
    then
      if self.variance = other.variance
      then
        if self.noise = other.noise
        then
          if self.prime = other.prime
          then
            if self.levels = other.levels
            then
              if self.directions = other.directions
              then
                if self.mixed = other.mixed
                then
                  let b ←
                    core.array.equality.PartialEqArray.eq
                      core.cmp.PartialEqUsize self.counts other.counts
                  if b
                  then
                    let b1 ←
                      core.array.equality.PartialEqArray.eq
                        (Array.Insts.CoreCmpPartialEqArray 6#usize
                        core.cmp.PartialEqU64) self.weights other.weights
                    if b1
                    then
                      let b2 ←
                        core.array.equality.PartialEqArray.eq
                          (Array.Insts.CoreCmpPartialEqArray 6#usize
                          core.cmp.PartialEqUsize) self.lengths other.lengths
                      if b2
                      then ok (self.attempts = other.attempts)
                      else ok false
                    else ok false
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_lines::profile::{impl core::cmp::PartialEq<moulin_lines::profile::Profile> for moulin_lines::profile::Profile}]
    Source: 'moulin/lines/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- [moulin_lines::profile::{impl core::cmp::Eq for moulin_lines::profile::Profile}::assert_fields_are_eq]:
    Source: 'moulin/lines/src/profile.rs' -/
def _root_.moulin_lines.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_lines::profile::{impl core::cmp::Eq for moulin_lines::profile::Profile}]
    Source: 'moulin/lines/src/profile.rs' -/
@[reducible]
def _root_.moulin_lines.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_lines::profile::D18]
    Source: 'moulin/lines/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.profile.D18 : profile.Profile :=
  {
    prime := 193#usize,
    levels := 97#usize,
    directions := 18#usize,
    mixed := 11#usize,
    counts := (Array.make 3#usize [ 12773#usize, 23385#usize, 1009#usize ]),
    weights :=
      (Array.make 3#usize [
        Array.make 6#usize [ 8#u64, 12#u64, 11#u64, 12#u64, 7#u64, 0#u64 ],
        Array.make 6#usize [ 8#u64, 6#u64, 4#u64, 0#u64, 9#u64, 0#u64 ],
        Array.make 6#usize [ 8#u64, 7#u64, 4#u64, 10#u64, 4#u64, 0#u64 ]
        ]),
    lengths :=
      (Array.make 3#usize [
        Array.make 6#usize [
          80#usize, 2#usize, 8#usize, 1#usize, 2#usize, 0#usize
          ],
        Array.make 6#usize [
          11#usize, 5#usize, 4#usize, 1#usize, 70#usize, 2#usize
          ],
        Array.make 6#usize [
          60#usize, 2#usize, 3#usize, 26#usize, 2#usize, 0#usize
          ]
        ]),
    own_short := 40#u64,
    own_long := 22#u64,
    attempts := 238#usize,
    variance := 477308375200#u64,
    noise := 165#u64
  }

/-- [moulin_lines::profile::D35]
    Source: 'moulin/lines/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.profile.D35 : profile.Profile :=
  {
    prime := 139#usize,
    levels := 93#usize,
    directions := 35#usize,
    mixed := 21#usize,
    counts := (Array.make 3#usize [ 1604#usize, 0#usize, 17322#usize ]),
    weights :=
      (Array.make 3#usize [
        Array.make 6#usize [ 7#u64, 8#u64, 9#u64, 11#u64, 0#u64, 0#u64 ],
        Array.make 6#usize [ 11#u64, 10#u64, 8#u64, 7#u64, 0#u64, 0#u64 ],
        Array.make 6#usize [ 11#u64, 10#u64, 8#u64, 7#u64, 0#u64, 0#u64 ]
        ]),
    lengths :=
      (Array.make 3#usize [
        Array.make 6#usize [
          6#usize, 68#usize, 12#usize, 3#usize, 0#usize, 0#usize
          ],
        Array.make 6#usize [
          1#usize, 8#usize, 76#usize, 4#usize, 0#usize, 0#usize
          ],
        Array.make 6#usize [
          1#usize, 8#usize, 76#usize, 4#usize, 0#usize, 0#usize
          ]
        ]),
    own_short := 40#u64,
    own_long := 21#u64,
    attempts := 240#usize,
    variance := 435109509120#u64,
    noise := 24#u64
  }

end moulin_lines
