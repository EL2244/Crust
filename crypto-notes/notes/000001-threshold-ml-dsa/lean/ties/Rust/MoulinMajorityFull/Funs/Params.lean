-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::params::PART_1]
    Source: 'moulin/majority-full/src/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.params.PART_1 : Std.Usize := 5#usize

/-- [moulin_majority_full::params::{moulin_majority_full::params::Params}::lift]:
    Source: 'moulin/majority-full/src/params.rs' -/
def _root_.moulin_majority_full.params.Params.lift
  (self : params.Params) (g : Std.Usize) : Result Std.U64 := do
  let i ← 256#usize * params.PART_1
  if g >= i
  then Array.index_usize self.lifts 1#usize
  else Array.index_usize self.lifts 0#usize

/-- [moulin_majority_full::params::POLYNOMIALS]
    Source: 'moulin/majority-full/src/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.params.POLYNOMIALS : Std.Usize := 11#usize

/-- [moulin_majority_full::params::{moulin_majority_full::params::Params}::scale]:
    Source: 'moulin/majority-full/src/params.rs' -/
def _root_.moulin_majority_full.params.Params.scale
  (self : params.Params) (b : Std.Usize) : Result Std.I64 := do
  if b >= params.PART_1
  then Array.index_usize self.scales 1#usize
  else Array.index_usize self.scales 0#usize

/-- [moulin_majority_full::params::PARAM_SETS]
    Source: 'moulin/majority-full/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.params.PARAM_SETS : Array params.Params 1#usize :=
  Array.make 1#usize [
    {
      id := 32#u32,
      scales := (Array.make 2#usize [ 5#i64, 20#i64 ]),
      lifts := (Array.make 2#usize [ 196608#u64, 49152#u64 ]),
      widths := (Array.make 2#usize [ 72303#u64, 11447#u64 ]),
      caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
      window := (Array.make 2#usize [ 1341888974713#u64, 10705314658420#u64 ]),
      margin := 122#i32
    }
    ]

/-- [moulin_majority_full::params::named]: loop body 0:
    Source: 'moulin/majority-full/src/lib.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.params.named_loop.body
  (id : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize (Option params.Params))
  := do
  let s ← lift (Array.to_slice params.PARAM_SETS)
  let i1 := Slice.len s
  if i < i1
  then
    let p ← Array.index_usize params.PARAM_SETS i
    let i2 ← lift (UScalar.cast .Usize p.id)
    if i2 = id
    then let p1 ← Array.index_usize params.PARAM_SETS i
         ok (done (some p1))
    else let i3 ← i + 1#usize
         ok (cont i3)
  else ok (done none)

/-- [moulin_majority_full::params::named]: loop 0:
    Source: 'moulin/majority-full/src/lib.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.params.named_loop
  (id : Std.Usize) (i : Std.Usize) : Result (Option params.Params) := do
  loop
    (fun i1 => params.named_loop.body id i1)
    i

/-- [moulin_majority_full::params::named]:
    Source: 'moulin/majority-full/src/params.rs' -/
@[reducible]
def _root_.moulin_majority_full.params.named (id : Std.Usize) : Result (Option params.Params) := do
  params.named_loop id 0#usize

/-- [moulin_majority_full::params::KEY_TRITS]
    Source: 'moulin/majority-full/src/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.params.KEY_TRITS : Std.Usize := 5632#usize

/-- [moulin_majority_full::params::{impl core::clone::Clone for moulin_majority_full::params::Params}::clone]:
    Source: 'moulin/majority-full/src/params.rs' -/
def _root_.moulin_majority_full.params.Params.Insts.CoreCloneClone.clone
  (self : params.Params) : Result params.Params := do
  ok self

/-- Trait implementation: [moulin_majority_full::params::{impl core::clone::Clone for moulin_majority_full::params::Params}]
    Source: 'moulin/majority-full/src/params.rs' -/
@[reducible]
def _root_.moulin_majority_full.params.Params.Insts.CoreCloneClone : core.clone.Clone params.Params := {
  clone := params.Params.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::params::{impl core::marker::Copy for moulin_majority_full::params::Params}]
    Source: 'moulin/majority-full/src/params.rs' -/
@[reducible]
def _root_.moulin_majority_full.params.Params.Insts.CoreMarkerCopy : core.marker.Copy params.Params := {
  cloneInst := params.Params.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::params::{impl core::marker::StructuralPartialEq for moulin_majority_full::params::Params}]
    Source: 'moulin/majority-full/src/params.rs' -/
@[reducible]
def _root_.moulin_majority_full.params.Params.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Params := {
}

/-- [moulin_majority_full::params::{impl core::cmp::PartialEq<moulin_majority_full::params::Params> for moulin_majority_full::params::Params}::eq]:
    Source: 'moulin/majority-full/src/params.rs' -/
def _root_.moulin_majority_full.params.Params.Insts.CoreCmpPartialEqParams.eq
  (self : params.Params) (other : params.Params) : Result Bool := do
  if self.id = other.id
  then
    if self.margin = other.margin
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 self.scales
          other.scales
      if b
      then
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
            self.lifts other.lifts
        if b1
        then
          let b2 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
              self.widths other.widths
          if b2
          then
            let b3 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                self.caps other.caps
            if b3
            then
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                self.window other.window
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority_full::params::{impl core::cmp::PartialEq<moulin_majority_full::params::Params> for moulin_majority_full::params::Params}]
    Source: 'moulin/majority-full/src/params.rs' -/
@[reducible]
impl_def params.Params.Insts.CoreCmpPartialEqParams : core.cmp.PartialEq
  params.Params params.Params := {
  eq := params.Params.Insts.CoreCmpPartialEqParams.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Params.Insts.CoreCmpPartialEqParams
}

/-- [moulin_majority_full::params::{impl core::cmp::Eq for moulin_majority_full::params::Params}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/params.rs' -/
def _root_.moulin_majority_full.params.Params.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Params) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::params::{impl core::cmp::Eq for moulin_majority_full::params::Params}]
    Source: 'moulin/majority-full/src/params.rs' -/
@[reducible]
def _root_.moulin_majority_full.params.Params.Insts.CoreCmpEq : core.cmp.Eq params.Params := {
  partialEqInst := params.Params.Insts.CoreCmpPartialEqParams
  assert_fields_are_eq := params.Params.Insts.CoreCmpEq.assert_fields_are_eq
}

end moulin_majority_full
