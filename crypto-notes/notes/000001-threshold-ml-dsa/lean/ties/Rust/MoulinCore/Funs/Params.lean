-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Gauss
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::params::{impl core::clone::Clone for moulin_core::params::Params}::clone]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.Params.Insts.CoreCloneClone.clone
  (self : params.Params) : Result params.Params := do
  ok self

/-- Trait implementation: [moulin_core::params::{impl core::clone::Clone for moulin_core::params::Params}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.Params.Insts.CoreCloneClone : core.clone.Clone params.Params := {
  clone := params.Params.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::params::{impl core::marker::Copy for moulin_core::params::Params}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.Params.Insts.CoreMarkerCopy : core.marker.Copy params.Params := {
  cloneInst := params.Params.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::params::{impl core::marker::StructuralPartialEq for moulin_core::params::Params}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.Params.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.Params := {
}

/-- [moulin_core::params::{impl core::cmp::PartialEq<moulin_core::params::KeyDist> for moulin_core::params::KeyDist}::eq]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq
  (self : params.KeyDist) (other : params.KeyDist) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_core::params::{impl core::cmp::PartialEq<moulin_core::params::Params> for moulin_core::params::Params}::eq]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.Params.Insts.CoreCmpPartialEqParams.eq
  (self : params.Params) (other : params.Params) : Result Bool := do
  if self.id = other.id
  then
    if self.signers = other.signers
    then
      if self.margin = other.margin
      then
        let b ←
          params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq self.key other.key
        if b
        then
          let b1 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64
              self.scales other.scales
          if b1
          then
            let b2 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                self.lifts other.lifts
            if b2
            then
              let b3 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                  self.widths other.widths
              if b3
              then
                let b4 ←
                  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                    self.caps other.caps
                if b4
                then
                  let b5 ←
                    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                      self.window other.window
                  if b5
                  then
                    core.array.equality.PartialEqArray.eq
                      gauss.widths.Gaussian.Insts.CoreCmpPartialEqGaussian
                      self.dithers other.dithers
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_core::params::{impl core::cmp::PartialEq<moulin_core::params::Params> for moulin_core::params::Params}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
impl_def params.Params.Insts.CoreCmpPartialEqParams : core.cmp.PartialEq
  params.Params params.Params := {
  eq := params.Params.Insts.CoreCmpPartialEqParams.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.Params.Insts.CoreCmpPartialEqParams
}

/-- [moulin_core::params::{impl core::cmp::Eq for moulin_core::params::Params}::assert_fields_are_eq]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.Params.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.Params) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::params::{impl core::cmp::Eq for moulin_core::params::Params}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.Params.Insts.CoreCmpEq : core.cmp.Eq params.Params := {
  partialEqInst := params.Params.Insts.CoreCmpPartialEqParams
  assert_fields_are_eq := params.Params.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::params::WIDE_LARGE]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.WIDE_LARGE : Result params.Params := do
  let i ← 508#u64 <<< 44#i32
  let g ← gauss.Gaussian.plus 20#usize i
  let i1 ← 830#u64 <<< 41#i32
  let g1 ← gauss.Gaussian.plus 19#usize i1
  ok
    {
      id := 128#u32,
      signers := 128#u32,
      key := params.KeyDist.Wide,
      scales := (Array.make 2#usize [ 5#i64, 30#i64 ]),
      lifts := (Array.make 2#usize [ 196608#u64, 32768#u64 ]),
      widths := (Array.make 2#usize [ 101400#u64, 18780#u64 ]),
      caps := (Array.make 2#usize [ 250040#u64, 3600000000#u64 ]),
      window := (Array.make 2#usize [ 1516013002906#u64, 10380283139127#u64 ]),
      margin := 122#i32,
      dithers := (Array.make 2#usize [ g, g1 ])
    }

/-- [moulin_core::params::WIDE_SMALL]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.WIDE_SMALL : Result params.Params := do
  let i ← 715#u64 <<< 44#i32
  let g ← gauss.Gaussian.plus 20#usize i
  let i1 ← 925#u64 <<< 41#i32
  let g1 ← gauss.Gaussian.plus 19#usize i1
  ok
    {
      id := 32#u32,
      signers := 32#u32,
      key := params.KeyDist.Wide,
      scales := (Array.make 2#usize [ 4#i64, 20#i64 ]),
      lifts := (Array.make 2#usize [ 245760#u64, 49152#u64 ]),
      widths := (Array.make 2#usize [ 64610#u64, 10230#u64 ]),
      caps := (Array.make 2#usize [ 205062#u64, 2441406250#u64 ]),
      window := (Array.make 2#usize [ 1101273326709#u64, 11154463868027#u64 ]),
      margin := 122#i32,
      dithers := (Array.make 2#usize [ g, g1 ])
    }

/-- [moulin_core::params::FIPS_LARGE]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.FIPS_LARGE : Result params.Params := do
  let i ← 658#u64 <<< 44#i32
  let g ← gauss.Gaussian.plus 20#usize i
  let i1 ← 754#u64 <<< 41#i32
  let g1 ← gauss.Gaussian.plus 19#usize i1
  ok
    {
      id := 2#u32,
      signers := 128#u32,
      key := params.KeyDist.Fips204,
      scales := (Array.make 2#usize [ 6#i64, 24#i64 ]),
      lifts := (Array.make 2#usize [ 163840#u64, 40960#u64 ]),
      widths := (Array.make 2#usize [ 121404#u64, 17471#u64 ]),
      caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
      window := (Array.make 2#usize [ 1608560234020#u64, 10207528307714#u64 ]),
      margin := 122#i32,
      dithers := (Array.make 2#usize [ g, g1 ])
    }

/-- [moulin_core::params::FIPS_SMALL]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.FIPS_SMALL : Result params.Params := do
  let i ← 715#u64 <<< 44#i32
  let g ← gauss.Gaussian.plus 20#usize i
  let i1 ← 925#u64 <<< 41#i32
  let g1 ← gauss.Gaussian.plus 19#usize i1
  ok
    {
      id := 1#u32,
      signers := 40#u32,
      key := params.KeyDist.Fips204,
      scales := (Array.make 2#usize [ 5#i64, 20#i64 ]),
      lifts := (Array.make 2#usize [ 196608#u64, 49152#u64 ]),
      widths := (Array.make 2#usize [ 72303#u64, 11447#u64 ]),
      caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
      window := (Array.make 2#usize [ 1341888974713#u64, 10705314658420#u64 ]),
      margin := 122#i32,
      dithers := (Array.make 2#usize [ g, g1 ])
    }

/-- [moulin_core::params::PARAM_SETS]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.PARAM_SETS : Result (Array params.Params 4#usize) := do
  let p ← params.FIPS_SMALL
  let p1 ← params.FIPS_LARGE
  let p2 ← params.WIDE_SMALL
  let p3 ← params.WIDE_LARGE
  ok (Array.make 4#usize [ p, p1, p2, p3 ])

/-- [moulin_core::params::named]: loop body 0:
    Source: 'moulin/core/src/lib.rs' -/
@[rust_loop_body]
def _root_.moulin_core.params.named_loop.body
  (id : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize (Option params.Params))
  := do
  let a ← params.PARAM_SETS
  let s ← lift (Array.to_slice a)
  let i1 := Slice.len s
  if i < i1
  then
    let a1 ← params.PARAM_SETS
    let p ← Array.index_usize a1 i
    let i2 ← lift (UScalar.cast .Usize p.id)
    if i2 = id
    then
      let a2 ← params.PARAM_SETS
      let p1 ← Array.index_usize a2 i
      ok (done (some p1))
    else let i3 ← i + 1#usize
         ok (cont i3)
  else ok (done none)

/-- [moulin_core::params::named]: loop 0:
    Source: 'moulin/core/src/lib.rs' -/
@[rust_loop]
def _root_.moulin_core.params.named_loop
  (id : Std.Usize) (i : Std.Usize) : Result (Option params.Params) := do
  loop
    (fun i1 => params.named_loop.body id i1)
    i

/-- [moulin_core::params::named]:
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.named (id : Std.Usize) : Result (Option params.Params) := do
  params.named_loop id 0#usize

/-- [moulin_core::params::PART_1]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.params.PART_1 : Std.Usize := 5#usize

/-- [moulin_core::params::POLYNOMIALS]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.params.POLYNOMIALS : Std.Usize := 11#usize

/-- [moulin_core::params::{moulin_core::params::Params}::scale]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.Params.scale
  (self : params.Params) (b : Std.Usize) : Result Std.I64 := do
  if b >= params.PART_1
  then Array.index_usize self.scales 1#usize
  else Array.index_usize self.scales 0#usize

/-- [moulin_core::params::{moulin_core::params::Params}::lift]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.Params.lift
  (self : params.Params) (g : Std.Usize) : Result Std.U64 := do
  let i ← 256#usize * params.PART_1
  if g >= i
  then Array.index_usize self.lifts 1#usize
  else Array.index_usize self.lifts 0#usize

/-- [moulin_core::params::WIDE_KEY_SIGNS]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.WIDE_KEY_SIGNS : Std.Usize := 12544#usize

/-- [moulin_core::params::WIDE_S1]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.WIDE_S1 : Array Std.I64 5#usize :=
  Array.make 5#usize [ 1#i64, 2#i64, 4#i64, 8#i64, 15#i64 ]

/-- [moulin_core::params::WIDE_S2]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.WIDE_S2 : Array Std.I64 4#usize :=
  Array.make 4#usize [ 1#i64, 1#i64, 2#i64, 2#i64 ]

/-- [moulin_core::params::{impl core::clone::Clone for moulin_core::params::KeyDist}::clone]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.KeyDist.Insts.CoreCloneClone.clone
  (self : params.KeyDist) : Result params.KeyDist := do
  ok self

/-- Trait implementation: [moulin_core::params::{impl core::clone::Clone for moulin_core::params::KeyDist}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.KeyDist.Insts.CoreCloneClone : core.clone.Clone params.KeyDist := {
  clone := params.KeyDist.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::params::{impl core::marker::Copy for moulin_core::params::KeyDist}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.KeyDist.Insts.CoreMarkerCopy : core.marker.Copy params.KeyDist := {
  cloneInst := params.KeyDist.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::params::{impl core::marker::StructuralPartialEq for moulin_core::params::KeyDist}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.KeyDist.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq params.KeyDist := {
}

/-- Trait implementation: [moulin_core::params::{impl core::cmp::PartialEq<moulin_core::params::KeyDist> for moulin_core::params::KeyDist}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
impl_def params.KeyDist.Insts.CoreCmpPartialEqKeyDist : core.cmp.PartialEq
  params.KeyDist params.KeyDist := {
  eq := params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq
  ne := core.cmp.PartialEq.ne.trait_default
    params.KeyDist.Insts.CoreCmpPartialEqKeyDist
}

/-- [moulin_core::params::{impl core::cmp::Eq for moulin_core::params::KeyDist}::assert_fields_are_eq]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.KeyDist.Insts.CoreCmpEq.assert_fields_are_eq
  (self : params.KeyDist) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::params::{impl core::cmp::Eq for moulin_core::params::KeyDist}]
    Source: 'moulin/core/src/params.rs' -/
@[reducible]
def _root_.moulin_core.params.KeyDist.Insts.CoreCmpEq : core.cmp.Eq params.KeyDist := {
  partialEqInst := params.KeyDist.Insts.CoreCmpPartialEqKeyDist
  assert_fields_are_eq := params.KeyDist.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::params::for_signers]: loop body 0:
    Source: 'moulin/core/src/params.rs' -/
@[rust_loop_body]
def _root_.moulin_core.params.for_signers_loop.body
  (key : params.KeyDist) (signers : Std.Usize) (found : Option params.Params)
  (i : Std.Usize) :
  Result (ControlFlow ((Option params.Params) × Std.Usize) (Option
    params.Params))
  := do
  if i > 0#usize
  then
    let i1 ← i - 1#usize
    let a ← params.PARAM_SETS
    let set ← Array.index_usize a i1
    let b ← params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq set.key key
    if b
    then
      let b1 ←
        params.KeyDist.Insts.CoreCmpPartialEqKeyDist.eq key
          params.KeyDist.Fips204
      if b1
      then
        let i2 ← lift (UScalar.cast .Usize set.signers)
        if signers <= i2
        then ok (cont (some set, i1))
        else ok (cont (found, i1))
      else ok (cont (found, i1))
    else ok (cont (found, i1))
  else ok (done found)

/-- [moulin_core::params::for_signers]: loop 0:
    Source: 'moulin/core/src/params.rs' -/
@[rust_loop]
def _root_.moulin_core.params.for_signers_loop
  (key : params.KeyDist) (signers : Std.Usize) (found : Option params.Params)
  (i : Std.Usize) :
  Result (Option params.Params)
  := do
  loop
    (fun (found1, i1) => params.for_signers_loop.body key signers found1 i1)
    (found, i)

/-- [moulin_core::params::for_signers]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.for_signers
  (key : params.KeyDist) (signers : Std.Usize) :
  Result (Option params.Params)
  := do
  let a ← params.PARAM_SETS
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  params.for_signers_loop key signers none i

/-- [moulin_core::params::FIPS_SMALL_NARROW]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.FIPS_SMALL_NARROW : Result params.Params := do
  let i ← 661#u64 <<< 43#i32
  let g ← gauss.Gaussian.plus 20#usize i
  let i1 ← 651#u64 <<< 41#i32
  let g1 ← gauss.Gaussian.plus 19#usize i1
  ok
    {
      id := 3#u32,
      signers := 70#u32,
      key := params.KeyDist.Fips204,
      scales := (Array.make 2#usize [ 5#i64, 20#i64 ]),
      lifts := (Array.make 2#usize [ 196608#u64, 49152#u64 ]),
      widths := (Array.make 2#usize [ 59657#u64, 11640#u64 ]),
      caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
      window := (Array.make 2#usize [ 1341888974713#u64, 10705314658420#u64 ]),
      margin := 122#i32,
      dithers := (Array.make 2#usize [ g, g1 ])
    }

/-- [moulin_core::params::FIPS_LARGE_NARROW]
    Source: 'moulin/core/src/params.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.params.FIPS_LARGE_NARROW : Result params.Params := do
  let i ← 527#u64 <<< 44#i32
  let g ← gauss.Gaussian.plus 20#usize i
  let i1 ← 509#u64 <<< 41#i32
  let g1 ← gauss.Gaussian.plus 19#usize i1
  ok
    {
      id := 4#u32,
      signers := 128#u32,
      key := params.KeyDist.Fips204,
      scales := (Array.make 2#usize [ 6#i64, 24#i64 ]),
      lifts := (Array.make 2#usize [ 163840#u64, 40960#u64 ]),
      widths := (Array.make 2#usize [ 103884#u64, 13503#u64 ]),
      caps := (Array.make 2#usize [ 181888#u64, 3184000000#u64 ]),
      window := (Array.make 2#usize [ 1608560234020#u64, 10207528307714#u64 ]),
      margin := 122#i32,
      dithers := (Array.make 2#usize [ g, g1 ])
    }

/-- [moulin_core::params::narrow_for_signers]:
    Source: 'moulin/core/src/params.rs' -/
def _root_.moulin_core.params.narrow_for_signers
  (signers : Std.Usize) : Result (Option params.Params) := do
  let p ← params.FIPS_SMALL_NARROW
  let i ← lift (UScalar.cast .Usize p.signers)
  if signers <= i
  then let p1 ← params.FIPS_SMALL_NARROW
       ok (some p1)
  else
    let p1 ← params.FIPS_LARGE_NARROW
    let i1 ← lift (UScalar.cast .Usize p1.signers)
    if signers <= i1
    then let p2 ← params.FIPS_LARGE_NARROW
         ok (some p2)
    else ok none

end moulin_core
