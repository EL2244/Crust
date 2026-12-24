-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.CoreSrcOption
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::profile::NONCE]
    Source: 'serac/src/profile.rs' -/
@[global_simps, irreducible] def _root_.serac.profile.NONCE : Std.Usize := 1280#usize

/-- [serac::deposits::GAMMA]
    Source: 'serac/src/deposits.rs' -/
@[global_simps, irreducible] def _root_.serac.deposits.GAMMA : Std.Usize := 128#usize

/-- [serac::profile::{impl core::cmp::PartialEq<serac::profile::Kind> for serac::profile::Kind}::eq]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : profile.Kind) (other : profile.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [serac::sealed::{serac::profile::Profile}::guard]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Profile.guard
  (self : profile.Profile) (program : seed_engine.program.Program)
  (guards : Std.U32) :
  Result seed_engine.program.Program
  := do
  if self.sealed
  then seed_engine.program.sealed.Program.guard program guards false
  else ok program

/-- [serac::sealed::{serac::profile::Profile}::panels]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Profile.panels
  (self : profile.Profile) (parties : seed_engine.program.Parties)
  (guards : Std.U32) :
  Result seed_engine.program.Parties
  := do
  if self.sealed
  then ok { parties with narrow := guards }
  else ok parties

/-- [serac::profile::{serac::profile::Profile}::roles]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.roles
  (self : profile.Profile) (signers : Std.U32) (preparers : Std.U32)
  (turn : Std.Usize) :
  Result (Option nunatak_cores.profile.Roles)
  := do
  let i ← core.num.U32.count_ones signers
  let i1 ← lift (UScalar.cast .Usize i)
  let sizes : Bool ←
    if i1 = self.t
    then
      do
      let i2 ← 1#u32 <<< self.cores.n
      let i3 ← i2 - 1#u32
      ok (preparers = i3)
    else ok false
  if sizes
  then
    let i2 ← lift (~~~ preparers)
    let i3 ← lift (signers &&& i2)
    if i3 != 0#u32
    then ok none
    else
      if turn >= self.t
      then ok none
      else
        let i4 ← lift (~~~ signers)
        let i5 ← lift (preparers &&& i4)
        let order1 ← seed_engine.program.members i5
        let all ← seed_engine.program.members signers
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.Usize) all { start := turn }
        let order2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order1 s
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.Usize) all { «end» := turn }
        let order3 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneUsize order2 s1
        ok (some { signers, preparers, order := order3 })
  else ok none

/-- [serac::profile::{serac::profile::Profile}::fits]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.fits
  (self : profile.Profile) (terms : seed_engine.keys.Terms) : Result Bool := do
  nunatak_cores.profile.Profile.sized self.cores terms

/-- [serac::profile::{serac::profile::Profile}::row]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.row
  (t : Std.Usize) (n : Std.Usize) (f : Std.Usize) (stages : Std.Usize) :
  Result (Option profile.Profile)
  := do
  match n.val with
  | 3 =>
    match f.val with
    | 1 =>
      match t.val with
      | 2 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 3#usize 1#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 1#usize + 1#usize
          if 2#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 2#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 2#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | 3 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 3#usize 1#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 1#usize + 1#usize
          if 3#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 3#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 3#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 5 =>
    match t.val with
    | 3 =>
      match f.val with
      | 2 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 5#usize 2#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 2#usize + 1#usize
          if 3#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 3#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 3#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | 5 =>
      match f.val with
      | 2 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 5#usize 2#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 2#usize + 1#usize
          if 5#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 5#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 5#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 9 =>
    match t.val with
    | 5 =>
      match f.val with
      | 4 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 384#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 384#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 384#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 384#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              1#usize, 18#usize, 10#usize, 10#usize, 384#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 9#usize 4#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 4#usize + 1#usize
          if 5#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 5#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 5#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 4 =>
    match t.val with
    | 3 =>
      match f.val with
      | 1 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              2#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              2#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              2#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              2#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              2#usize, 18#usize, 10#usize, 9#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 4#usize 1#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 1#usize + 1#usize
          if 3#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 3#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 3#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 7 =>
    match t.val with
    | 5 =>
      match f.val with
      | 2 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              3#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              3#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              3#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              3#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              3#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 7#usize 2#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 2#usize + 1#usize
          if 5#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 5#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 5#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 10 =>
    match t.val with
    | 7 =>
      match f.val with
      | 3 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              4#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              4#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              4#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              4#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              4#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 10#usize 3#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 3#usize + 1#usize
          if 7#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 7#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 7#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 13 =>
    match t.val with
    | 9 =>
      match f.val with
      | 4 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              5#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              5#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              5#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              5#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              5#usize, 18#usize, 10#usize, 10#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 13#usize 4#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 4#usize + 1#usize
          if 9#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 9#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 9#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | 25 =>
    match t.val with
    | 17 =>
      match f.val with
      | 8 =>
        let ri ← core.ops.range.RangeInclusive.new 1#usize 3#usize
        let slots ←
          Array.index_usize
            (Array.make 5#usize [
              9#usize, 19#usize, 11#usize, 10#usize, 480#usize
              ]) 0#usize
        let block_digits ←
          Array.index_usize
            (Array.make 5#usize [
              9#usize, 19#usize, 11#usize, 10#usize, 480#usize
              ]) 1#usize
        let cell_bits ←
          Array.index_usize
            (Array.make 5#usize [
              9#usize, 19#usize, 11#usize, 10#usize, 480#usize
              ]) 2#usize
        let kept ←
          Array.index_usize
            (Array.make 5#usize [
              9#usize, 19#usize, 11#usize, 10#usize, 480#usize
              ]) 3#usize
        let scale ←
          Array.index_usize
            (Array.make 5#usize [
              9#usize, 19#usize, 11#usize, 10#usize, 480#usize
              ]) 4#usize
        let b ←
          core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
            core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri stages
        if b
        then
          let i ← kept - 4#usize
          let cores ←
            nunatak_cores.profile.Profile.cores 25#usize 8#usize stages
              (Array.make 4#usize [ block_digits, i, cell_bits, slots ])
          let i1 ← 8#usize + 1#usize
          if 17#usize = i1
          then
            ok (some
              {
                kind := profile.Kind.First,
                t := 17#usize,
                scale,
                cores,
                sealed := false
              })
          else
            ok (some
              {
                kind := profile.Kind.Second,
                t := 17#usize,
                scale,
                cores,
                sealed := false
              })
        else ok none
      | _ => ok none
    | _ => ok none
  | _ => ok none

/-- [serac::profile::{impl core::cmp::PartialEq<serac::profile::Profile> for serac::profile::Profile}::eq]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  (self : profile.Profile) (other : profile.Profile) : Result Bool := do
  if self.sealed = other.sealed
  then
    let b ← profile.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
    if b
    then
      if self.t = other.t
      then
        if self.scale = other.scale
        then
          nunatak_cores.profile.Profile.Insts.CoreCmpPartialEqProfile.eq
            self.cores other.cores
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [serac::profile::{impl core::cmp::PartialEq<serac::profile::Profile> for serac::profile::Profile}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
impl_def profile.Profile.Insts.CoreCmpPartialEqProfile : core.cmp.PartialEq
  profile.Profile profile.Profile := {
  eq := profile.Profile.Insts.CoreCmpPartialEqProfile.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Profile.Insts.CoreCmpPartialEqProfile
}

/-- [serac::profile::{serac::profile::Profile}::valid]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.valid (self : profile.Profile) : Result Bool := do
  if self.sealed
  then profile.Profile.valid { self with sealed := false }
  else
    let o ←
      profile.Profile.row self.t self.cores.n self.cores.f self.cores.stages
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      profile.Profile.Insts.CoreCmpPartialEqProfile o (some self)
partial_fixpoint

/-- [serac::profile::CORE]
    Source: 'serac/src/profile.rs' -/
@[global_simps, irreducible] def _root_.serac.profile.CORE : Std.Usize := 1536#usize

/-- [serac::profile::MOST_ATTEMPTS]
    Source: 'serac/src/profile.rs' -/
@[global_simps, irreducible] def _root_.serac.profile.MOST_ATTEMPTS : Std.Usize := 128#usize

/-- [serac::sealed::{serac::profile::Profile}::seals]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Profile.seals
  (self : profile.Profile) (step : Std.Usize) : Result Bool := do
  if self.sealed
  then
    let b ←
      profile.Kind.Insts.CoreCmpPartialEqKind.eq self.kind profile.Kind.Second
    if b
    then ok (step <= self.cores.stages)
    else ok false
  else ok false

/-- [serac::profile::{impl core::clone::Clone for serac::profile::Profile}::clone]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.Insts.CoreCloneClone.clone
  (self : profile.Profile) : Result profile.Profile := do
  ok self

/-- [serac::profile::{serac::profile::Profile}::dealing]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.dealing (self : profile.Profile) : Result Std.Usize := do
  let chain ← nunatak_cores.profile.Profile.chain self.cores
  let helpers ← self.cores.n - self.t
  let i := alloc.vec.Vec.len chain.lines
  let i1 ← lift (UScalar.cast_fromBool .Usize (i = 1#usize))
  let i2 ← chain.summands - i1
  let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 helpers
  i3 - helpers

/-- [serac::profile::openers]: loop body 0:
    Source: 'serac/src/profile.rs' -/
@[rust_loop_body]
def _root_.serac.profile.openers_loop.body
  (all : Slice Std.Usize) (b : Std.Usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← b + i
    let i2 ← i1 % t
    let i3 ← Slice.index_usize all i2
    let i4 ← 1#u32 <<< i3
    let out1 ← lift (out ||| i4)
    ok (cont (iter1, out1))

/-- [serac::profile::openers]: loop 0:
    Source: 'serac/src/profile.rs' -/
@[rust_loop]
def _root_.serac.profile.openers_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (b : Std.Usize) (t : Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => profile.openers_loop.body all b t iter1 out1)
    (iter, out)

/-- [serac::profile::openers]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.openers
  (all : Slice Std.Usize) (b : Std.Usize) (t : Std.Usize) :
  Result Std.U32
  := do
  let i ← t / 2#usize
  let i1 ← i + 1#usize
  profile.openers_loop { start := 0#usize, «end» := i1 } all b t 0#u32

/-- [serac::profile::{serac::profile::Profile}::parts]: loop body 0:
    Source: 'serac/src/profile.rs' -/
@[rust_loop_body]
def _root_.serac.profile.Profile.parts_loop.body
  (self : profile.Profile) (n : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Std.U32))) (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← b * n
    let i1 ← i / self.t
    let i2 ← b + 1#usize
    let i3 ← i2 * n
    let i4 ← i3 / self.t
    let i5 ← b * n
    let i6 ← i5 / self.t
    let i7 ← i4 - i6
    let s := alloc.vec.Vec.deref all
    let i8 ← profile.openers s b self.t
    let out1 ← alloc.vec.Vec.push out (i1, i7, i8)
    ok (cont (iter1, out1))

/-- [serac::profile::{serac::profile::Profile}::parts]: loop 0:
    Source: 'serac/src/profile.rs' -/
@[rust_loop]
def _root_.serac.profile.Profile.parts_loop
  (self : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (n : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  loop
    (fun (iter1, out1) => profile.Profile.parts_loop.body self n all iter1
      out1)
    (iter, out)

/-- [serac::profile::{serac::profile::Profile}::parts]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.parts
  (self : profile.Profile) (signers : Std.U32) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  := do
  let n ← nunatak_cores.profile.Profile.block self.cores
  let all ← seed_engine.program.members signers
  let b ←
    profile.Kind.Insts.CoreCmpPartialEqKind.eq self.kind profile.Kind.First
  if b
  then
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (0#usize, n, signers) ] :
        Array (Std.Usize × Std.Usize × Std.U32) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  else
    let out :=
      alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize × Std.U32) self.t
    profile.Profile.parts_loop self { start := 0#usize, «end» := self.t } n all
      out

/-- [serac::sealed::FLAG]
    Source: 'serac/src/sealed.rs' -/
@[global_simps, irreducible] def _root_.serac.sealed.FLAG : Std.U8 := 128#u8

/-- [serac::profile::VERSION]
    Source: 'serac/src/profile.rs' -/
@[global_simps, irreducible] def _root_.serac.profile.VERSION : Std.U8 := 1#u8

/-- [serac::profile::{serac::profile::Profile}::encode]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.encode
  (self : profile.Profile) : Result (Array Std.U8 5#usize) := do
  if self.sealed
  then
    let a ← profile.Profile.encode { self with sealed := false }
    let t ← Array.index_usize a 0#usize
    let n ← Array.index_usize a 1#usize
    let f ← Array.index_usize a 2#usize
    let stages ← Array.index_usize a 3#usize
    let version ← Array.index_usize a 4#usize
    let i ← lift (version ||| sealed.FLAG)
    ok (Array.make 5#usize [ t, n, f, stages, i ])
  else
    let i ← lift (UScalar.cast .U8 self.t)
    let i1 ← lift (UScalar.cast .U8 self.cores.n)
    let i2 ← lift (UScalar.cast .U8 self.cores.f)
    let i3 ← lift (UScalar.cast .U8 self.cores.stages)
    ok (Array.make 5#usize [ i, i1, i2, i3, profile.VERSION ])
partial_fixpoint

/-- [serac::sealed::form]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.form
  (row : Option profile.Profile) (byte : Std.U8) :
  Result ((Option profile.Profile) × Std.U8)
  := do
  let row1 ←
    match row with
    | none => ok none
    | some p =>
      do
      let i ← lift (byte &&& sealed.FLAG)
      ok (some { p with sealed := (i != 0#u8) })
  let i ← lift (~~~ sealed.FLAG)
  let i1 ← lift (byte &&& i)
  ok (row1, i1)

/-- [serac::profile::_]
    Source: 'serac/src/profile.rs' -/
@[global_simps, irreducible]
def _root_.serac.profile._ : Result Unit := massert (profile.MOST_ATTEMPTS <= 256#usize)

/-- [serac::profile::{impl core::clone::Clone for serac::profile::Kind}::clone]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Kind.Insts.CoreCloneClone.clone
  (self : profile.Kind) : Result profile.Kind := do
  ok self

/-- Trait implementation: [serac::profile::{impl core::clone::Clone for serac::profile::Kind}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Kind.Insts.CoreCloneClone : core.clone.Clone profile.Kind := {
  clone := profile.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::profile::{impl core::marker::Copy for serac::profile::Kind}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Kind.Insts.CoreMarkerCopy : core.marker.Copy profile.Kind := {
  cloneInst := profile.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [serac::profile::{impl core::marker::StructuralPartialEq for serac::profile::Kind}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Kind := {
}

/-- Trait implementation: [serac::profile::{impl core::cmp::PartialEq<serac::profile::Kind> for serac::profile::Kind}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
impl_def profile.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq
  profile.Kind profile.Kind := {
  eq := profile.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    profile.Kind.Insts.CoreCmpPartialEqKind
}

/-- [serac::profile::{impl core::cmp::Eq for serac::profile::Kind}::assert_fields_are_eq]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::profile::{impl core::cmp::Eq for serac::profile::Kind}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Kind.Insts.CoreCmpEq : core.cmp.Eq profile.Kind := {
  partialEqInst := profile.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := profile.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [serac::profile::{impl core::clone::Clone for serac::profile::Profile}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Profile.Insts.CoreCloneClone : core.clone.Clone profile.Profile
  := {
  clone := profile.Profile.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::profile::{impl core::marker::Copy for serac::profile::Profile}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Profile.Insts.CoreMarkerCopy : core.marker.Copy profile.Profile
  := {
  cloneInst := profile.Profile.Insts.CoreCloneClone
}

/-- Trait implementation: [serac::profile::{impl core::marker::StructuralPartialEq for serac::profile::Profile}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Profile.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq profile.Profile := {
}

/-- [serac::profile::{impl core::cmp::Eq for serac::profile::Profile}::assert_fields_are_eq]:
    Source: 'serac/src/profile.rs' -/
def _root_.serac.profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
  (self : profile.Profile) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::profile::{impl core::cmp::Eq for serac::profile::Profile}]
    Source: 'serac/src/profile.rs' -/
@[reducible]
def _root_.serac.profile.Profile.Insts.CoreCmpEq : core.cmp.Eq profile.Profile := {
  partialEqInst := profile.Profile.Insts.CoreCmpPartialEqProfile
  assert_fields_are_eq := profile.Profile.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [serac::sealed::{serac::profile::Profile}::sealed]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Profile.sealed
  (self : profile.Profile) : Result profile.Profile := do
  ok { self with sealed := true }

end serac
