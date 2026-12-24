-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeDealer.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::dealer::PIECE_VARIANCES]
    Source: 'glaze/core/src/dealer.rs' -/
@[global_simps, irreducible]
def _root_.glaze.dealer.PIECE_VARIANCES : Array (Std.I64 × Std.I64) 2#usize :=
  Array.make 2#usize [ (5184#i64, 100#i64), (2175625#i64, 1000000#i64) ]

/-- [glaze::dealer::NAMES]
    Source: 'glaze/core/src/dealer.rs' -/
@[global_simps, irreducible]
def _root_.glaze.dealer.NAMES : Array (Array Std.U8 9#usize) 2#usize :=
  Array.make 2#usize [
    Array.make 9#usize [
      77#u8, 76#u8, 45#u8, 68#u8, 83#u8, 65#u8, 45#u8, 54#u8, 53#u8
      ],
    Array.make 9#usize [
      77#u8, 76#u8, 45#u8, 68#u8, 83#u8, 65#u8, 45#u8, 56#u8, 55#u8
      ]
    ]

/-- [glaze::dealer::{impl core::clone::Clone for glaze::dealer::Dealing}::clone]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.Dealing.Insts.CoreCloneClone.clone
  (self : dealer.Dealing) : Result dealer.Dealing := do
  ok self

/-- Trait implementation: [glaze::dealer::{impl core::clone::Clone for glaze::dealer::Dealing}]
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
def _root_.glaze.dealer.Dealing.Insts.CoreCloneClone : core.clone.Clone dealer.Dealing := {
  clone := dealer.Dealing.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze::dealer::{impl core::marker::Copy for glaze::dealer::Dealing}]
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
def _root_.glaze.dealer.Dealing.Insts.CoreMarkerCopy : core.marker.Copy dealer.Dealing := {
  cloneInst := dealer.Dealing.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze::dealer::{impl core::marker::StructuralPartialEq for glaze::dealer::Dealing}]
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
def _root_.glaze.dealer.Dealing.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq dealer.Dealing := {
}

/-- [glaze::key::{impl core::cmp::PartialEq<glaze::key::KeyCheck> for glaze::key::KeyCheck}::eq]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.KeyCheck.Insts.CoreCmpPartialEqKeyCheck.eq
  (self : key.KeyCheck) (other : key.KeyCheck) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze::key::{impl core::cmp::PartialEq<glaze::key::KeyCheck> for glaze::key::KeyCheck}]
    Source: 'glaze/core/src/key.rs' -/
@[reducible]
impl_def key.KeyCheck.Insts.CoreCmpPartialEqKeyCheck : core.cmp.PartialEq
  key.KeyCheck key.KeyCheck := {
  eq := key.KeyCheck.Insts.CoreCmpPartialEqKeyCheck.eq
  ne := core.cmp.PartialEq.ne.trait_default
    key.KeyCheck.Insts.CoreCmpPartialEqKeyCheck
}

/-- [glaze::dealer::{impl core::cmp::PartialEq<glaze::dealer::Dealing> for glaze::dealer::Dealing}::eq]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.Dealing.Insts.CoreCmpPartialEqDealing.eq
  (self : dealer.Dealing) (other : dealer.Dealing) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | dealer.Dealing.Unsupported => ok true
    | dealer.Dealing.Check __self_0 =>
      match other with
      | dealer.Dealing.Unsupported => ok true
      | dealer.Dealing.Check __arg1_0 =>
        key.KeyCheck.Insts.CoreCmpPartialEqKeyCheck.eq __self_0 __arg1_0
  else ok false

/-- Trait implementation: [glaze::dealer::{impl core::cmp::PartialEq<glaze::dealer::Dealing> for glaze::dealer::Dealing}]
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
impl_def dealer.Dealing.Insts.CoreCmpPartialEqDealing : core.cmp.PartialEq
  dealer.Dealing dealer.Dealing := {
  eq := dealer.Dealing.Insts.CoreCmpPartialEqDealing.eq
  ne := core.cmp.PartialEq.ne.trait_default
    dealer.Dealing.Insts.CoreCmpPartialEqDealing
}

/-- [glaze::dealer::{impl core::cmp::Eq for glaze::dealer::Dealing}::assert_fields_are_eq]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.Dealing.Insts.CoreCmpEq.assert_fields_are_eq
  (self : dealer.Dealing) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze::dealer::{impl core::cmp::Eq for glaze::dealer::Dealing}]
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
def _root_.glaze.dealer.Dealing.Insts.CoreCmpEq : core.cmp.Eq dealer.Dealing := {
  partialEqInst := dealer.Dealing.Insts.CoreCmpPartialEqDealing
  assert_fields_are_eq := dealer.Dealing.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze::params::find_in]: loop body 0:
    Source: 'glaze/core/src/params.rs' -/
@[rust_loop_body]
def _root_.glaze.params.find_in_loop.body
  (rows : Slice params.Row) (format : params.Format)
  (sizes : Array Std.Usize 3#usize) (widths : Array Std.I64 2#usize)
  (cell_bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (found : Option params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option params.Row))
    (Option params.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let r ← Slice.index_usize rows i
    let b ← params.Format.Insts.CoreCmpPartialEqFormat.eq r.format format
    if b
    then
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
          (Array.make 3#usize [ r.t, r.n, r.signers ]) sizes
      if b1
      then
        let b2 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 
            r.widths widths
        if b2
        then
          if r.cell_bits = cell_bits
          then ok (cont (iter1, some r))
          else ok (cont (iter1, found))
        else ok (cont (iter1, found))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [glaze::params::find_in]: loop 0:
    Source: 'glaze/core/src/params.rs' -/
@[rust_loop]
def _root_.glaze.params.find_in_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice params.Row)
  (format : params.Format) (sizes : Array Std.Usize 3#usize)
  (widths : Array Std.I64 2#usize) (cell_bits : Std.U32)
  (found : Option params.Row) :
  Result (Option params.Row)
  := do
  loop
    (fun (iter1, found1) => params.find_in_loop.body rows format sizes widths
      cell_bits iter1 found1)
    (iter, found)

/-- [glaze::params::find_in]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.find_in
  (rows : Slice params.Row) (format : params.Format)
  (sizes : Array Std.Usize 3#usize) (widths : Array Std.I64 2#usize)
  (cell_bits : Std.U32) (found : Option params.Row) :
  Result (Option params.Row)
  := do
  let i := Slice.len rows
  params.find_in_loop { start := 0#usize, «end» := i } rows format sizes widths
    cell_bits found

/-- [glaze::params::find]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.find
  (format : params.Format) (t : Std.Usize) (n : Std.Usize)
  (signers : Std.Usize) (widths : Array Std.I64 2#usize) (cell_bits : Std.U32)
  :
  Result (Option params.Row)
  := do
  let a ← params.ROWS
  let s ← lift (Array.to_slice a)
  let found ←
    params.find_in s format (Array.make 3#usize [ t, n, signers ]) widths
      cell_bits none
  let a1 ← params.ROWS_87
  let s1 ← lift (Array.to_slice a1)
  let found1 ←
    params.find_in s1 format (Array.make 3#usize [ t, n, signers ]) widths
      cell_bits found
  let a2 ← params.ROWS_65_GROUPS
  let s2 ← lift (Array.to_slice a2)
  params.find_in s2 format (Array.make 3#usize [ t, n, signers ]) widths
    cell_bits found1

/-- [glaze::params::row]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.row
  (t : Std.Usize) (n : Std.Usize) : Result (Option params.Row) := do
  params.find params.Format.MlDsa65 t n t params.WIDTHS_65 10#u32

/-- [glaze::dealer::alike]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.alike (a : params.Row) (b : params.Row) : Result Bool := do
  let b1 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64
      (Array.make 6#usize [ a.dev0, a.dev1, a.dev2, a.b, a.level, a.bar ])
      (Array.make 6#usize [ b.dev0, b.dev1, b.dev2, b.b, b.level, b.bar ])
  if b1
  then
    let i ← lift (UScalar.cast .Usize a.number)
    let i1 ← lift (UScalar.cast .Usize b.number)
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
      (Array.make 3#usize [ a.chain, a.per_block, i ])
      (Array.make 3#usize [ b.chain, b.per_block, i1 ])
  else ok false

/-- [glaze::dealer::tabled]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.tabled (row : params.Row) : Result Bool := do
  let o ←
    params.find row.format row.t row.n row.signers row.widths row.cell_bits
  match o with
  | none => ok false
  | some known => dealer.alike known row

/-- [glaze::dealer::key_of]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.key_of
  (row : params.Row) (derived : params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize) (m : dealer.Member)
  :
  Result ((core.result.Result session.Key key.KeyCheck) × dealer.Member)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.I64
      256#usize)) m.rest
  let r ← key.test row derived { x := v, scale := m.scale }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (share, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.I64
        256#usize)) m.share
    let (pairs, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8
        32#usize)) m.pairs
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
    ok (core.result.Result.Ok
      {
        id := m.id,
        share,
        scale := m.scale,
        tested := val,
        pairs,
        set := v4,
        group := «name»,
        list := none
      }, { m with share := v2, rest := v1, pairs := v3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        session.Key (core.convert.FromSame key.KeyCheck) residual
    ok (r1, { m with rest := v1 })

/-- [glaze::dealer::keys_of]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.keys_of_loop.body
  (row : params.Row) (derived : params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (keys : alloc.vec.Vec session.Key) (failed : Option key.KeyCheck) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice dealer.Member)
    × (alloc.vec.Vec session.Key) × (Option key.KeyCheck)) ((Slice
    dealer.Member) × (alloc.vec.Vec session.Key) × (Option key.KeyCheck)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (members, keys, failed))
  | some i =>
    let b := core.option.Option.is_none failed
    if b
    then
      let (m, index_mut_back) ← Slice.index_mut_usize members i
      let (r, m1) ← dealer.key_of row derived «name» set m
      match r with
      | core.result.Result.Ok key1 =>
        let keys1 ← alloc.vec.Vec.push keys key1
        let s := index_mut_back m1
        ok (cont (iter1, s, keys1, failed))
      | core.result.Result.Err e =>
        let s := index_mut_back m1
        ok (cont (iter1, s, keys, some e))
    else ok (cont (iter1, members, keys, failed))

/-- [glaze::dealer::keys_of]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.keys_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (derived : params.Derived) («name» : Array Std.U8 64#usize)
  (set : Slice Std.Usize) (members : Slice dealer.Member)
  (keys : alloc.vec.Vec session.Key) (failed : Option key.KeyCheck) :
  Result ((Slice dealer.Member) × (alloc.vec.Vec session.Key) × (Option
    key.KeyCheck))
  := do
  loop
    (fun (iter1, members1, keys1, failed1) => dealer.keys_of_loop.body row
      derived «name» set iter1 members1 keys1 failed1)
    (iter, members, keys, failed)

/-- [glaze::dealer::keys_of]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.keys_of
  (row : params.Row) (derived : params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize)
  (members : Slice dealer.Member) :
  Result ((core.result.Result (alloc.vec.Vec session.Key) dealer.Dealing) ×
    (Slice dealer.Member))
  := do
  let i := Slice.len members
  let keys := alloc.vec.Vec.with_capacity session.Key i
  let i1 := Slice.len members
  let (members1, keys1, failed) ←
    dealer.keys_of_loop { start := 0#usize, «end» := i1 } row derived «name»
      set members keys none
  match failed with
  | none => ok (core.result.Result.Ok keys1, members1)
  | some e => ok (core.result.Result.Err (dealer.Dealing.Check e), members1)

/-- [glaze::dealer::proved]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.proved (proof : glaze_proof.params.Params) : Result Bool := do
  glaze_proof.params.Params.known proof

/-- [glaze::dealer::within]: loop body 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.within_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (bound : Std.I64) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (within : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done within)
  | some i =>
    let i1 ← -. bound
    let a ← Slice.index_usize x j
    let i2 ← Array.index_usize a i
    let b : Bool ←
      if i1 <= i2
      then
        do
        let a1 ← Slice.index_usize x j
        let i3 ← Array.index_usize a1 i
        ok (i3 <= bound)
      else ok false
    ok (cont (iter1, within && b))

/-- [glaze::dealer::within]: loop 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.within_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (bound : Std.I64) (within : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, within1) => dealer.within_loop0_loop0.body x bound j iter1
      within1)
    (iter, within)

/-- [glaze::dealer::within]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.within_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (bound : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (within : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done within)
  | some j =>
    let within1 ←
      dealer.within_loop0_loop0 { start := 0#usize, «end» := ring.N } x bound
        within j
    ok (cont (iter1, within1))

/-- [glaze::dealer::within]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.within_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (bound : Std.I64) (within : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, within1) => dealer.within_loop0.body x bound iter1 within1)
    (iter, within)

/-- [glaze::dealer::within]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.within
  (x : Slice (Array Std.I64 256#usize)) (bound : Std.I64) : Result Bool := do
  let i := Slice.len x
  dealer.within_loop0 { start := 0#usize, «end» := i } x bound true

/-- [glaze::dealer::key_fits]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.key_fits
  (row : params.Row) («public» : fips.Public) : Result Bool := do
  let k ← params.Format.k row.format
  let b ←
    params.Format.Insts.CoreCmpPartialEqFormat.eq «public».format row.format
  if b
  then
    let i := alloc.vec.Vec.len «public».t1
    if i >= k
    then
      let i1 := alloc.vec.Vec.len «public».t0
      if i1 >= k
      then
        let s := alloc.vec.Vec.deref «public».t0
        let i2 ← 1#i64 <<< 12#i32
        dealer.within s i2
      else ok false
    else ok false
  else ok false

/-- [glaze::params::{glaze::params::Row}::recentred]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze.params.Row.recentred (self : params.Row) : Result Bool := do
  if self.n > self.t
  then ok (self.t >= 13#usize)
  else ok false

/-- [glaze::dealer::centre_fits]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.centre_fits
  (row : params.Row) (centre : Option (Slice (Array Std.I64 256#usize))) :
  Result Bool
  := do
  match centre with
  | none => let b ← params.Row.recentred row
            ok (¬ b)
  | some u =>
    let b ← params.Row.recentred row
    if b
    then
      let i := Slice.len u
      let i1 ← params.Format.l row.format
      let i2 ← params.Format.k row.format
      let i3 ← i1 + i2
      if i = i3
      then let i4 ← 1#i64 <<< 36#i32
           let i5 ← i4 - 1#i64
           dealer.within u i5
      else ok false
    else ok false

/-- [glaze::dealer::group]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.group
  (row : params.Row) (proof : glaze_proof.params.Params)
  («public» : fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (installed : Option centred.Installed) :
  Result (core.result.Result session.Group dealer.Dealing)
  := do
  let centred1 ←
    match centre with
    | none => dealer.centre_fits row none
    | some u => let s := alloc.vec.Vec.deref u
                dealer.centre_fits row (some s)
  if centred1
  then
    let b ← dealer.proved proof
    if b
    then
      let b1 ← dealer.key_fits row «public»
      if b1
      then
        let derived ← params.derive row
        let samplers ← nonce.Samplers.new derived
        match installed with
        | none =>
          let steering ← steer.Table.new «public» row.dev2 derived.cell
          ok (core.result.Result.Ok
            {
              row,
              derived,
              «public»,
              steering,
              samplers,
              proof,
              per_block := row.per_block,
              centre,
              «name» := none
            })
        | some i =>
          ok (core.result.Result.Ok
            {
              row,
              derived,
              «public»,
              steering := i.table,
              samplers,
              proof,
              per_block := row.per_block,
              centre,
              «name» := (some i.name)
            })
      else ok (core.result.Result.Err dealer.Dealing.Unsupported)
    else ok (core.result.Result.Err dealer.Dealing.Unsupported)
  else ok (core.result.Result.Err dealer.Dealing.Unsupported)

/-- [glaze::dealer::ids]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.ids_loop.body
  (members : Slice dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (set : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let m ← Slice.index_usize members i
    let set1 ← alloc.vec.Vec.push set m.id
    ok (cont (iter1, set1))

/-- [glaze::dealer::ids]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.ids_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (set : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, set1) => dealer.ids_loop.body members iter1 set1)
    (iter, set)

/-- [glaze::dealer::ids]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.ids
  (members : Slice dealer.Member) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len members
  let set := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len members
  dealer.ids_loop { start := 0#usize, «end» := i1 } members set

/-- [glaze::dealer::parties]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.parties_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i => let all1 ← alloc.vec.Vec.push all i
              ok (cont (iter1, all1))

/-- [glaze::dealer::parties]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.parties_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => dealer.parties_loop.body iter1 all1)
    (iter, all)

/-- [glaze::dealer::parties]:
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
def _root_.glaze.dealer.parties (row : params.Row) : Result (alloc.vec.Vec Std.Usize) := do
  dealer.parties_loop { start := 0#usize, «end» := row.n } (alloc.vec.Vec.new
    Std.Usize)

/-- [glaze::dealer::add_times]: loop body 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.add_times_loop0_loop0.body
  («by» : Std.I64) (x : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ← Slice.index_usize sum j
    let i1 ← Array.index_usize a i
    let a1 ← Slice.index_usize x j
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (core.num.I64.wrapping_mul «by» i2)
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize sum j
    let a3 ← Array.update a2 i i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [glaze::dealer::add_times]: loop 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.add_times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  (x : Slice (Array Std.I64 256#usize)) (j : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => dealer.add_times_loop0_loop0.body «by» x j iter1
      sum1)
    (iter, sum)

/-- [glaze::dealer::add_times]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.add_times_loop0.body
  («by» : Std.I64) (x : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let sum1 ←
      dealer.add_times_loop0_loop0 { start := 0#usize, «end» := ring.N } sum
        «by» x j
    ok (cont (iter1, sum1))

/-- [glaze::dealer::add_times]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.add_times_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  (x : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => dealer.add_times_loop0.body «by» x iter1 sum1)
    (iter, sum)

/-- [glaze::dealer::add_times]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.add_times
  (sum : Slice (Array Std.I64 256#usize)) («by» : Std.I64)
  (x : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len sum
  dealer.add_times_loop0 { start := 0#usize, «end» := i } sum «by» x

/-- [glaze::dealer::adds_up]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.adds_up_loop0.body
  (members : Slice dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (same : Bool) (apart : Std.I64)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I64 ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))) (Std.I64 ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (apart, sum))
  | some m =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sum
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let m1 ← Slice.index_usize members m
    let s1 := alloc.vec.Vec.deref m1.share
    let s2 ← dealer.add_times s 1#i64 s1
    if same
    then
      let m2 ← Slice.index_usize members m
      let s3 := alloc.vec.Vec.deref m2.share
      let m3 ← Slice.index_usize members m
      let s4 := alloc.vec.Vec.deref m3.rest
      let i ← list.differences s3 s4
      let apart1 ← lift (apart ||| i)
      let v1 := deref_mut_back1 s2
      let sum1 := deref_mut_back v1
      ok (cont (iter1, true, apart1, sum1))
    else
      let v1 := deref_mut_back1 s2
      let sum1 := deref_mut_back v1
      ok (cont (iter1, false, apart, sum1))

/-- [glaze::dealer::adds_up]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.adds_up_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (same : Bool) (apart : Std.I64)
  (sum : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (Std.I64 × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  loop
    (fun (iter1, same1, apart1, sum1) => dealer.adds_up_loop0.body members
      iter1 same1 apart1 sum1)
    (iter, same, apart, sum)

/-- [glaze::dealer::adds_up]: loop body 2:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.adds_up_loop1_loop0.body
  («public» : fips.Public) (scale : Std.I64)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (differ : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) (fips.Public
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («public», differ))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) «public».t1 r
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← i2 <<< 13#i32
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) «public».t0 r
    let i4 ← Array.index_usize a1 i
    let t ← i3 + i4
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        image
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v r
    let i5 ← Array.index_usize a2 i
    let i6 ← scale * t
    let i7 ← mldsa.ring.reduce_signed i6
    let i8 ← lift (i5 ^^^ i7)
    let differ1 ← lift (differ ||| i8)
    ok (cont (iter1, differ1))

/-- [glaze::dealer::adds_up]: loop 2:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.adds_up_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) («public» : fips.Public)
  (scale : Std.I64)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (differ : Std.U32) (r : Std.Usize) :
  Result (fips.Public × Std.U32)
  := do
  loop
    (fun (iter1, differ1) => dealer.adds_up_loop1_loop0.body «public» scale
      image r iter1 differ1)
    (iter, differ)

/-- [glaze::dealer::adds_up]: loop body 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.adds_up_loop1.body
  (scale : Std.I64)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize) («public» : fips.Public)
  (differ : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fips.Public ×
    Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some r =>
    let (public1, differ1) ←
      dealer.adds_up_loop1_loop0 { start := 0#usize, «end» := ring.N } «public»
        scale image differ r
    ok (cont (iter1, public1, differ1))

/-- [glaze::dealer::adds_up]: loop 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.adds_up_loop1
  (iter : core.ops.range.Range Std.Usize) («public» : fips.Public)
  (scale : Std.I64)
  (image : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (differ : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, public1, differ1) => dealer.adds_up_loop1.body scale image
      iter1 public1 differ1)
    (iter, «public», differ)

/-- [glaze::dealer::adds_up]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.adds_up
  («public» : fips.Public) (centre : Option (Slice (Array Std.I64 256#usize)))
  (members : Slice dealer.Member) (same : Bool) :
  Result Bool
  := do
  let m ← Slice.index_usize members 0#usize
  let a := Array.repeat 256#usize 0#i64
  let m1 ← Slice.index_usize members 0#usize
  let i := alloc.vec.Vec.len m1.share
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let sum ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len members
  let (apart, sum1) ←
    dealer.adds_up_loop0 { start := 0#usize, «end» := i1 } members same 0#i64
      sum
  let sum2 ←
    match centre with
    | none => ok sum1
    | some u =>
      do
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes))) sum1
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let i2 ← -. m.scale
      let s1 ← dealer.add_times s i2 u
      let v2 := deref_mut_back1 s1
      ok (deref_mut_back v2)
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) sum2
  let s := alloc.vec.Vec.deref v1
  let v2 ← fips.Public.image «public» s
  let image ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) image
  let i2 := alloc.vec.Vec.len v3
  let differ ←
    dealer.adds_up_loop1 { start := 0#usize, «end» := i2 } «public» m.scale
      image 0#u32
  ct.open core.core.marker.CopyBool ((differ = 0#u32) && (apart = 0#i64))

/-- [glaze::dealer::any_long]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.any_long_loop.body
  (members : Slice dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (long : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i =>
    let m ← Slice.index_usize members i
    let s := alloc.vec.Vec.deref m.share
    let b ← list.long s
    ok (cont (iter1, long || b))

/-- [glaze::dealer::any_long]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.any_long_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (long : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, long1) => dealer.any_long_loop.body members iter1 long1)
    (iter, long)

/-- [glaze::dealer::any_long]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.any_long (members : Slice dealer.Member) : Result Bool := do
  let i := Slice.len members
  let long ←
    dealer.any_long_loop { start := 0#usize, «end» := i } members false
  ct.open core.core.marker.CopyBool long

/-- [glaze::dealer::any_bare]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.any_bare_loop.body
  (members : Slice dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let m ← Slice.index_usize members i
    let s := alloc.vec.Vec.deref m.share
    let m1 ← Slice.index_usize members i
    let s1 := alloc.vec.Vec.deref m1.rest
    let b ← list.bare s s1
    ok (cont (iter1, found || b))

/-- [glaze::dealer::any_bare]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.any_bare_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => dealer.any_bare_loop.body members iter1 found1)
    (iter, found)

/-- [glaze::dealer::any_bare]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.any_bare (members : Slice dealer.Member) : Result Bool := do
  let i := Slice.len members
  let found ←
    dealer.any_bare_loop { start := 0#usize, «end» := i } members false
  ct.open core.core.marker.CopyBool found

/-- [glaze::dealer::crossed]: loop body 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.crossed_loop0_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize)) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weak : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weak)
  | some y =>
    let b ← if x = i1
            then ok (y = i)
            else ok false
    let theirs ← lift (UScalar.cast_fromBool .U8 b)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v x
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 y
    let i2 ← session.equal_keys a a1
    let i3 ← lift (i2 ^^^ theirs)
    let weak1 ← lift (weak ||| i3)
    ok (cont (iter1, weak1))

/-- [glaze::dealer::crossed]: loop 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.crossed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (weak : Std.U8) (x : Std.Usize)
  :
  Result Std.U8
  := do
  loop
    (fun (iter1, weak1) => dealer.crossed_loop0_loop0.body i v i1 v1 x iter1
      weak1)
    (iter, weak)

/-- [glaze::dealer::crossed]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.crossed_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (b : dealer.Member) (iter : core.ops.range.Range Std.Usize) (weak : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weak)
  | some x =>
    let i1 := alloc.vec.Vec.len b.pairs
    let weak1 ←
      dealer.crossed_loop0_loop0 { start := 0#usize, «end» := i1 } i v 
        b.id b.pairs weak x
    ok (cont (iter1, weak1))

/-- [glaze::dealer::crossed]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.crossed_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (b : dealer.Member)
  (weak : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, weak1) => dealer.crossed_loop0.body i v b iter1 weak1)
    (iter, weak)

/-- [glaze::dealer::crossed]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.crossed
  (a : dealer.Member) (b : dealer.Member) : Result Std.U8 := do
  let i := alloc.vec.Vec.len a.pairs
  dealer.crossed_loop0 { start := 0#usize, «end» := i } a.id a.pairs b 0#u8

/-- [glaze::dealer::paired]: loop body 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.paired_loop0_loop0.body
  (members : Slice dealer.Member) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weak : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weak)
  | some j =>
    let m ← Slice.index_usize members i
    let m1 ← Slice.index_usize members j
    let i1 ← dealer.crossed m m1
    let weak1 ← lift (weak ||| i1)
    ok (cont (iter1, weak1))

/-- [glaze::dealer::paired]: loop 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.paired_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (weak : Std.U8) (i : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, weak1) => dealer.paired_loop0_loop0.body members i iter1
      weak1)
    (iter, weak)

/-- [glaze::dealer::paired]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.paired_loop0.body
  (members : Slice dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (weak : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weak)
  | some i =>
    let weak1 ←
      dealer.paired_loop0_loop0 { start := 0#usize, «end» := i } members weak i
    ok (cont (iter1, weak1))

/-- [glaze::dealer::paired]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.paired_loop0
  (iter : core.ops.range.Range Std.Usize) (members : Slice dealer.Member)
  (weak : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, weak1) => dealer.paired_loop0.body members iter1 weak1)
    (iter, weak)

/-- [glaze::dealer::paired]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.paired (members : Slice dealer.Member) : Result Bool := do
  let i := Slice.len members
  let weak ← dealer.paired_loop0 { start := 0#usize, «end» := i } members 0#u8
  ct.open core.core.marker.CopyBool (weak = 0#u8)

/-- [glaze::dealer::apart]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.apart
  (row : params.Row) (all : Slice Std.Usize) (m : dealer.Member) :
  Result Bool
  := do
  let i ← list.scale row
  if m.scale = i
  then
    let s := alloc.vec.Vec.deref m.pairs
    let b ← session.pairs_apart s all m.id
    if b
    then let s1 := alloc.vec.Vec.deref m.pairs
         session.own_apart s1 m.id
    else ok false
  else ok false

/-- [glaze::dealer::sized]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.sized (row : params.Row) (m : dealer.Member) : Result Bool := do
  let i ← params.Format.l row.format
  let i1 ← params.Format.k row.format
  let polys ← i + i1
  let i2 := alloc.vec.Vec.len m.share
  if i2 = polys
  then
    let i3 := alloc.vec.Vec.len m.rest
    if i3 = polys
    then let i4 := alloc.vec.Vec.len m.pairs
         ok (i4 = row.n)
    else ok false
  else ok false

/-- [glaze::dealer::placed]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.placed
  (row : params.Row) (set : Slice Std.Usize) (i : Std.Usize) :
  Result Bool
  := do
  let i1 ← Slice.index_usize set i
  if i1 < row.n
  then
    if i = 0#usize
    then ok true
    else
      let i2 ← i - 1#usize
      let i3 ← Slice.index_usize set i2
      let i4 ← Slice.index_usize set i
      ok (i3 < i4)
  else ok false

/-- [glaze::dealer::whole]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.whole_loop.body
  (row : params.Row) (set : Slice Std.Usize) (members : Slice dealer.Member)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i =>
    let b ← dealer.placed row set i
    let m ← Slice.index_usize members i
    let b1 ← dealer.sized row m
    let s := alloc.vec.Vec.deref all
    let m1 ← Slice.index_usize members i
    let b2 ← dealer.apart row s m1
    ok (cont (iter1, fits && ((b && b1) && b2)))

/-- [glaze::dealer::whole]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.whole_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (set : Slice Std.Usize) (members : Slice dealer.Member)
  (all : alloc.vec.Vec Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => dealer.whole_loop.body row set members all iter1
      fits1)
    (iter, fits)

/-- [glaze::dealer::whole]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.whole
  (row : params.Row) («public» : fips.Public)
  (centre : Option (Slice (Array Std.I64 256#usize))) (set : Slice Std.Usize)
  (members : Slice dealer.Member) :
  Result Bool
  := do
  let all ← dealer.parties row
  let i := Slice.len members
  let fits ←
    dealer.whole_loop { start := 0#usize, «end» := i } row set members all true
  if fits
  then
    let b ← dealer.paired members
    if b
    then
      let b1 ← dealer.any_long members
      if b1
      then ok false
      else
        let b2 ← dealer.any_bare members
        if b2
        then ok false
        else dealer.adds_up «public» centre members (row.n = row.t)
    else ok false
  else ok false

/-- [glaze::dealer::check_members]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.check_members
  (row : params.Row) (proof : glaze_proof.params.Params)
  («public» : fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (members : Slice dealer.Member) :
  Result ((core.result.Result ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
    session.Key)) dealer.Dealing) × (Slice dealer.Member))
  := do
  let i := Slice.len members
  if i != row.signers
  then ok (core.result.Result.Err dealer.Dealing.Unsupported, members)
  else
    if row.number != 0#u8
    then ok (core.result.Result.Err dealer.Dealing.Unsupported, members)
    else
      let b ← params.Row.centred row
      if b
      then ok (core.result.Result.Err dealer.Dealing.Unsupported, members)
      else
        let r ← dealer.group row proof «public» centre none
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let «name» ← session.key_name val.public
          let set ← dealer.ids members
          let (o, fits) ←
            match val.centre with
            | none =>
              do
              let s := alloc.vec.Vec.deref set
              let fits1 ← dealer.whole row val.public none s members
              ok (none, fits1)
            | some u =>
              do
              let s := alloc.vec.Vec.deref u
              let s1 := alloc.vec.Vec.deref set
              let fits1 ← dealer.whole row val.public (some s) s1 members
              ok (val.centre, fits1)
          if fits
          then
            let s := alloc.vec.Vec.deref set
            let (r1, members1) ←
              dealer.keys_of row val.derived «name» s members
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let a ← alloc.sync.Arc.new { val with centre := o }
              ok (core.result.Result.Ok (a, val1), members1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
                  session.Key)) (core.convert.FromSame dealer.Dealing) residual
              ok (r2, members1)
          else ok (core.result.Result.Err dealer.Dealing.Unsupported, members)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.sync.Arc session.Group) × (alloc.vec.Vec session.Key))
              (core.convert.FromSame dealer.Dealing) residual
          ok (r1, members)

/-- [glaze::dealer::assemble_on]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.assemble_on
  (row : params.Row) (proof : glaze_proof.params.Params)
  («public» : fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (members : alloc.vec.Vec dealer.Member) :
  Result (core.result.Result ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
    session.Key)) dealer.Dealing)
  := do
  let (s, _) ← lift (alloc.vec.Vec.deref_mut members)
  let (r, _) ← dealer.check_members row proof «public» centre s
  ok r

/-- [glaze::dealer::{impl core::ops::drop::Drop for glaze::dealer::Member}::drop]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.Member.Insts.CoreOpsDropDrop.drop
  (self : dealer.Member) : Result dealer.Member := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.share
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.rest
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  ok { self with share := v, rest := v1, pairs := v2 }

/-- [glaze::dealer::piece_variances]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.piece_variances
  (row : params.Row) : Result (Array (Std.I64 × Std.I64) 2#usize) := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 row.widths
      params.WIDTHS_65
  if b
  then ok dealer.PIECE_VARIANCES
  else
    let i ← Array.index_usize row.widths 0#usize
    let i1 ← Array.index_usize row.widths 0#usize
    let i2 ← i * i1
    let i3 ← Array.index_usize row.widths 1#usize
    let i4 ← Array.index_usize row.widths 1#usize
    let i5 ← i3 * i4
    ok (Array.make 2#usize [ (i2, 1000000#i64), (i5, 1000000#i64) ])

/-- [glaze::dealer::deal_pieces]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_pieces_loop0.body
  (numbers : Array Std.I64 7#usize) (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ← Array.index_usize numbers i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let a ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let form1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 form s
    ok (cont (iter1, form1))

/-- [glaze::dealer::deal_pieces]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (form : alloc.vec.Vec Std.U8)
  (numbers : Array Std.I64 7#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, form1) => dealer.deal_pieces_loop0.body numbers iter1 form1)
    (iter, form)

/-- [glaze::dealer::deal_pieces]: loop body 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_pieces_loop1.body
  (pieces : nonce.Samplers) (iter : core.ops.range.Range Std.Usize)
  (d : draw.Draw)
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize)))) (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
    256#usize)))) × (alloc.vec.Vec (Array Std.I64 256#usize))) (draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
    256#usize)))) × (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, shares, sum))
  | some _ =>
    let (p, d1) ← nonce.Samplers.draw pieces d
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let s1 := alloc.vec.Vec.deref p
    let s2 ← dealer.add_times s 1#i64 s1
    let (v, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) shares
    let v1 ← alloc.vec.Vec.push v p
    let shares1 := deref_mut_back1 v1
    let sum1 := deref_mut_back s2
    ok (cont (iter1, d1, shares1, sum1))

/-- [glaze::dealer::deal_pieces]: loop 1:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_pieces_loop1
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (pieces : nonce.Samplers)
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize)))) (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array
    Std.I64 256#usize)))) × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, d1, shares1, sum1) => dealer.deal_pieces_loop1.body pieces
      iter1 d1 shares1 sum1)
    (iter, d, shares, sum)

/-- [glaze::dealer::deal_pieces]: loop body 3:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_pieces_loop2_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))) (draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U8 32#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, pairs))
  | some j =>
    let (pair, d1) ← draw.Draw.key d
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array Std.U8 32#usize))) v i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 j
    let v2 := index_mut_back1 pair
    let v3 := index_mut_back v2
    let pairs1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs1
    let (v5, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array Std.U8 32#usize))) v4 j
    let (_, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v5 i
    let v6 := index_mut_back3 pair
    let v7 := index_mut_back2 v6
    let pairs2 := deref_mut_back1 v7
    ok (cont (iter1, d1, pairs2))

/-- [glaze::dealer::deal_pieces]: loop 3:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_pieces_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) (i : Std.Usize) :
  Result (draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array
    Std.U8 32#usize)))))
  := do
  loop
    (fun (iter1, d1, pairs1) => dealer.deal_pieces_loop2_loop0.body i iter1 d1
      pairs1)
    (iter, d, pairs)

/-- [glaze::dealer::deal_pieces]: loop body 2:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_pieces_loop2.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))) (draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U8 32#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, pairs))
  | some i =>
    let i1 ← i + 1#usize
    let (d1, pairs1) ←
      dealer.deal_pieces_loop2_loop0 { start := i1, «end» := n } d pairs i
    ok (cont (iter1, d1, pairs1))

/-- [glaze::dealer::deal_pieces]: loop 2:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_pieces_loop2
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (d : draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array
    Std.U8 32#usize)))))
  := do
  loop
    (fun (iter1, d1, pairs1) => dealer.deal_pieces_loop2.body n iter1 d1
      pairs1)
    (iter, d, pairs)

/-- [glaze::dealer::deal_pieces]: loop body 4:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_pieces_loop3.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))) (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array
    Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let (a, d1) ← draw.Draw.key d
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Array Std.U8 32#usize))) v i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v1 i
    let v2 := index_mut_back1 a
    let v3 := index_mut_back v2
    let pairs1 := deref_mut_back v3
    ok (cont (iter1, d1, pairs1))

/-- [glaze::dealer::deal_pieces]: loop 4:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_pieces_loop3
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
    32#usize))))
  := do
  loop
    (fun (iter1, d1, pairs1) => dealer.deal_pieces_loop3.body iter1 d1 pairs1)
    (iter, d, pairs)

/-- [glaze::dealer::deal_pieces]: loop body 5:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_pieces_loop4.body
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize))))
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) (iter : core.ops.range.Range Std.Usize)
  (members : alloc.vec.Vec dealer.Member) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealer.Member)) (alloc.vec.Vec dealer.Member))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done members)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) shares
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I64 256#usize))) v i
    let share ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneI64) v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)))) shares
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I64 256#usize))) v2 i
    let rest ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneI64) v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)))) pairs
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 32#usize))) v4 i
    let v6 ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
        core.clone.CloneU8) v5
    let members1 ←
      alloc.vec.Vec.push members
        ({ id := i, share, rest, scale := 1#i64, pairs := v6 } : dealer.Member)
    ok (cont (iter1, members1))

/-- [glaze::dealer::deal_pieces]: loop 5:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_pieces_loop4
  (iter : core.ops.range.Range Std.Usize)
  (shares : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.I64
  256#usize))))
  (pairs : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8
  32#usize)))) (members : alloc.vec.Vec dealer.Member) :
  Result (alloc.vec.Vec dealer.Member)
  := do
  loop
    (fun (iter1, members1) => dealer.deal_pieces_loop4.body shares pairs iter1
      members1)
    (iter, members)

/-- [glaze::dealer::deal_pieces]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.deal_pieces
  (row : params.Row) (proof : glaze_proof.params.Params)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (fips.Public × (alloc.vec.Vec dealer.Member))
    dealer.Dealing)
  := do
  if row.t != row.n
  then ok (core.result.Result.Err dealer.Dealing.Unsupported)
  else
    if row.signers != row.n
    then ok (core.result.Result.Err dealer.Dealing.Unsupported)
    else
      let b ← dealer.proved proof
      if b
      then
        let l ← params.Format.l row.format
        let k ← params.Format.k row.format
        let variances ← dealer.piece_variances row
        let (f, form) ←
          match row.format with
          | params.Format.MlDsa65 =>
            do
            let a ← Array.index_usize dealer.NAMES 0#usize
            let s ← lift (Array.to_slice a)
            let form1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            ok (params.Format.MlDsa65, form1)
          | params.Format.MlDsa87 =>
            do
            let a ← Array.index_usize dealer.NAMES 1#usize
            let s ← lift (Array.to_slice a)
            let form1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            ok (params.Format.MlDsa87, form1)
        let one ← Array.index_usize variances 0#usize
        let two ← Array.index_usize variances 1#usize
        let i ← lift (UScalar.hcast .I64 row.t)
        let i1 ← lift (UScalar.hcast .I64 row.n)
        let i2 ← lift (UScalar.hcast .I64 proof.hash_bytes)
        let (i3, i4) := one
        let (i5, i6) := two
        let s ←
          lift (Array.to_slice
            (Array.make 7#usize [ i, i1, i2, i3, i4, i5, i6 ]))
        let i7 := Slice.len s
        let form1 ←
          dealer.deal_pieces_loop0 { start := 0#usize, «end» := i7 } form
            (Array.make 7#usize [ i, i1, i2, i3, i4, i5, i6 ])
        let s1 ← lift (Array.to_slice seed)
        let s2 := alloc.vec.Vec.deref form1
        let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
        let d ← draw.Draw.new (Rust.toStr "glaze/deal") s3
        let pieces ← nonce.Samplers.with_variances variances l k
        let v :=
          alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.I64 256#usize))
            row.t
        let shares ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)))) v
        let a := Array.repeat 256#usize 0#i64
        let i8 ← l + k
        let sum ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneI64) a i8
        let (d1, shares1, sum1) ←
          dealer.deal_pieces_loop1 { start := 0#usize, «end» := row.t } d
            pieces shares sum
        let (a1, d2) ← draw.Draw.key d1
        let a2 ←
          ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1
        let s4 := alloc.vec.Vec.deref sum1
        let «public» ← fips.Public.of_key f a2 s4
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
            I64.Insts.ZeroizeDefaultIsZeroes)) sum1
        let a3 := Array.repeat 32#usize 0#u8
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneArray 32#usize
            core.clone.CloneU8) a3 row.n
        let v2 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec
            (core.clone.CloneArray 32#usize core.clone.CloneU8)) v1 row.n
        let pairs ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)))) v2
        let (d3, pairs1) ←
          dealer.deal_pieces_loop2 { start := 0#usize, «end» := row.n } 
            row.n d2 pairs
        let pairs2 ←
          dealer.deal_pieces_loop3 { start := 0#usize, «end» := row.n } d3
            pairs1
        let members := alloc.vec.Vec.with_capacity dealer.Member row.t
        let members1 ←
          dealer.deal_pieces_loop4 { start := 0#usize, «end» := row.t } shares1
            pairs2 members
        ok (core.result.Result.Ok («public», members1))
      else ok (core.result.Result.Err dealer.Dealing.Unsupported)

/-- [glaze::dealer::deal_on]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.deal_on
  (row : params.Row) (proof : glaze_proof.params.Params)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
    session.Key)) dealer.Dealing)
  := do
  let r ← dealer.deal_pieces row proof seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let («public», members) := val
    dealer.assemble_on row proof «public» none members
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.sync.Arc session.Group) × (alloc.vec.Vec session.Key))
      (core.convert.FromSame dealer.Dealing) residual

/-- [glaze::dealer::deal_for]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.deal_for
  (row : params.Row) (proof : glaze_proof.params.Params)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
    session.Key)) dealer.Dealing)
  := do
  let b ← dealer.tabled row
  if b
  then dealer.deal_on row proof seed
  else ok (core.result.Result.Err dealer.Dealing.Unsupported)

/-- [glaze::dealer::deal]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.deal
  (t : Std.Usize) (n : Std.Usize) (proof : glaze_proof.params.Params)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
    session.Key)) dealer.Dealing)
  := do
  if t != n
  then ok (core.result.Result.Err dealer.Dealing.Unsupported)
  else
    let o ← params.row t n
    let r ← core.option.Option.ok_or o dealer.Dealing.Unsupported
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      dealer.deal_for val proof seed
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.sync.Arc session.Group) × (alloc.vec.Vec session.Key))
        (core.convert.FromSame dealer.Dealing) residual

/-- [glaze::list::entry]: loop body 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop_body]
def _root_.glaze.list.entry_loop.body
  (kappa : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I32 i)
    let a1 ← Array.update a t i1
    ok (cont (iter1, a1))

/-- [glaze::list::entry]: loop 0:
    Source: 'glaze/core/src/list.rs' -/
@[rust_loop]
def _root_.glaze.list.entry_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 256#usize)
  (a : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, a1) => list.entry_loop.body kappa iter1 a1)
    (iter, a)

/-- [glaze::list::entry]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.entry
  (g : Array Std.U8 64#usize) (row : Std.U8) (set : Slice Std.Usize)
  (m : dealer.Member) (kappa : Array Std.I64 256#usize) :
  Result list.Entry
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) m.share
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) m.rest
  let a := Array.repeat 128#usize 0#i32
  let v3 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) m.pairs
  let a1 := Array.repeat 64#usize 0#u8
  let i ← ring.N / 2#usize
  let a2 ← list.entry_loop { start := 0#usize, «end» := i } kappa a
  let a3 ←
    list.digest g
      {
        version := list.VERSION,
        id := m.id,
        row,
        set := v,
        share := v1,
        rest := v2,
        scale := m.scale,
        kappa := a2,
        pairs := v3,
        digest := a1
      }
  ok
    {
      version := list.VERSION,
      id := m.id,
      row,
      set := v,
      share := v1,
      rest := v2,
      scale := m.scale,
      kappa := a2,
      pairs := v3,
      digest := a3
    }

/-- [glaze::dealer::entry_of]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.entry_of
  (row : params.Row) (derived : params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize) (m : dealer.Member)
  :
  Result (core.result.Result list.Entry key.KeyCheck)
  := do
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) m.rest
  let r ← key.design row derived { x := v, scale := m.scale }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (kappa, _) := val
    let e ← list.entry «name» row.number set m kappa
    ok (core.result.Result.Ok e)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      list.Entry (core.convert.FromSame key.KeyCheck) residual

/-- [glaze::dealer::entries_of]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.entries_of_loop.body
  (row : params.Row) (derived : params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize)
  (members : Slice dealer.Member) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec list.Entry) (failed : Option key.KeyCheck) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.Entry) × (Option key.KeyCheck)) ((alloc.vec.Vec list.Entry) × (Option
    key.KeyCheck)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, failed))
  | some i =>
    let b := core.option.Option.is_none failed
    if b
    then
      let m ← Slice.index_usize members i
      let r ← dealer.entry_of row derived «name» set m
      match r with
      | core.result.Result.Ok entry =>
        let out1 ← alloc.vec.Vec.push out entry
        ok (cont (iter1, out1, failed))
      | core.result.Result.Err e => ok (cont (iter1, out, some e))
    else ok (cont (iter1, out, failed))

/-- [glaze::dealer::entries_of]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.entries_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (derived : params.Derived) («name» : Array Std.U8 64#usize)
  (set : Slice Std.Usize) (members : Slice dealer.Member)
  (out : alloc.vec.Vec list.Entry) (failed : Option key.KeyCheck) :
  Result ((alloc.vec.Vec list.Entry) × (Option key.KeyCheck))
  := do
  loop
    (fun (iter1, out1, failed1) => dealer.entries_of_loop.body row derived
      «name» set members iter1 out1 failed1)
    (iter, out, failed)

/-- [glaze::dealer::entries_of]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.entries_of
  (row : params.Row) (derived : params.Derived)
  («name» : Array Std.U8 64#usize) (set : Slice Std.Usize)
  (members : Slice dealer.Member) :
  Result (core.result.Result (alloc.vec.Vec list.Entry) dealer.Dealing)
  := do
  let i := Slice.len members
  let out := alloc.vec.Vec.with_capacity list.Entry i
  let i1 := Slice.len members
  let (out1, failed) ←
    dealer.entries_of_loop { start := 0#usize, «end» := i1 } row derived «name»
      set members out none
  match failed with
  | none => ok (core.result.Result.Ok out1)
  | some e => ok (core.result.Result.Err (dealer.Dealing.Check e))

/-- [glaze::dealer::entries]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.entries
  (list1 : list.List) (number : Std.U8) («public» : fips.Public)
  (centre : Option (Slice (Array Std.I64 256#usize)))
  (members : Slice dealer.Member) :
  Result (core.result.Result (alloc.vec.Vec list.Entry) dealer.Dealing)
  := do
  let o ← list.row number
  let r ← core.option.Option.ok_or o dealer.Dealing.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d ← params.derive val
    let «name» ← session.key_name «public»
    let set ← dealer.ids members
    let s := alloc.vec.Vec.deref set
    let b ← list.List.serves list1 val s
    if b
    then
      let b1 ← dealer.key_fits val «public»
      if b1
      then
        let b2 ← dealer.centre_fits val centre
        if b2
        then
          let s1 := alloc.vec.Vec.deref set
          let b3 ← dealer.whole val «public» centre s1 members
          if b3
          then
            let s2 := alloc.vec.Vec.deref set
            dealer.entries_of val d «name» s2 members
          else ok (core.result.Result.Err dealer.Dealing.Unsupported)
        else ok (core.result.Result.Err dealer.Dealing.Unsupported)
      else ok (core.result.Result.Err dealer.Dealing.Unsupported)
    else ok (core.result.Result.Err dealer.Dealing.Unsupported)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec list.Entry) (core.convert.FromSame dealer.Dealing)
      residual

/-- [glaze::dealer::deal_listed]: loop body 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop_body]
def _root_.glaze.dealer.deal_listed_loop.body
  (list1 : list.List) («public» : fips.Public)
  (members : alloc.vec.Vec dealer.Member)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec list.Entry))
  (failed : Option dealer.Dealing) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec list.Entry)) × (Option dealer.Dealing)) ((alloc.vec.Vec
    (alloc.vec.Vec list.Entry)) × (Option dealer.Dealing)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, failed))
  | some i =>
    let b := core.option.Option.is_none failed
    if b
    then
      let s ← list.List.impl.rows list1
      let i1 ← Slice.index_usize s i
      let s1 := alloc.vec.Vec.deref members
      let r ← dealer.entries list1 i1 «public» none s1
      match r with
      | core.result.Result.Ok made =>
        let all1 ← alloc.vec.Vec.push all made
        ok (cont (iter1, all1, failed))
      | core.result.Result.Err e => ok (cont (iter1, all, some e))
    else ok (cont (iter1, all, failed))

/-- [glaze::dealer::deal_listed]: loop 0:
    Source: 'glaze/core/src/dealer.rs' -/
@[rust_loop]
def _root_.glaze.dealer.deal_listed_loop
  (iter : core.ops.range.Range Std.Usize) (list1 : list.List)
  («public» : fips.Public) (members : alloc.vec.Vec dealer.Member)
  (all : alloc.vec.Vec (alloc.vec.Vec list.Entry))
  (failed : Option dealer.Dealing) :
  Result ((alloc.vec.Vec (alloc.vec.Vec list.Entry)) × (Option dealer.Dealing))
  := do
  loop
    (fun (iter1, all1, failed1) => dealer.deal_listed_loop.body list1 «public»
      members iter1 all1 failed1)
    (iter, all, failed)

/-- [glaze::dealer::deal_listed]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.deal_listed
  (list1 : list.List) (proof : glaze_proof.params.Params)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (fips.Public × (alloc.vec.Vec (alloc.vec.Vec
    list.Entry))) dealer.Dealing)
  := do
  let s ← list.List.impl.rows list1
  let i ← Slice.index_usize s 0#usize
  let o ← list.row i
  let r ← core.option.Option.ok_or o dealer.Dealing.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 64#usize 0#u8
    let wide ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let a1 := Array.repeat 32#usize 0#u8
    let short ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) wide
    let a3 ← list.List.seed list1 seed a2
    let (a4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) short
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a4)
    let wide1 := deref_mut_back a3
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) wide1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a5
        { «end» := 32#usize }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let a6 := to_slice_mut_back s3
    let short1 := deref_mut_back1 a6
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) short1
    let r1 ← dealer.deal_pieces val proof a7
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let («public», members) := val1
      let s4 ← list.List.impl.rows list1
      let i1 := Slice.len s4
      let all := alloc.vec.Vec.with_capacity (alloc.vec.Vec list.Entry) i1
      let s5 ← list.List.impl.rows list1
      let i2 := Slice.len s5
      let (all1, failed) ←
        dealer.deal_listed_loop { start := 0#usize, «end» := i2 } list1
          «public» members all none
      match failed with
      | none => ok (core.result.Result.Ok («public», all1))
      | some e => ok (core.result.Result.Err e)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (fips.Public × (alloc.vec.Vec (alloc.vec.Vec list.Entry)))
        (core.convert.FromSame dealer.Dealing) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (fips.Public × (alloc.vec.Vec (alloc.vec.Vec list.Entry)))
      (core.convert.FromSame dealer.Dealing) residual

/-- [glaze::dealer::tables_fit]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.tables_fit
  (row : params.Row) («public» : fips.Public)
  (installed : Option centred.Installed) :
  Result Bool
  := do
  match installed with
  | none => let b ← params.Row.centred row
            ok (¬ b)
  | some i =>
    if i.row = row.number
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 i.tr
          «public».tr
      if b
      then
        alloc.vec.partial_eq.PartialEqVec.eq (Array.Insts.CoreCmpPartialEqArray
          256#usize core.cmp.PartialEqI64) i.table.t0 «public».t0
      else ok false
    else ok false

/-- [glaze::dealer::group_listed]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.group_listed
  (number : Std.U8) (proof : glaze_proof.params.Params)
  («public» : fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (installed : Option centred.Installed) :
  Result (core.result.Result (alloc.sync.Arc session.Group) dealer.Dealing)
  := do
  let o ← list.row number
  let r ← core.option.Option.ok_or o dealer.Dealing.Unsupported
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← dealer.tables_fit val «public» installed
    if b
    then
      let r1 ← dealer.group val proof «public» centre installed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← alloc.sync.Arc.new val1
        ok (core.result.Result.Ok a)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.sync.Arc session.Group) (core.convert.FromSame dealer.Dealing)
          residual
    else ok (core.result.Result.Err dealer.Dealing.Unsupported)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.sync.Arc session.Group) (core.convert.FromSame dealer.Dealing)
      residual

/-- [glaze::dealer::group_plain]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.group_plain
  (row : params.Row) (proof : glaze_proof.params.Params)
  («public» : fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (core.result.Result (alloc.sync.Arc session.Group) dealer.Dealing)
  := do
  let b ← dealer.tabled row
  if b
  then
    let r ← dealer.group row proof «public» centre none
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← alloc.sync.Arc.new val
      ok (core.result.Result.Ok a)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.sync.Arc session.Group) (core.convert.FromSame dealer.Dealing)
        residual
  else ok (core.result.Result.Err dealer.Dealing.Unsupported)

/-- Trait implementation: [glaze::dealer::{impl core::ops::drop::Drop for glaze::dealer::Member}]
    Source: 'glaze/core/src/dealer.rs' -/
@[reducible]
def _root_.glaze.dealer.Member.Insts.CoreOpsDropDrop : core.ops.drop.Drop dealer.Member := {
  drop := dealer.Member.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::dealer::assemble]:
    Source: 'glaze/core/src/dealer.rs' -/
def _root_.glaze.dealer.assemble
  (row : params.Row) (proof : glaze_proof.params.Params)
  («public» : fips.Public)
  (centre : Option (alloc.vec.Vec (Array Std.I64 256#usize)))
  (members : alloc.vec.Vec dealer.Member) :
  Result (core.result.Result ((alloc.sync.Arc session.Group) × (alloc.vec.Vec
    session.Key)) dealer.Dealing)
  := do
  let b ← dealer.tabled row
  if b
  then dealer.assemble_on row proof «public» centre members
  else ok (core.result.Result.Err dealer.Dealing.Unsupported)

/-- [glaze::list::{glaze::list::List}::sets]:
    Source: 'glaze/core/src/list.rs' -/
def _root_.glaze.list.List.impl.sets (self : list.List) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.sets)

end glaze
