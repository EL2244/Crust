-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.ApiMessage
import Rust.AggregateVerify.Funs.ApiPublicKey
import Rust.AggregateVerify.Funs.Domains
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OraclePlain
import Rust.AggregateVerify.Funs.Register
import Rust.AggregateVerify.Funs.RegisterDraws
import Rust.AggregateVerify.Funs.RegisterSignature
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.ApiPublicKey
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.KeyList
import Rust.AggregateVerify.Types.RegisterFast
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::key_list::sigma_of]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.sigma_of
  (version : header.Version) (salt : key_list.Salt)
  (trs : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U64 7#usize)
  := do
  match salt with
  | key_list.Salt.Drawn bytes1 =>
    let s ← lift (Array.to_slice bytes1)
    let w ← base.whole_words s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        2#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        3#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        4#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        5#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w
        6#usize
    ok (Array.make 7#usize [ i, i1, i2, i3, i4, i5, i6 ])
  | key_list.Salt.Hashed =>
    let i ← header.Version.byte version
    let s ← core.slice.SliceArray.as_flattened trs
    let v ← base.whole_words s
    let s1 := alloc.vec.Vec.deref v
    oracle.plain.list_salt i s1

/-- [aggregate_verify::key_list::index_level]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.index_level_loop.body
  (below : Slice (alloc.vec.Vec Std.U64)) (salt : Array Std.U64 7#usize)
  (iter : core.ops.range.Range Std.Usize)
  (up : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done up)
  | some i =>
    let i1 ← 2#usize * i
    let v ← Slice.index_usize below i1
    let both ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let v1 ← Slice.index_usize below i3
    let s := alloc.vec.Vec.deref v1
    let both1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 both s
    let s1 := alloc.vec.Vec.deref both1
    let a ← aggregate_registry.hash.hash s1 domains.INDEX 0#u64 salt
    let s2 ← lift (Array.to_slice a)
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s2
    let up1 ← alloc.vec.Vec.push up v2
    ok (cont (iter1, up1))

/-- [aggregate_verify::key_list::index_level]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.index_level_loop
  (iter : core.ops.range.Range Std.Usize)
  (below : Slice (alloc.vec.Vec Std.U64)) (salt : Array Std.U64 7#usize)
  (up : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, up1) => key_list.index_level_loop.body below salt iter1 up1)
    (iter, up)

/-- [aggregate_verify::key_list::index_level]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.index_level
  (below : Slice (alloc.vec.Vec Std.U64)) (salt : Array Std.U64 7#usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len below
  let i1 ← i / 2#usize
  let up := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i1
  let i2 := Slice.len below
  let i3 ← i2 / 2#usize
  key_list.index_level_loop { start := 0#usize, «end» := i3 } below salt up

/-- [aggregate_verify::key_list::index_tree]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.index_tree_loop.body
  (salt : Array Std.U64 7#usize)
  (levels : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  (level : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let i := alloc.vec.Vec.len level
  if i > 1#usize
  then
    let s := alloc.vec.Vec.deref level
    let up ← key_list.index_level s salt
    let levels1 ← alloc.vec.Vec.push levels level
    ok (cont (levels1, up))
  else ok (done (levels, level))

/-- [aggregate_verify::key_list::index_tree]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.index_tree_loop
  (salt : Array Std.U64 7#usize)
  (levels : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  (level : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (levels1, level1) => key_list.index_tree_loop.body salt levels1
      level1)
    (levels, level)

/-- [aggregate_verify::key_list::index_tree]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.index_tree
  (digests : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (salt : Array Std.U64 7#usize) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (levels, level) ←
    key_list.index_tree_loop salt (alloc.vec.Vec.new (alloc.vec.Vec
      (alloc.vec.Vec Std.U64))) digests
  let levels1 ← alloc.vec.Vec.push levels level
  ok (some levels1)

/-- [aggregate_verify::key_list::ROOT_WORDS]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.key_list.ROOT_WORDS : Result Std.Usize := shake.hw 4#usize

/-- [aggregate_verify::key_list::com_plain]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.com_plain_loop.body
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (Array Std.U8 1952#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 1952#usize))) (alloc.vec.Vec (Array Std.U8 1952#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let (pk, _) ← Slice.index_usize list i
    let a ← api.public_key.PublicKey.as_bytes pk
    let keys1 ← alloc.vec.Vec.push keys a
    ok (cont (iter1, keys1))

/-- [aggregate_verify::key_list::com_plain]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.com_plain_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (keys : alloc.vec.Vec (Array Std.U8 1952#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 1952#usize))
  := do
  loop
    (fun (iter1, keys1) => key_list.com_plain_loop.body list iter1 keys1)
    (iter, keys)

/-- [aggregate_verify::key_list::com_plain]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.com_plain
  (par : Array Std.U64 7#usize) (sigma : Array Std.U64 7#usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) key_list.ListError)
  := do
  let i := Slice.len list
  let keys := alloc.vec.Vec.with_capacity (Array Std.U8 1952#usize) i
  let i1 := Slice.len list
  let keys1 ←
    key_list.com_plain_loop { start := 0#usize, «end» := i1 } list keys
  let i2 ← Array.index_usize par 0#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← Array.index_usize par 4#usize
  let i5 ← lift (UScalar.cast .Usize i4)
  let a ← header.salt_of sigma
  let s := alloc.vec.Vec.deref keys1
  let r ← aggregate_registry.tree.commitment i3 i5 a s
  match r with
  | core.result.Result.Ok com => ok (core.result.Result.Ok com)
  | core.result.Result.Err i6 =>
    ok (core.result.Result.Err (key_list.ListError.Short i6))

/-- [aggregate_verify::key_list::com_of]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.com_of
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (s : header.Version) (par : Array Std.U64 7#usize)
  (sigma : Array Std.U64 7#usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (runner : R) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) key_list.ListError)
  := do
  let b ←
    header.Version.Insts.CoreCmpPartialEqVersion.eq s header.Version.Module
  if b
  then key_list.com_plain par sigma list
  else key_list.com_in_lanes registerfastRunnerInst s par sigma list runner

/-- [aggregate_verify::key_list::shard]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.shard
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (s : header.Version) (par : Array Std.U64 7#usize)
  (sigma : Array Std.U64 7#usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) («from» : Std.Usize) (runner : R) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) key_list.ListError)
  := do
  let r ← key_list.com_of registerfastRunnerInst s par sigma list runner
  match r with
  | core.result.Result.Ok com =>
    let a ← register.prefix par
    let s1 ← lift (Array.to_slice a)
    let described ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
    let s2 := alloc.vec.Vec.deref com
    let described1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU64 described s2
    let s3 := alloc.vec.Vec.deref described1
    let a1 ← header.salt_of sigma
    let d ← aggregate_registry.hash.hash s3 domains.SHARD 0#u64 a1
    let s4 ← lift (Array.to_slice d)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s4
    ok (core.result.Result.Ok v)
  | core.result.Result.Err le =>
    match le with
    | key_list.ListError.Empty => ok r
    | key_list.ListError.TooMany => ok r
    | key_list.ListError.Duplicate _ _ => ok r
    | key_list.ListError.Weights => ok r
    | key_list.ListError.SameAddress _ _ => ok r
    | key_list.ListError.Short i =>
      let i1 ← «from» + i
      ok (core.result.Result.Err (key_list.ListError.Short i1))
    | key_list.ListError.OtherHeader => ok r
    | key_list.ListError.SaltKind => ok r

/-- [aggregate_verify::key_list::shards]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.shards_loop.body
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (s : header.Version) (par : Array Std.U64 7#usize)
  (sigma : Array Std.U64 7#usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (per : Std.Usize) (runner : R)
  (digests : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («from» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × Std.Usize)
    (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
    key_list.ListError))
  := do
  let i := Slice.len list
  if «from» < i
  then
    let i1 := Slice.len list
    let i2 ← i1 - «from»
    let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize per i2
    let «to» ← «from» + i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
        core.num.niche_types.NonZeroU64Inner))) list
        { start := «from», «end» := «to» }
    let r ← key_list.shard registerfastRunnerInst s par sigma s1 «from» runner
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let digests1 ← alloc.vec.Vec.push digests val
      ok (cont (digests1, «to»))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U64)) (core.convert.FromSame
          key_list.ListError) residual
      ok (done r1)
  else ok (done (core.result.Result.Ok digests))

/-- [aggregate_verify::key_list::shards]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.shards_loop
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (s : header.Version) (par : Array Std.U64 7#usize)
  (sigma : Array Std.U64 7#usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (per : Std.Usize) (runner : R)
  (digests : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («from» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
    key_list.ListError)
  := do
  loop
    (fun (digests1, from1) => key_list.shards_loop.body registerfastRunnerInst
      s par sigma list per runner digests1 from1)
    (digests, «from»)

/-- [aggregate_verify::key_list::shards]:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[reducible]
def _root_.aggregate_verify.key_list.shards
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (s : header.Version) (par : Array Std.U64 7#usize)
  (sigma : Array Std.U64 7#usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (per : Std.Usize) (runner : R) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
    key_list.ListError)
  := do
  key_list.shards_loop registerfastRunnerInst s par sigma list per runner
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)) 0#usize

/-- [aggregate_verify::key_list::addresses_of]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.addresses_of_loop.body
  (trs : Slice (Array Std.U8 64#usize)) (iter : core.ops.range.Range Std.Usize)
  (addresses : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done addresses)
  | some i =>
    let a ← Slice.index_usize trs i
    let i1 ← register.draws.address a
    let addresses1 ← alloc.vec.Vec.push addresses i1
    ok (cont (iter1, addresses1))

/-- [aggregate_verify::key_list::addresses_of]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.addresses_of_loop
  (iter : core.ops.range.Range Std.Usize) (trs : Slice (Array Std.U8 64#usize))
  (addresses : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, addresses1) => key_list.addresses_of_loop.body trs iter1
      addresses1)
    (iter, addresses)

/-- [aggregate_verify::key_list::addresses_of]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.addresses_of
  (trs : Slice (Array Std.U8 64#usize)) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len trs
  let addresses := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len trs
  key_list.addresses_of_loop { start := 0#usize, «end» := i1 } trs addresses

/-- [aggregate_verify::key_list::weights_of]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.weights_of_loop.body
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let (_, nz) ← Slice.index_usize list i
    let i1 ← base.number nz
    let weights1 ← alloc.vec.Vec.push weights i1
    ok (cont (iter1, weights1))

/-- [aggregate_verify::key_list::weights_of]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.weights_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (weights : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, weights1) => key_list.weights_of_loop.body list iter1
      weights1)
    (iter, weights)

/-- [aggregate_verify::key_list::weights_of]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.weights_of
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len list
  let weights := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len list
  key_list.weights_of_loop { start := 0#usize, «end» := i1 } list weights

/-- [aggregate_verify::key_list::trs_of]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.trs_of_loop.body
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (iter : core.ops.range.Range Std.Usize)
  (trs : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done trs)
  | some i =>
    let (pk, _) ← Slice.index_usize list i
    let a ← api.public_key.PublicKey.as_bytes pk
    let s ← lift (Array.to_slice a)
    let a1 ← mldsa.hash.tr s
    let trs1 ← alloc.vec.Vec.push trs a1
    ok (cont (iter1, trs1))

/-- [aggregate_verify::key_list::trs_of]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.trs_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (trs : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, trs1) => key_list.trs_of_loop.body list iter1 trs1)
    (iter, trs)

/-- [aggregate_verify::key_list::trs_of]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.trs_of
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len list
  let trs := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len list
  key_list.trs_of_loop { start := 0#usize, «end» := i1 } list trs

/-- [aggregate_verify::key_list::screened]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.screened
  (entry : header.Version) (s : header.Version)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (salt : key_list.Salt) :
  Result (core.result.Result ((alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec Std.U64)) key_list.ListError)
  := do
  let b ← header.Version.serves entry s
  let r ← base.demand b key_list.ListError.Empty
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b1 ← core.slice.Slice.is_empty list
    if b1
    then ok (core.result.Result.Err key_list.ListError.Empty)
    else
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          header.Version.Insts.CoreCmpPartialEqVersion s header.Version.Level3
      let b3 : Bool ←
        if b2
        then ok true
        else
          match salt with
          | key_list.Salt.Drawn _ => ok true
          | key_list.Salt.Hashed => ok false
      let r1 ← base.demand b3 key_list.ListError.SaltKind
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i := Slice.len list
        let i1 ← lift (UScalar.cast .U64 i)
        let o ← header.class_of s i1
        let r2 ← core.option.Option.ok_or o key_list.ListError.TooMany
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let trs ← key_list.trs_of list
          let s1 := alloc.vec.Vec.deref trs
          let o1 ← register.duplicate s1
          match o1 with
          | none =>
            let weights ← key_list.weights_of list
            let s2 := alloc.vec.Vec.deref weights
            let o2 ← header.total_of s2
            let b4 := core.option.Option.is_none o2
            if b4
            then ok (core.result.Result.Err key_list.ListError.Weights)
            else
              let s3 := alloc.vec.Vec.deref trs
              let v ← key_list.addresses_of s3
              let s4 := alloc.vec.Vec.deref v
              let o3 ←
                register.first_repeat core.cmp.OrdU64 core.marker.CopyU64 s4
              match o3 with
              | none => ok (core.result.Result.Ok (trs, weights))
              | some p =>
                let (i2, j) := p
                ok (core.result.Result.Err (key_list.ListError.SameAddress i2
                  j))
          | some p =>
            let (i2, j) := p
            ok (core.result.Result.Err (key_list.ListError.Duplicate i2 j))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U64))
            (core.convert.FromSame key_list.ListError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U64))
          (core.convert.FromSame key_list.ListError) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U64))
      (core.convert.FromSame key_list.ListError) residual

/-- [aggregate_verify::key_list::par]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.par (ln : Std.U8) : Result (Option (Array Std.U64 7#usize)) := do
  match ln with
  | 8#uscalar =>
    let i ← core.convert.IntoFrom.into core.convert.FromU64U8 8#u8
    ok (some
      (Array.make 7#usize [ i, 512#u64, 25#u64, 19#u64, 4#u64, 2#u64, 1#u64 ]))
  | 10#uscalar =>
    let i ← core.convert.IntoFrom.into core.convert.FromU64U8 10#u8
    ok (some
      (Array.make 7#usize [ i, 512#u64, 34#u64, 17#u64, 5#u64, 2#u64, 1#u64 ]))
  | 12#uscalar =>
    let i ← core.convert.IntoFrom.into core.convert.FromU64U8 12#u8
    ok (some
      (Array.make 7#usize [ i, 512#u64, 50#u64, 19#u64, 5#u64, 2#u64, 1#u64 ]))
  | _ => ok none

/-- [aggregate_verify::key_list::register_with]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.register_with_loop.body
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec api.public_key.PublicKey) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    api.public_key.PublicKey)) (alloc.vec.Vec api.public_key.PublicKey))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let (pk, _) ← Slice.index_usize list i
    let pk1 ← api.public_key.PublicKey.Insts.CoreCloneClone.clone pk
    let keys1 ← alloc.vec.Vec.push keys pk1
    ok (cont (iter1, keys1))

/-- [aggregate_verify::key_list::register_with]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.register_with_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)))
  (keys : alloc.vec.Vec api.public_key.PublicKey) :
  Result (alloc.vec.Vec api.public_key.PublicKey)
  := do
  loop
    (fun (iter1, keys1) => key_list.register_with_loop.body list iter1 keys1)
    (iter, keys)

/-- [aggregate_verify::key_list::register_with]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.register_with
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (entry : header.Version) (s : header.Version)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (salt : key_list.Salt) (runner : R) :
  Result (core.result.Result key_list.KeyList key_list.ListError)
  := do
  let r ← key_list.screened entry s list salt
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (trs, weights) := val
    let i := Slice.len list
    let i1 ← lift (UScalar.cast .U64 i)
    let o ← header.class_of s i1
    let r1 ← core.option.Option.ok_or o key_list.ListError.TooMany
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (lc, ln) := val1
      let s1 := alloc.vec.Vec.deref trs
      let sigma ← key_list.sigma_of s salt s1
      let o1 ← key_list.par ln
      let r2 ← core.option.Option.ok_or o1 key_list.ListError.TooMany
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 ← header.keys_a_shard s lc ln
        let i3 ← lift (UScalar.cast .Usize i2)
        let r3 ←
          key_list.shards registerfastRunnerInst s val2 sigma list i3 runner
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i4 ← lc - ln
          let i5 ← 1#usize <<< i4
          let i6 ← key_list.ROOT_WORDS
          let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
          let val4 ←
            alloc.vec.Vec.resize (core.clone.CloneallocvecVec
              core.clone.CloneU64) val3 i5 v
          let a ← header.salt_of sigma
          let o2 ← key_list.index_tree val4 a
          let r4 ← core.option.Option.ok_or o2 key_list.ListError.TooMany
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let s2 := alloc.vec.Vec.deref val5
            let o3 ← core.slice.Slice.last s2
            let r5 ← core.option.Option.ok_or o3 key_list.ListError.TooMany
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val6 =>
              let s3 := alloc.vec.Vec.deref val6
              let o4 ← core.slice.Slice.first s3
              let r6 ← core.option.Option.ok_or o4 key_list.ListError.TooMany
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val7 =>
                let s4 := alloc.vec.Vec.deref val7
                let s5 := alloc.vec.Vec.deref weights
                let o5 ← header.Header.from_parts s s4 sigma s5
                let r7 ← core.option.Option.ok_or o5 key_list.ListError.Weights
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val8 =>
                  let i7 := Slice.len list
                  let keys :=
                    alloc.vec.Vec.with_capacity api.public_key.PublicKey i7
                  let i8 := Slice.len list
                  let keys1 ←
                    key_list.register_with_loop
                      { start := 0#usize, «end» := i8 } list keys
                  let a1 ←
                    alloc.sync.Arc.new
                      ({ header := val8, keys := keys1, index := val5 } :
                      key_list.Inner)
                  ok (core.result.Result.Ok a1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key_list.KeyList (core.convert.FromSame key_list.ListError)
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key_list.KeyList (core.convert.FromSame key_list.ListError)
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key_list.KeyList (core.convert.FromSame key_list.ListError)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key_list.KeyList (core.convert.FromSame key_list.ListError)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key_list.KeyList (core.convert.FromSame key_list.ListError)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key_list.KeyList (core.convert.FromSame key_list.ListError) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key_list.KeyList (core.convert.FromSame key_list.ListError) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key_list.KeyList (core.convert.FromSame key_list.ListError) residual

/-- [aggregate_verify::key_list::{aggregate_verify::key_list::KeyList}::header]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.KeyList.header
  (self : key_list.KeyList) : Result header.Header := do
  let i ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
  ok i.header

/-- [aggregate_verify::key_list::rebuild_with::{impl core::ops::function::FnMut<(usize,), u8> for aggregate_verify::key_list::rebuild_with::{closure}<'_0, R>}::call_mut]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (c : key_list.rebuild_with.closure R) (tupled_args : Std.Usize) :
  Result (Std.U8 × (key_list.rebuild_with.closure R))
  := do
  let i ← tupled_args / 8#usize
  let i1 ← Array.index_usize c i
  let i2 ← tupled_args % 8#usize
  let i3 ← 8#usize * i2
  let i4 ← i1 >>> i3
  let i5 ← lift (UScalar.cast .U8 i4)
  ok (i5, c)

/-- [aggregate_verify::key_list::rebuild_with::{impl core::ops::function::FnOnce<(usize,), u8> for aggregate_verify::key_list::rebuild_with::{closure}<'_0, R>}::call_once]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (c : key_list.rebuild_with.closure R) (i : Std.Usize) :
  Result Std.U8
  := do
  let (i1, _) ←
    key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
      registerfastRunnerInst c i
  ok i1

/-- Trait implementation: [aggregate_verify::key_list::rebuild_with::{impl core::ops::function::FnOnce<(usize,), u8> for aggregate_verify::key_list::rebuild_with::{closure}<'_0, R>}]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[reducible]
def _root_.aggregate_verify.key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8 {R :
  Type} (registerfastRunnerInst : register.fast.Runner R) :
  core.ops.function.FnOnce (key_list.rebuild_with.closure R) Std.Usize Std.U8
  := {
  call_once :=
    key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8.call_once
    registerfastRunnerInst
}

/-- Trait implementation: [aggregate_verify::key_list::rebuild_with::{impl core::ops::function::FnMut<(usize,), u8> for aggregate_verify::key_list::rebuild_with::{closure}<'_0, R>}]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[reducible]
def _root_.aggregate_verify.key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 {R :
  Type} (registerfastRunnerInst : register.fast.Runner R) :
  core.ops.function.FnMut (key_list.rebuild_with.closure R) Std.Usize Std.U8
  := {
  FnOnceInst :=
    key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU8
    registerfastRunnerInst
  call_mut :=
    key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    registerfastRunnerInst
}

/-- [aggregate_verify::key_list::rebuild_with]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.rebuild_with
  {R : Type} (registerfastRunnerInst : register.fast.Runner R)
  (entry : header.Version)
  (list : Slice (api.public_key.PublicKey × (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner))) (c : header.Header) (runner : R) :
  Result (core.result.Result key_list.KeyList key_list.ListError)
  := do
  let v ← header.Header.impl.version c
  let b ← header.Version.Insts.CoreCmpPartialEqVersion.eq v entry
  let r ← base.demand b key_list.ListError.OtherHeader
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let sigma ← header.Header.sigma c
    let a ←
      core.array.from_fn 56#usize
        (key_list.rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8
        registerfastRunnerInst) sigma
    let r1 ← key_list.screened entry entry list (key_list.Salt.Drawn a)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i := Slice.len list
      let i1 ← lift (UScalar.cast .U64 i)
      let i2 ← header.Header.impl.n c
      let i3 ← lift (core.convert.num.FromU64U32.from i2)
      let r2 ← base.demand (i1 = i3) key_list.ListError.OtherHeader
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ←
          key_list.register_with registerfastRunnerInst entry entry list
            (key_list.Salt.Drawn a) runner
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let h ← key_list.KeyList.header val
          let b1 ← header.Header.Insts.CoreCmpPartialEqHeader.eq h c
          let r4 ← base.demand b1 key_list.ListError.OtherHeader
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok val)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key_list.KeyList (core.convert.FromSame key_list.ListError)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key_list.KeyList (core.convert.FromSame key_list.ListError)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key_list.KeyList (core.convert.FromSame key_list.ListError) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key_list.KeyList (core.convert.FromSame key_list.ListError) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key_list.KeyList (core.convert.FromSame key_list.ListError) residual

/-- [aggregate_verify::key_list::ball_fits]: loop body 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.key_list.ball_fits_loop.body
  (bytes1 : Array Std.U8 264#usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some t =>
    if kept < 49#usize
    then
      let i ← Array.index_usize bytes1 t
      let i1 ← lift (core.convert.num.FromUsizeU8.from i)
      let i2 ← 207#usize + kept
      if i1 <= i2
      then let kept1 ← kept + 1#usize
           ok (cont (iter1, kept1))
      else ok (cont (iter1, kept))
    else ok (cont (iter1, kept))

/-- [aggregate_verify::key_list::ball_fits]: loop 0:
    Source: 'aggregate/verify/src/key_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.key_list.ball_fits_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Array Std.U8 264#usize)
  (kept : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, kept1) => key_list.ball_fits_loop.body bytes1 iter1 kept1)
    (iter, kept)

/-- [aggregate_verify::key_list::ball_fits]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.ball_fits
  (c_tilde : Slice Std.U8) (cap : Std.Usize) : Result Bool := do
  let bytes1 := Array.repeat 264#usize 0#u8
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x c_tilde
  let s ← mldsa.keccak.Xof.finish x1
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut bytes1)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let bytes2 := to_slice_mut_back s2
  let kept ←
    key_list.ball_fits_loop { start := 8#usize, «end» := cap } bytes2 0#usize
  ok (kept = 49#usize)

/-- [aggregate_verify::key_list::{aggregate_verify::key_list::KeyList}::key]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.KeyList.key
  (self : key_list.KeyList) (index : Std.U32) :
  Result (Option api.public_key.PublicKey)
  := do
  let i ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
  let s := alloc.vec.Vec.deref i.keys
  let i1 ← lift (UScalar.cast .Usize index)
  core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
    api.public_key.PublicKey) s i1

/-- [aggregate_verify::key_list::{aggregate_verify::key_list::KeyList}::check_signature]:
    Source: 'aggregate/verify/src/key_list.rs' -/
def _root_.aggregate_verify.key_list.KeyList.check_signature
  (self : key_list.KeyList) (m : api.message.Message) (index : Std.U32)
  (sig : Slice Std.U8) :
  Result (core.result.Result key_list.Checked api.public_key.BadSignature)
  := do
  let o ← key_list.KeyList.key self index
  let r ← core.option.Option.ok_or o api.public_key.BadSignature.Index
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len sig
    let r1 ←
      base.demand (i = register.signature.SIG_BYTES)
        api.public_key.BadSignature.Signature
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let copy := Array.repeat 3309#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut copy)
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s sig
      let copy1 := to_slice_mut_back s1
      let a ← api.public_key.PublicKey.as_bytes val
      let s2 ← lift (Array.to_slice a)
      let s3 ← api.message.Message.impl.mprime m
      let s4 ← lift (Array.to_slice copy1)
      let valid ←
        mldsa.verify.verify_internal mldsa.params.Set.MlDsa65 s2 s3 s4
      let b : Bool ←
        if valid
        then
          do
          let s5 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) copy1
              { «end» := 48#usize }
          let s6 ← api.message.Message.impl.mprime m
          let i1 := Slice.len s6
          let i2 ← register.signature.stream_cap i1
          key_list.ball_fits s5 i2
        else ok false
      let r2 ← base.demand b api.public_key.BadSignature.Signature
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
        let i2 ← header.Header.impl.id i1.header
        let m1 ← api.message.Message.Insts.CoreCloneClone.clone m
        ok (core.result.Result.Ok
          { id := i2, message := m1, index, sig := copy1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key_list.Checked (core.convert.FromSame api.public_key.BadSignature)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key_list.Checked (core.convert.FromSame api.public_key.BadSignature)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key_list.Checked (core.convert.FromSame api.public_key.BadSignature)
      residual

end aggregate_verify
