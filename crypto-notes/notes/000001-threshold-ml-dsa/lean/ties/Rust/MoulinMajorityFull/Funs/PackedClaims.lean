-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.PackedReveal
import Rust.MoulinMajorityFull.Funs.PackedWeights
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedClaims
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::claims::add_claim]:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
def _root_.moulin_majority_full.packed.claims.add_claim
  (x : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (y : alloc.vec.Vec field.Fp) (rest : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (pair : Array field.Fp 2#usize)
  (v : field.Fp) :
  Result ((alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) × (alloc.vec.Vec
    field.Fp) × (field.Ext field.Fp 8#usize 7#usize))
  := do
  let f ← Array.index_usize pair 0#usize
  let e ←
    field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
  let x1 ← alloc.vec.Vec.push x e
  let f1 ← Array.index_usize pair 1#usize
  let y1 ← alloc.vec.Vec.push y f1
  let e1 ←
    field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
  let rest1 ←
    field.Ext.Insts.CoreOpsArithAddExtExt.add
      field.Fp.Insts.Moulin_majority_fullFieldScalar rest e1
  ok (x1, y1, rest1)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 1:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop0.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (reveal : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (outs : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outs)
  | some i =>
    let f ← RevealsInst.out reveals reveal i
    let outs1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes outs f
    ok (cont (iter1, outs1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 1:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop0
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S) (reveal : Std.Usize)
  (outs : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, outs1) => packed.claims.first_part_loop0_loop0.body
      RevealsInst reveals reveal iter1 outs1)
    (iter, outs)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 3:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop0.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 3:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop0
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop1_loop0.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 4:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop1.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 4:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop1
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop1_loop1.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 5:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop2.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 5:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop2
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop1_loop2.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 6:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop3.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 6:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop3
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop1_loop3.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 7:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop4.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 7:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1_loop4
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop1_loop4.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 2:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (c : Std.Usize) (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (reveal : Std.Usize) (count : Std.Usize) (pairs : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (rest : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (claims : Std.U64)
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (mixed : Std.Usize) (unit : field.Ext field.Fp 8#usize 7#usize)
  (kind : packed.reveal.Kind) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × Std.Usize ×
    (field.Ext field.Fp 8#usize 7#usize) × packed.reveal.Kind) ((secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × Std.Usize ×
    (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, rest, weight, claims, mixes, mixed, unit))
  | some i =>
    let v ← RevealsInst.v reveals reveal i
    match kind with
    | packed.reveal.Kind.Square =>
      let a ← RevealsInst.pair reveals reveal 0#usize 0#usize i
      let root ← RevealsInst.out reveals reveal i
      let i1 ← count + i
      let «over» ← RevealsInst.out reveals reveal i1
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) x
      let (v2, deref_mut_back1) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) y
      let f ← field.Fp.Insts.CoreOpsArithSubFpFp.sub a root
      let f1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add a root
      let (v3, v4, rest1) ←
        packed.claims.add_claim v1 v2 rest weight
          (Array.make 2#usize [ f, f1 ]) v
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let x1 := deref_mut_back v3
      let (v5, deref_mut_back2) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) x1
      let y1 := deref_mut_back1 v4
      let (v6, deref_mut_back3) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) y1
      let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v field.Fp.ONE
      let (v7, v8, rest2) ←
        packed.claims.add_claim v5 v6 rest1 weight1
          (Array.make 2#usize [ «over», root ]) f2
      let claims1 ← claims + 1#u64
      let weight2 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight1
          matrix
      let claims2 ← claims1 + 1#u64
      let y2 := deref_mut_back3 v8
      let x2 := deref_mut_back2 v7
      ok (cont (iter1, x2, y2, rest2, weight2, claims2, mixes, mixed, unit,
        packed.reveal.Kind.Square))
    | packed.reveal.Kind.Masked =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop1_loop0 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let f ← RevealsInst.out reveals reveal i
      let lessened ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v f
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          lessened
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Masked))
    | packed.reveal.Kind.Mixed =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop1_loop1 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let i1 ← mixed % c
      let unit1 ← if i1 = 0#usize
                  then ok weight
                  else ok unit
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) mixes
      let i2 ← mixed % c
      let e1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
          field.Fp 8#usize 7#usize)) v1 i2
      let f ← RevealsInst.out reveals reveal i
      let e2 ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar unit1 f
      let e3 ←
        field.Ext.Insts.CoreOpsArithSubExtExt.sub
          field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
      let (v2, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) mixes
      let i3 ← mixed % c
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (field.Ext field.Fp 8#usize 7#usize)) v2 i3
      let mixed1 ← mixed + 1#usize
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      let v3 := index_mut_back e3
      let mixes1 := deref_mut_back v3
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes1, mixed1, unit1,
        packed.reveal.Kind.Mixed))
    | packed.reveal.Kind.Nx =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop1_loop2 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Nx))
    | packed.reveal.Kind.Tie =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop1_loop3 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Tie))
    | packed.reveal.Kind.Good =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop1_loop4 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Good))

/-- [moulin_majority_full::packed::claims::first_part]: loop 2:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop1
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S) (c : Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (rest : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (claims : Std.U64)
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (mixed : Std.Usize) (unit : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize) (reveal : Std.Usize)
  (kind : packed.reveal.Kind) (count : Std.Usize) (pairs : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize
    7#usize) × (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × Std.Usize ×
    (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, x1, y1, rest1, weight1, claims1, mixes1, mixed1, unit1, kind1)
      => packed.claims.first_part_loop0_loop1.body RevealsInst reveals c matrix
      reveal count pairs iter1 x1 y1 rest1 weight1 claims1 mixes1 mixed1 unit1
      kind1)
    (iter, x, y, rest, weight, claims, mixes, mixed, unit, kind)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 9:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop0.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 9:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop0
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop2_loop0.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 10:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop1.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 10:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop1
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop2_loop1.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 11:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop2.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 11:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop2
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop2_loop2.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 12:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop3.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 12:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop3
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop2_loop3.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 13:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop4.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ← RevealsInst.pair reveals reveal p 0#usize i
    let e ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight f
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let f1 ← RevealsInst.pair reveals reveal p 1#usize i
    let y1 ← secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y f1
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 13:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2_loop4
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (weight : field.Ext field.Fp 8#usize 7#usize) (reveal : Std.Usize)
  (i : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop0_loop2_loop4.body
      RevealsInst reveals weight reveal i iter1 x1 y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 8:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (c : Std.Usize) (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (reveal : Std.Usize) (count : Std.Usize) (pairs : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (rest : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (claims : Std.U64)
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (mixed : Std.Usize) (unit : field.Ext field.Fp 8#usize 7#usize)
  (kind : packed.reveal.Kind) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × Std.Usize ×
    (field.Ext field.Fp 8#usize 7#usize) × packed.reveal.Kind) ((secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × Std.Usize ×
    (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, rest, weight, claims, mixes, mixed, unit))
  | some i =>
    let v ← RevealsInst.v reveals reveal i
    match kind with
    | packed.reveal.Kind.Square =>
      let a ← RevealsInst.pair reveals reveal 0#usize 0#usize i
      let root ← RevealsInst.out reveals reveal i
      let i1 ← count + i
      let «over» ← RevealsInst.out reveals reveal i1
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) x
      let (v2, deref_mut_back1) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) y
      let f ← field.Fp.Insts.CoreOpsArithSubFpFp.sub a root
      let f1 ← field.Fp.Insts.CoreOpsArithAddFpFp.add a root
      let (v3, v4, rest1) ←
        packed.claims.add_claim v1 v2 rest weight
          (Array.make 2#usize [ f, f1 ]) v
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let x1 := deref_mut_back v3
      let (v5, deref_mut_back2) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) x1
      let y1 := deref_mut_back1 v4
      let (v6, deref_mut_back3) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) y1
      let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v field.Fp.ONE
      let (v7, v8, rest2) ←
        packed.claims.add_claim v5 v6 rest1 weight1
          (Array.make 2#usize [ «over», root ]) f2
      let claims1 ← claims + 1#u64
      let weight2 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight1
          matrix
      let claims2 ← claims1 + 1#u64
      let y2 := deref_mut_back3 v8
      let x2 := deref_mut_back2 v7
      ok (cont (iter1, x2, y2, rest2, weight2, claims2, mixes, mixed, unit,
        packed.reveal.Kind.Square))
    | packed.reveal.Kind.Masked =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop2_loop0 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let f ← RevealsInst.out reveals reveal i
      let lessened ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v f
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          lessened
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Masked))
    | packed.reveal.Kind.Mixed =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop2_loop1 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let i1 ← mixed % c
      let unit1 ← if i1 = 0#usize
                  then ok weight
                  else ok unit
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) mixes
      let i2 ← mixed % c
      let e1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
          field.Fp 8#usize 7#usize)) v1 i2
      let f ← RevealsInst.out reveals reveal i
      let e2 ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar unit1 f
      let e3 ←
        field.Ext.Insts.CoreOpsArithSubExtExt.sub
          field.Fp.Insts.Moulin_majority_fullFieldScalar e1 e2
      let (v2, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)) mixes
      let i3 ← mixed % c
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (field.Ext field.Fp 8#usize 7#usize)) v2 i3
      let mixed1 ← mixed + 1#usize
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      let v3 := index_mut_back e3
      let mixes1 := deref_mut_back v3
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes1, mixed1, unit1,
        packed.reveal.Kind.Mixed))
    | packed.reveal.Kind.Nx =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop2_loop2 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Nx))
    | packed.reveal.Kind.Tie =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop2_loop3 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Tie))
    | packed.reveal.Kind.Good =>
      let (x1, y1) ←
        packed.claims.first_part_loop0_loop2_loop4 RevealsInst
          { start := 0#usize, «end» := pairs } reveals x y weight reveal i
      let e ←
        field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar weight v
      let rest1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar rest e
      let weight1 ←
        field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar weight
          matrix
      let claims1 ← claims + 1#u64
      ok (cont (iter1, x1, y1, rest1, weight1, claims1, mixes, mixed, unit,
        packed.reveal.Kind.Good))

/-- [moulin_majority_full::packed::claims::first_part]: loop 8:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0_loop2
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S) (c : Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (rest : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (claims : Std.U64)
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (mixed : Std.Usize) (unit : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize) (reveal : Std.Usize)
  (kind : packed.reveal.Kind) (count : Std.Usize) (pairs : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize
    7#usize) × (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × Std.Usize ×
    (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, x1, y1, rest1, weight1, claims1, mixes1, mixed1, unit1, kind1)
      => packed.claims.first_part_loop0_loop2.body RevealsInst reveals c matrix
      reveal count pairs iter1 x1 y1 rest1 weight1 claims1 mixes1 mixed1 unit1
      kind1)
    (iter, x, y, rest, weight, claims, mixes, mixed, unit, kind)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 0:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop0.body
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (r : field.Ext field.Fp 8#usize 7#usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize)) (k : Std.Usize)
  (c : Std.Usize) (matrix : Array (Array field.Fp 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (rest : field.Ext field.Fp 8#usize 7#usize)
  (z : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (claims : Std.U64)
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (mixed : Std.Usize) (unit : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize 7#usize) ×
    (field.Ext field.Fp 8#usize 7#usize) × (field.Ext field.Fp 8#usize 7#usize)
    × Std.U64 × (secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize
    7#usize))) × Std.Usize × (field.Ext field.Fp 8#usize 7#usize))
    ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize
    7#usize) × (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, rest, z, claims, mixes))
  | some reveal =>
    let kind ← RevealsInst.kind reveals reveal
    let count ← RevealsInst.values reveals reveal
    let pairs ← RevealsInst.pairs reveals reveal
    let i ← packed.reveal.Kind.side kind
    if i > 0#usize
    then
      let i1 ← k * count
      let v := alloc.vec.Vec.with_capacity field.Fp i1
      let outs ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) v
      let i2 ← k * count
      let outs1 ←
        packed.claims.first_part_loop0_loop0 RevealsInst
          { start := 0#usize, «end» := i2 } reveals reveal outs
      let i3 ← claims + 1#u64
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) outs1
      let s := alloc.vec.Vec.deref v1
      let e ← packed.weights.by_slots r i3 factors s
      let z1 ←
        field.Ext.Insts.CoreOpsArithAddExtExt.add
          field.Fp.Insts.Moulin_majority_fullFieldScalar z e
      let (x1, y1, rest1, weight1, claims1, mixes1, mixed1, unit1) ←
        packed.claims.first_part_loop0_loop1 RevealsInst
          { start := 0#usize, «end» := count } reveals c x y rest weight claims
          mixes mixed unit matrix reveal kind count pairs
      ok (cont (iter1, x1, y1, rest1, z1, weight1, claims1, mixes1, mixed1,
        unit1))
    else
      let (x1, y1, rest1, weight1, claims1, mixes1, mixed1, unit1) ←
        packed.claims.first_part_loop0_loop2 RevealsInst
          { start := 0#usize, «end» := count } reveals c x y rest weight claims
          mixes mixed unit matrix reveal kind count pairs
      ok (cont (iter1, x1, y1, rest1, z, weight1, claims1, mixes1, mixed1,
        unit1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 0:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop0
  {S : Type} (RevealsInst : packed.claims.Reveals S)
  (iter : core.ops.range.Range Std.Usize) (reveals : S)
  (r : field.Ext field.Fp 8#usize 7#usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize)) (k : Std.Usize)
  (c : Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (rest : field.Ext field.Fp 8#usize 7#usize)
  (z : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) (claims : Std.U64)
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (mixed : Std.Usize) (unit : field.Ext field.Fp 8#usize 7#usize)
  (matrix : Array (Array field.Fp 8#usize) 8#usize) :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (field.Ext field.Fp 8#usize
    7#usize) × (field.Ext field.Fp 8#usize 7#usize) × Std.U64 × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))))
  := do
  loop
    (fun (iter1, x1, y1, rest1, z1, weight1, claims1, mixes1, mixed1, unit1) =>
      packed.claims.first_part_loop0.body RevealsInst reveals r factors k c
      matrix iter1 x1 y1 rest1 z1 weight1 claims1 mixes1 mixed1 unit1)
    (iter, x, y, rest, z, weight, claims, mixes, mixed, unit)

/-- [moulin_majority_full::packed::claims::first_part]: loop body 14:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.claims.first_part_loop1.body
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))) × (secret.Secret
    (alloc.vec.Vec field.Fp))) ((secret.Secret (alloc.vec.Vec (field.Ext
    field.Fp 8#usize 7#usize))) × (secret.Secret (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar)) mixes
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) v i
    let x1 ←
      secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
        7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x e
    let y1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y
        field.Fp.ZERO
    ok (cont (iter1, x1, y1))

/-- [moulin_majority_full::packed::claims::first_part]: loop 14:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.claims.first_part_loop1
  (iter : core.ops.range.Range Std.Usize)
  (x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  (y : secret.Secret (alloc.vec.Vec field.Fp))
  (mixes : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  :
  Result ((secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
    × (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, x1, y1) => packed.claims.first_part_loop1.body mixes iter1 x1
      y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::claims::first_part]:
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
def _root_.moulin_majority_full.packed.claims.first_part
  {S : Type} (RevealsInst : packed.claims.Reveals S) (reveals : S)
  (r : field.Ext field.Fp 8#usize 7#usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (slots : Slice field.Fp) («at» : field.Fp) (length : Std.Usize) :
  Result packed.claims.FirstPart
  := do
  let k := Slice.len factors
  let c ← core.num.Usize.div_ceil hadamard.SYLVESTER k
  let v :=
    alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) length
  let x ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v
  let v1 := alloc.vec.Vec.with_capacity field.Fp length
  let y ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let rest ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let z ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let e ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let v2 ←
    alloc.vec.from_elem (field.Ext.Insts.CoreCloneClone 8#usize 7#usize
      field.Fp.Insts.CoreCloneClone) e c
  let mixes ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) v2
  let unit ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let matrix ←
    field.Ext.matrix field.Fp.Insts.Moulin_majority_fullFieldScalar r
  let i ← RevealsInst.reveals reveals
  let (x1, y1, rest1, z1, claims, mixes1) ←
    packed.claims.first_part_loop0 RevealsInst { start := 0#usize, «end» := i }
      reveals r factors k c x y rest z r 0#u64 mixes 0#usize unit matrix
  let x2 ←
    secret.SecretVec.push (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize
      7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) x1 rest1
  let y2 ←
    secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes y1 field.Fp.ONE
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) y2
  let place := alloc.vec.Vec.len v3
  let (x3, y3) ←
    packed.claims.first_part_loop1 { start := 0#usize, «end» := c } x2 y2
      mixes1
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) x3
  let i1 := alloc.vec.Vec.len v4
  massert (i1 <= length)
  let (v5, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) x3
  let e1 ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let v6 ←
    alloc.vec.Vec.resize (field.Ext.Insts.CoreCloneClone 8#usize 7#usize
      field.Fp.Insts.CoreCloneClone) v5 length e1
  let (v7, deref_mut_back1) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) y3
  let v8 ←
    alloc.vec.Vec.resize field.Fp.Insts.CoreCloneClone v7 length field.Fp.ZERO
  let x4 := deref_mut_back v6
  let y4 := deref_mut_back1 v8
  let v9 ← packed.weights.omega r factors slots «at»
  let y5 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ z1 ] : Array (field.Ext
      field.Fp 8#usize 7#usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y5
  let s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      (field.Ext.Insts.ZeroizeDefaultIsZeroes 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar)) ret
  let e2 ← packed.weights.power r claims
  ok { x := x4, y := y4, «at» := place, tail := v9, z := s, top := e2 }

end moulin_majority_full
